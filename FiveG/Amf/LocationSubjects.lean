import FiveG.Amf.ReachRules
import FiveG.Amf.LocationRules
import FiveG.Amf.BroadcastRules
import FiveG.Amf.MulticastRules

/-! The subjects of the rules on the data types of the services of the AMF for reachability, location, broadcast and multicast. Each subject has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Amf
open FiveG.Sbi

def objectsOfReachabilitySubject : Subject where
  title := "5G AMF objects of reachability"
  members := [⟨objectsOfReachabilityHaveTheirAttributes.watch⟩, ⟨neededAttributesOfReachabilityAreGiven.watch⟩, ⟨attributesOfReachabilityStayInTheirCase.watch⟩,
    ⟨attributesOfReachabilityMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfReachabilityMayBeGiven.watch⟩, ⟨attributesOfReachabilitySayWhatIsKnown.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfReachabilityHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfReachabilityAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfReachabilityStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfReachabilityMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfReachabilityMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfReachabilitySayWhatIsKnown.respected
  together := Or.inr (by decide +kernel)

def meaningOfTheValuesOnReachabilitySubject : Subject where
  title := "5G AMF meaning of the values on reachability"
  members := [⟨valuesOfReachabilityAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfReachabilityAreReadWithTheirMeaning.watch⟩, ⟨valuesOfReachabilityAreInTheirTable.watch⟩,
    ⟨flagsOfReachabilityAreWrittenWithTheirMeaning.watch⟩, ⟨flagsOfReachabilityAreReadWithTheirMeaning.watch⟩, ⟨ueWithAPduSessionIsAlone.watch⟩, ⟨pagingMayFollowTheMbsFlows.watch⟩,
    ⟨sizeOfDownlinkDataGoesToTheRan.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 valuesOfReachabilityAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 2 valuesOfReachabilityAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 3 valuesOfReachabilityAreInTheirTable.respected ++ SmPolicy.courseOfPolicyValue 4 flagsOfReachabilityAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 5 flagsOfReachabilityAreReadWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyValue 6 ueWithAPduSessionIsAlone.respected ++
    courseOfAmfDeed 7 pagingMayFollowTheMbsFlows.respected ++ courseOfAmfDeed 8 sizeOfDownlinkDataGoesToTheRan.respected
  together := Or.inr (by decide +kernel)

def objectsOfTheLocationOfAUESubject : Subject where
  title := "5G AMF objects of the location of a UE"
  members := [⟨objectsOfLocationsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfLocationsAreGiven.watch⟩, ⟨attributesOfLocationsStayInTheirCase.watch⟩,
    ⟨attributesOfLocationsMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfLocationsMayBeGiven.watch⟩, ⟨recommendedAttributesOfLocationsAreGiven.watch⟩, ⟨attributesOfLocationsSayWhatIsKnown.watch⟩,
    ⟨attributesOfLocationsKeepTheirBonds.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfLocationsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfLocationsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfLocationsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfLocationsMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfLocationsMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 recommendedAttributesOfLocationsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfLocationsSayWhatIsKnown.respected ++ SmPolicy.courseOfPolicyValue 8 attributesOfLocationsKeepTheirBonds.respected
  together := Or.inr (by decide +kernel)

def meaningOfTheValuesOnTheLocationOfAUESubject : Subject where
  title := "5G AMF meaning of the values on the location of a UE"
  members := [⟨valuesOfLocationsAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfLocationsAreReadWithTheirMeaning.watch⟩, ⟨valuesOfLocationsAreInTheirTable.watch⟩,
    ⟨flagsOfLocationsAreWrittenWithTheirMeaning.watch⟩, ⟨flagsOfLocationsAreReadWithTheirMeaning.watch⟩, ⟨valuesDueOnLocationsAreGiven.watch⟩, ⟨reportsAreInsideTheAreasByDefault.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 valuesOfLocationsAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 2 valuesOfLocationsAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 3 valuesOfLocationsAreInTheirTable.respected ++ SmPolicy.courseOfPolicyValue 4 flagsOfLocationsAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 5 flagsOfLocationsAreReadWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyValue 6 valuesDueOnLocationsAreGiven.respected ++
    SmPolicy.courseOfPolicyConclusion 7 reportsAreInsideTheAreasByDefault.respected
  together := Or.inr (by decide +kernel)

def notesOnARequestForThePositionOfAUESubject : Subject where
  title := "5G AMF notes on a request for the position of a UE"
  members := [⟨privateRequestShouldTellWhoAsks.watch⟩, ⟨verificationOnlyHasItsAuthorization.watch⟩, ⟨severalQosClassesNeedTheFeature.watch⟩, ⟨namedLmfShouldBeSelected.watch⟩,
    ⟨responseTimeMayBeOverwritten.watch⟩, ⟨noEstimateForAVerificationOnly.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 privateRequestShouldTellWhoAsks.respected ++ SmPolicy.courseOfPolicyValue 2 verificationOnlyHasItsAuthorization.respected ++
    SmPolicy.courseOfPolicyValue 3 severalQosClassesNeedTheFeature.respected ++ courseOfAmfDeed 4 namedLmfShouldBeSelected.respected ++ courseOfAmfDeed 5 responseTimeMayBeOverwritten.respected ++
    courseOfAmfDeed 6 noEstimateForAVerificationOnly.respected
  together := Or.inr (by decide +kernel)

def notesOnALocationThatIsGivenOrCancelledSubject : Subject where
  title := "5G AMF notes on a location that is given or cancelled"
  members := [⟨privacyResultMayBeGiven.watch⟩, ⟨givenLocationIsOfOneKind.watch⟩, ⟨geographicalInformationHasItsPlace.watch⟩, ⟨ageOfALocationHasTwoPlaces.watch⟩,
    ⟨cancellationForEpsHasDummyValues.watch⟩, ⟨dummyValuesAreIgnored.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 privacyResultMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 2 givenLocationIsOfOneKind.respected ++
    SmPolicy.courseOfPolicyValue 3 geographicalInformationHasItsPlace.respected ++ SmPolicy.courseOfPolicyValue 4 ageOfALocationHasTwoPlaces.respected ++
    courseOfAmfDeed 5 cancellationForEpsHasDummyValues.respected ++ courseOfAmfDeed 6 dummyValuesAreIgnored.respected
  together := Or.inr (by decide +kernel)

def objectsOfBroadcastSessionsSubject : Subject where
  title := "5G AMF objects of broadcast sessions"
  members := [⟨objectsOfBroadcastSessionsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfBroadcastSessionsAreGiven.watch⟩, ⟨attributesOfBroadcastSessionsStayInTheirCase.watch⟩,
    ⟨attributesOfBroadcastSessionsMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfBroadcastSessionsMayBeGiven.watch⟩, ⟨attributesOfBroadcastSessionsSayWhatIsKnown.watch⟩,
    ⟨attributesOfBroadcastSessionsKeepTheirBonds.watch⟩, ⟨failedNodeIsAGnb.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfBroadcastSessionsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfBroadcastSessionsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfBroadcastSessionsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfBroadcastSessionsMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfBroadcastSessionsMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfBroadcastSessionsSayWhatIsKnown.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfBroadcastSessionsKeepTheirBonds.respected ++ SmPolicy.courseOfPolicyValue 8 failedNodeIsAGnb.respected
  together := Or.inr (by decide +kernel)

def meaningOfTheValuesOnBroadcastSessionsSubject : Subject where
  title := "5G AMF meaning of the values on broadcast sessions"
  members := [⟨valuesOfBroadcastSessionsAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfBroadcastSessionsAreReadWithTheirMeaning.watch⟩, ⟨valuesOfBroadcastSessionsAreInTheirTable.watch⟩,
    ⟨flagsOfBroadcastSessionsAreWrittenWithTheirMeaning.watch⟩, ⟨flagsOfBroadcastSessionsAreReadWithTheirMeaning.watch⟩, ⟨broadcastStatusTellsTheOutcome.watch⟩, ⟨absentStatusMeansMissingAnswers.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 valuesOfBroadcastSessionsAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 2 valuesOfBroadcastSessionsAreReadWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyValue 3 valuesOfBroadcastSessionsAreInTheirTable.respected ++
    SmPolicy.courseOfPolicyValue 4 flagsOfBroadcastSessionsAreWrittenWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyConclusion 5 flagsOfBroadcastSessionsAreReadWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyValue 6 broadcastStatusTellsTheOutcome.respected ++ SmPolicy.courseOfPolicyConclusion 7 absentStatusMeansMissingAnswers.respected
  together := Or.inr (by decide +kernel)

def handlingOfBroadcastSessionsSubject : Subject where
  title := "5G AMF handling of broadcast sessions"
  members := [⟨sessionWithoutSliceHasTheDefaultOne.watch⟩, ⟨updateStaysInItsNodes.watch⟩, ⟨updateReachesItsNodes.watch⟩, ⟨ngapMayBeLeftOut.watch⟩, ⟨newCallbackOfASessionIsUsed.watch⟩]
  scenario := courseOfAmfDeed 1 sessionWithoutSliceHasTheDefaultOne.respected ++ courseOfAmfDeed 2 updateStaysInItsNodes.respected ++ courseOfAmfDeed 3 updateReachesItsNodes.respected ++
    courseOfAmfDeed 4 ngapMayBeLeftOut.respected ++ courseOfAmfDeed 5 newCallbackOfASessionIsUsed.respected
  together := Or.inr (by decide +kernel)

def objectsOfMulticastSessionsSubject : Subject where
  title := "5G AMF objects of multicast sessions"
  members := [⟨objectsOfMulticastSessionsHaveTheirAttributes.watch⟩, ⟨neededAttributesOfMulticastSessionsAreGiven.watch⟩, ⟨attributesOfMulticastSessionsStayInTheirCase.watch⟩,
    ⟨attributesOfMulticastSessionsMayBeGivenInTheirCase.watch⟩, ⟨optionalAttributesOfMulticastSessionsMayBeGiven.watch⟩, ⟨attributesOfMulticastSessionsSayWhatIsKnown.watch⟩,
    ⟨attributesOfMulticastSessionsKeepTheirBonds.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 objectsOfMulticastSessionsHaveTheirAttributes.respected ++ SmPolicy.courseOfPolicyValue 2 neededAttributesOfMulticastSessionsAreGiven.respected ++
    SmPolicy.courseOfPolicyValue 3 attributesOfMulticastSessionsStayInTheirCase.respected ++ SmPolicy.courseOfPolicyValue 4 attributesOfMulticastSessionsMayBeGivenInTheirCase.respected ++
    SmPolicy.courseOfPolicyValue 5 optionalAttributesOfMulticastSessionsMayBeGiven.respected ++ SmPolicy.courseOfPolicyValue 6 attributesOfMulticastSessionsSayWhatIsKnown.respected ++
    SmPolicy.courseOfPolicyValue 7 attributesOfMulticastSessionsKeepTheirBonds.respected
  together := Or.inr (by decide +kernel)

def meaningAndUseOfTheValuesOnMulticastSessionsSubject : Subject where
  title := "5G AMF meaning and use of the values on multicast sessions"
  members := [⟨valuesOfMulticastSessionsAreWrittenWithTheirMeaning.watch⟩, ⟨valuesOfMulticastSessionsAreReadWithTheirMeaning.watch⟩, ⟨valuesOfMulticastSessionsAreInTheirTable.watch⟩,
    ⟨failureNotificationFollowsTheTransfer.watch⟩, ⟨n2MessageGoesToItsNodes.watch⟩, ⟨n2MessageStaysInItsNodes.watch⟩]
  scenario := SmPolicy.courseOfPolicyValue 1 valuesOfMulticastSessionsAreWrittenWithTheirMeaning.respected ++
    SmPolicy.courseOfPolicyConclusion 2 valuesOfMulticastSessionsAreReadWithTheirMeaning.respected ++ SmPolicy.courseOfPolicyValue 3 valuesOfMulticastSessionsAreInTheirTable.respected ++
    courseOfAmfMessage 4 failureNotificationFollowsTheTransfer.respected ++ courseOfAmfDeed 5 n2MessageGoesToItsNodes.respected ++ courseOfAmfDeed 6 n2MessageStaysInItsNodes.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
