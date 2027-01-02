import FiveG.SmPolicy.SteeredTraffic

/-! The subjects of `FiveG/SmPolicy/SteeredTraffic.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def steeredTrafficSubject1 : Subject where
  title := "5G session policies: steering of traffic: redirection, part 1"
  members := [⟨redirectionStartsEnabled.watch⟩, ⟨redirectionMayBeSwitchedLater.watch⟩, ⟨redirectionMayGiveItsAddress.watch⟩, ⟨redirectionMayBeAskedFor.watch⟩,
    ⟨redirectionOrdersNeedTheirFeature.watch⟩, ⟨redirectedRuleRefersToItsInstructions.watch⟩, ⟨severalRedirectionsMayBeGiven.watch⟩]
  scenario := courseOfPolicyValue 1 redirectionStartsEnabled.respected ++ courseOfPolicyValue 2 redirectionMayBeSwitchedLater.respected ++
    courseOfPolicyValue 3 redirectionMayGiveItsAddress.respected ++ courseOfPolicyDeed 4 redirectionMayBeAskedFor.respected ++ courseOfPolicyDeed 5 redirectionOrdersNeedTheirFeature.respected ++
    courseOfPolicyValue 6 redirectedRuleRefersToItsInstructions.respected ++ courseOfPolicyValue 7 severalRedirectionsMayBeGiven.respected
  together := Or.inr (by decide +kernel)

def steeredTrafficSubject2 : Subject where
  title := "5G session policies: steering of traffic: redirection, part 2"
  members := [⟨additionalRedirectionsHaveAFirst.watch⟩, ⟨redirectionIsOrdered.watch⟩, ⟨redirectionIsNotLeftOn.watch⟩, ⟨sharedRedirectionIsNotSwitchedOff.watch⟩]
  scenario := courseOfPolicyValue 1 additionalRedirectionsHaveAFirst.respected ++ courseOfPolicyDeed 2 redirectionIsOrdered.respected ++ courseOfPolicyDeed 3 redirectionIsNotLeftOn.respected ++
    courseOfPolicyDeed 4 sharedRedirectionIsNotSwitchedOff.respected
  together := Or.inr (by decide +kernel)

def steeredTrafficSubject3 : Subject where
  title := "5G session policies: steering of traffic: what traffic steering may be for"
  members := [⟨steeringMayBeOrdered.watch⟩, ⟨steeringNeedsItsFeature.watch⟩]
  scenario := courseOfPolicyDeed 1 steeringMayBeOrdered.respected ++ courseOfPolicyDeed 2 steeringNeedsItsFeature.respected
  together := Or.inr (by decide +kernel)

def steeredTrafficSubject4 : Subject where
  title := "5G session policies: steering of traffic: steering to service functions"
  members := [⟨steeringToFunctionsHasItsPolicy.watch⟩, ⟨chainingRequestsFindTheirSession.watch⟩, ⟨chainingNeedsItsPermission.watch⟩, ⟨chainingMayUseTheAfsWords.watch⟩]
  scenario := courseOfPolicyValue 1 steeringToFunctionsHasItsPolicy.respected ++ courseOfPolicyDeed 2 chainingRequestsFindTheirSession.respected ++
    courseOfPolicyDeed 3 chainingNeedsItsPermission.respected ++ courseOfPolicyDeed 4 chainingMayUseTheAfsWords.respected
  together := Or.inr (by decide +kernel)

def steeredTrafficSubject5 : Subject where
  title := "5G session policies: steering of traffic: requests of an AF for routing"
  members := [⟨routingRequestsFindTheirSession.watch⟩, ⟨routingNeedsItsPermission.watch⟩, ⟨routedTrafficHasItsPlaces.watch⟩, ⟨everyPlaceHasItsPolicy.watch⟩, ⟨doubleRoutingMayBeSplit.watch⟩]
  scenario := courseOfPolicyDeed 1 routingRequestsFindTheirSession.respected ++ courseOfPolicyDeed 2 routingNeedsItsPermission.respected ++ courseOfPolicyValue 3 routedTrafficHasItsPlaces.respected ++
    courseOfPolicyValue 4 everyPlaceHasItsPolicy.respected ++ courseOfPolicyDeed 5 doubleRoutingMayBeSplit.respected
  together := Or.inr (by decide +kernel)

def steeredTrafficSubject6 : Subject where
  title := "5G session policies: steering of traffic: events for the AF"
  members := [⟨eventsOfTheAfAreInTheirAttribute.watch⟩, ⟨eventsGoWhereTheRequestSays.watch⟩, ⟨satelliteEventsComeToThePcf.watch⟩, ⟨featuresOfTheAfMayBePassedOn.watch⟩]
  scenario := courseOfPolicyValue 1 eventsOfTheAfAreInTheirAttribute.respected ++ courseOfPolicyValue 2 eventsGoWhereTheRequestSays.respected ++
    courseOfPolicyDeed 3 satelliteEventsComeToThePcf.respected ++ courseOfPolicyValue 4 featuresOfTheAfMayBePassedOn.respected
  together := Or.inr (by decide +kernel)

def steeredTrafficSubject7 : Subject where
  title := "5G session policies: steering of traffic: further wishes of an AF"
  members := [⟨wishesOfTheAfAreInTheRule.watch⟩, ⟨wishesOfTheAfMayBeInTheRule.watch⟩, ⟨correlationHasItsParts.watch⟩, ⟨validityIsEvaluated.watch⟩, ⟨areaOfInterestMayBeSmaller.watch⟩,
    ⟨presenceInTheAreaIsReported.watch⟩]
  scenario := courseOfPolicyValue 1 wishesOfTheAfAreInTheRule.respected ++ courseOfPolicyValue 2 wishesOfTheAfMayBeInTheRule.respected ++ courseOfPolicyValue 3 correlationHasItsParts.respected ++
    courseOfPolicyDeed 4 validityIsEvaluated.respected ++ courseOfPolicyDeed 5 areaOfInterestMayBeSmaller.respected ++ courseOfPolicyDeed 6 presenceInTheAreaIsReported.respected
  together := Or.inr (by decide +kernel)

def steeredTrafficSubject8 : Subject where
  title := "5G session policies: steering of traffic: what the SMF does with the routing of traffic"
  members := [⟨routingBindsTheSmf.watch⟩, ⟨dnaiOfAFixedApplicationStays.watch⟩, ⟨routingGuidesTheSmf.watch⟩, ⟨anchorOfThePreservedAddressStays.watch⟩, ⟨routingFreesTheSmf.watch⟩]
  scenario := courseOfPolicyDeed 1 routingBindsTheSmf.respected ++ courseOfPolicyDeed 2 dnaiOfAFixedApplicationStays.respected ++ courseOfPolicyDeed 3 routingGuidesTheSmf.respected ++
    courseOfPolicyDeed 4 anchorOfThePreservedAddressStays.respected ++ courseOfPolicyDeed 5 routingFreesTheSmf.respected
  together := Or.inr (by decide +kernel)

def steeredTrafficSubject9 : Subject where
  title := "5G session policies: steering of traffic: detection of applications"
  members := [⟨detectionMayBeAskedFor.watch⟩, ⟨detectionHasItsConditions.watch⟩, ⟨detectedApplicationIsNamed.watch⟩, ⟨detectionHasItsTriggers.watch⟩, ⟨predefinedDetectionNamesItsApplication.watch⟩,
    ⟨changeOfMutingIsRejected.watch⟩]
  scenario := courseOfPolicyDeed 1 detectionMayBeAskedFor.respected ++ courseOfPolicyDeed 2 detectionHasItsConditions.respected ++ courseOfPolicyValue 3 detectedApplicationIsNamed.respected ++
    courseOfPolicyDeed 4 detectionHasItsTriggers.respected ++ courseOfPolicyDeed 5 predefinedDetectionNamesItsApplication.respected ++ courseOfPolicyDeed 6 changeOfMutingIsRejected.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
