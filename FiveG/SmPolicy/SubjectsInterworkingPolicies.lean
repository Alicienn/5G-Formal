import FiveG.SmPolicy.InterworkingPolicies

/-! The subjects of `FiveG/SmPolicy/InterworkingPolicies.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def interworkingPoliciesSubject1 : Subject where
  title := "5G session policies: policies for a UE in EPC: qoS and packet filters of EPC"
  members := [⟨qosIsMappedToEps.watch⟩, ⟨mappingLeavesThesePartsOut.watch⟩, ⟨mappingFollowsThePolicyOfTheOperator.watch⟩, ⟨standardizedQciIsThe5qi.watch⟩, ⟨filterOrderMayBeGiven.watch⟩,
    ⟨devicesBehindTheUeMayLoseTheirRules.watch⟩]
  scenario := courseOfPolicyDeed 1 qosIsMappedToEps.respected ++ courseOfPolicyDeed 2 mappingLeavesThesePartsOut.respected ++ courseOfPolicyDeed 3 mappingFollowsThePolicyOfTheOperator.respected ++
    courseOfPolicyDeed 4 standardizedQciIsThe5qi.respected ++ courseOfPolicyValue 5 filterOrderMayBeGiven.respected ++ courseOfPolicyDeed 6 devicesBehindTheUeMayLoseTheirRules.respected
  together := Or.inr (by decide +kernel)

def interworkingPoliciesSubject2 : Subject where
  title := "5G session policies: policies for a UE in EPC: resources that the UE asks for over EPC, part 1"
  members := [⟨bearerRequestsArePassedOn.watch⟩, ⟨bearerRequestsHaveTheirParts.watch⟩, ⟨newFiltersHaveTheirPrecedence.watch⟩, ⟨bearerRequestsNameTheirRule.watch⟩, ⟨eachFilterHasItsOwnEntry.watch⟩,
    ⟨requestedRateIsAdjusted.watch⟩, ⟨newTftHasTheRateOfTheUe.watch⟩]
  scenario := courseOfPolicyValue 1 bearerRequestsArePassedOn.respected ++ courseOfPolicyValue 2 bearerRequestsHaveTheirParts.respected ++
    courseOfPolicyValue 3 newFiltersHaveTheirPrecedence.respected ++ courseOfPolicyValue 4 bearerRequestsNameTheirRule.respected ++ courseOfPolicyValue 5 eachFilterHasItsOwnEntry.respected ++
    courseOfPolicyValue 6 requestedRateIsAdjusted.respected ++ courseOfPolicyValue 7 newTftHasTheRateOfTheUe.respected
  together := Or.inr (by decide +kernel)

def interworkingPoliciesSubject3 : Subject where
  title := "5G session policies: policies for a UE in EPC: resources that the UE asks for over EPC, part 2"
  members := [⟨qciMayChangeForTheWholeBearer.watch⟩, ⟨qciStaysForAPartOfTheBearer.watch⟩, ⟨authorizedBearerRequestsChangeTheRules.watch⟩, ⟨newFiltersGetAnIdentity.watch⟩,
    ⟨filterIdentitiesAreMapped.watch⟩]
  scenario := courseOfPolicyDeed 1 qciMayChangeForTheWholeBearer.respected ++ courseOfPolicyDeed 2 qciStaysForAPartOfTheBearer.respected ++
    courseOfPolicyDeed 3 authorizedBearerRequestsChangeTheRules.respected ++ courseOfPolicyValue 4 newFiltersGetAnIdentity.respected ++ courseOfPolicyDeed 5 filterIdentitiesAreMapped.respected
  together := Or.inr (by decide +kernel)

def interworkingPoliciesSubject4 : Subject where
  title := "5G session policies: policies for a UE in EPC: fallback to EPS, charging and access information, part 1"
  members := [⟨fallbackReportIsAskedFor.watch⟩, ⟨fallbackRequestHasItsParts.watch⟩, ⟨fallbackRequestNamesTheVoiceRules.watch⟩, ⟨fallbackIsReported.watch⟩, ⟨fallbackReportHasItsParts.watch⟩,
    ⟨bearerChargingIdentifierIsAskedFor.watch⟩, ⟨epcAccessInformationMayBeAskedFor.watch⟩]
  scenario := courseOfPolicyDeed 1 fallbackReportIsAskedFor.respected ++ courseOfPolicyValue 2 fallbackRequestHasItsParts.respected ++
    courseOfPolicyValue 3 fallbackRequestNamesTheVoiceRules.respected ++ courseOfPolicyDeed 4 fallbackIsReported.respected ++ courseOfPolicyValue 5 fallbackReportHasItsParts.respected ++
    courseOfPolicyDeed 6 bearerChargingIdentifierIsAskedFor.respected ++ courseOfPolicyDeed 7 epcAccessInformationMayBeAskedFor.respected
  together := Or.inr (by decide +kernel)

def interworkingPoliciesSubject5 : Subject where
  title := "5G session policies: policies for a UE in EPC: fallback to EPS, charging and access information, part 2"
  members := [⟨missingAccessInformationIsToldAtOnce.watch⟩, ⟨epcAccessInformationIsObtained.watch⟩, ⟨fallbackDelaysTheReport.watch⟩]
  scenario := courseOfPolicyValue 1 missingAccessInformationIsToldAtOnce.respected ++ courseOfPolicyDeed 2 epcAccessInformationIsObtained.respected ++
    courseOfPolicyDeed 3 fallbackDelaysTheReport.respected
  together := Or.inr (by decide +kernel)

def interworkingPoliciesSubject6 : Subject where
  title := "5G session policies: policies for a UE in EPC: policies of the UE through EPC, part 1"
  members := [⟨urspSupportIsNegotiated.watch⟩, ⟨moveToEpsIsRecognised.watch⟩, ⟨changeOfTheRatIsFollowed.watch⟩, ⟨moveToEpsIsChecked.watch⟩, ⟨ueContainersComeWithAnUpdate.watch⟩,
    ⟨ueContainersGoToTheOtherPcf.watch⟩, ⟨ueContainersHaveTheirPlace.watch⟩]
  scenario := courseOfPolicyDeed 1 urspSupportIsNegotiated.respected ++ courseOfPolicyDeed 2 moveToEpsIsRecognised.respected ++ courseOfPolicyValue 3 changeOfTheRatIsFollowed.respected ++
    courseOfPolicyDeed 4 moveToEpsIsChecked.respected ++ courseOfPolicyDeed 5 ueContainersComeWithAnUpdate.respected ++ courseOfPolicyDeed 6 ueContainersGoToTheOtherPcf.respected ++
    courseOfPolicyValue 7 ueContainersHaveTheirPlace.respected
  together := Or.inr (by decide +kernel)

def interworkingPoliciesSubject7 : Subject where
  title := "5G session policies: policies for a UE in EPC: policies of the UE through EPC, part 2"
  members := [⟨ueContainersStayAsTheyAre.watch⟩]
  scenario := courseOfPolicyValue 1 ueContainersStayAsTheyAre.respected
  together := Or.inr (by decide +kernel)

def interworkingPoliciesSubject8 : Subject where
  title := "5G session policies: policies for a UE in EPC: multi-access sessions with EPC"
  members := [⟨multiAccessWithEpcFollowsTheMainPart.watch⟩, ⟨multiAccessWithEpcMayMove.watch⟩, ⟨movesKeepTheSteering.watch⟩]
  scenario := courseOfPolicyDeed 1 multiAccessWithEpcFollowsTheMainPart.respected ++ courseOfPolicyDeed 2 multiAccessWithEpcMayMove.respected ++ courseOfPolicyDeed 3 movesKeepTheSteering.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
