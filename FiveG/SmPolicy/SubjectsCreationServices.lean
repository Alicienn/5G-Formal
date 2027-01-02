import FiveG.SmPolicy.CreationServices

/-! The subjects of `FiveG/SmPolicy/CreationServices.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def creationServicesDnnSelectionTscRedundancySubject : Subject where
  title := "5G session policies: services of the creation: DNN selection, TSC, redundancy"
  members := [⟨dnnSelectionModeIsPassedOn.watch⟩, ⟨dnnSelectionModeSaysWhoVerified.watch⟩, ⟨unsubscribedDnnMayHaveLocalPolicies.watch⟩, ⟨subscribedDnnHasTheUsualProcedures.watch⟩,
    ⟨tscAssociationIsDetected.watch⟩, ⟨tscInformationMayBeAskedFor.watch⟩, ⟨redundancyIsDetermined.watch⟩, ⟨redundantSessionIsIndicated.watch⟩, ⟨ordinarySessionIsNotRedundant.watch⟩,
    ⟨redundantPathsAreSetUp.watch⟩, ⟨redundancyIsNotModified.watch⟩]
  scenario := courseOfPolicyValue 1 dnnSelectionModeIsPassedOn.respected ++ courseOfPolicyValue 2 dnnSelectionModeSaysWhoVerified.respected ++
    courseOfPolicyDeed 3 unsubscribedDnnMayHaveLocalPolicies.respected ++ courseOfPolicyDeed 4 subscribedDnnHasTheUsualProcedures.respected ++
    courseOfPolicyDeed 5 tscAssociationIsDetected.respected ++ courseOfPolicyValue 6 tscInformationMayBeAskedFor.respected ++ courseOfPolicyDeed 7 redundancyIsDetermined.respected ++
    courseOfPolicyValue 8 redundantSessionIsIndicated.respected ++ courseOfPolicyValue 9 ordinarySessionIsNotRedundant.respected ++ courseOfPolicyDeed 10 redundantPathsAreSetUp.respected ++
    courseOfPolicyDeed 11 redundancyIsNotModified.respected
  together := Or.inr (by decide +kernel)

def creationServicesOnboardingSubject : Subject where
  title := "5G session policies: services of the creation: onboarding"
  members := [⟨onboardingIsIndicated.watch⟩, ⟨provisioningServersMayHaveAddressesOrNames.watch⟩, ⟨pcfDecidesForOnboarding.watch⟩, ⟨onboardingSkipsTheSubscription.watch⟩,
    ⟨onboardingMayBeRestricted.watch⟩, ⟨onboardingRulesComeFirst.watch⟩]
  scenario := courseOfPolicyValue 1 onboardingIsIndicated.respected ++ courseOfPolicyValue 2 provisioningServersMayHaveAddressesOrNames.respected ++
    courseOfPolicyDeed 3 pcfDecidesForOnboarding.respected ++ courseOfPolicyDeed 4 onboardingSkipsTheSubscription.respected ++ courseOfPolicyDeed 5 onboardingMayBeRestricted.respected ++
    courseOfPolicyDeed 6 onboardingRulesComeFirst.respected
  together := Or.inr (by decide +kernel)

def creationServicesSlicesSubject : Subject where
  title := "5G session policies: services of the creation: slices"
  members := [⟨sliceControlMayBeChecked.watch⟩, ⟨sliceDataRateIsControlled.watch⟩, ⟨sliceUsageControlMayBeProvided.watch⟩, ⟨sliceUsageControlStaysInItsCase.watch⟩]
  scenario := courseOfPolicyDeed 1 sliceControlMayBeChecked.respected ++ courseOfPolicyDeed 2 sliceDataRateIsControlled.respected ++ courseOfPolicyValue 3 sliceUsageControlMayBeProvided.respected ++
    courseOfPolicyValue 4 sliceUsageControlStaysInItsCase.respected
  together := Or.inr (by decide +kernel)

def creationServicesOffloadingAndMediaSubject : Subject where
  title := "5G session policies: services of the creation: offloading and media"
  members := [⟨offloadingPoliciesMayBeProvisioned.watch⟩, ⟨offloadingPolicyHasItsAttributes.watch⟩, ⟨offloadingPolicyStaysInItsCase.watch⟩, ⟨knownOffloadingPolicyIsOnlyNamed.watch⟩,
    ⟨multiplexedMediaAreControlled.watch⟩]
  scenario := courseOfPolicyDeed 1 offloadingPoliciesMayBeProvisioned.respected ++ courseOfPolicyValue 2 offloadingPolicyHasItsAttributes.respected ++
    courseOfPolicyValue 3 offloadingPolicyStaysInItsCase.respected ++ courseOfPolicyValue 4 knownOffloadingPolicyIsOnlyNamed.respected ++
    courseOfPolicyDeed 5 multiplexedMediaAreControlled.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
