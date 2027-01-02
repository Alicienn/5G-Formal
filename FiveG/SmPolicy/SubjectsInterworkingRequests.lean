import FiveG.SmPolicy.InterworkingRequests

/-! The subjects of `FiveG/SmPolicy/InterworkingRequests.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def interworkingRequestsSubject1 : Subject where
  title := "5G session policies: what the SMF sends for a UE in EPC: the creation over EPC"
  members := [⟨epcUsesTheCommonProcedures.watch⟩, ⟨epcCreationHasItsContent.watch⟩, ⟨epcIdentitiesArePassedOn.watch⟩, ⟨urspInEpsIsIndicated.watch⟩]
  scenario := courseOfPolicyDeed 1 epcUsesTheCommonProcedures.respected ++ courseOfPolicyValue 2 epcCreationHasItsContent.respected ++ courseOfPolicyValue 3 epcIdentitiesArePassedOn.respected ++
    courseOfPolicyValue 4 urspInEpsIsIndicated.respected
  together := Or.inr (by decide +kernel)

def interworkingRequestsSubject2 : Subject where
  title := "5G session policies: what the SMF sends for a UE in EPC: where the UE is"
  members := [⟨epcLocationHasItsPlace.watch⟩, ⟨untrustedLocationHasItsParts.watch⟩, ⟨epcAccessHasItsType.watch⟩, ⟨newEpcAccessHasItsType.watch⟩, ⟨locationAfterTheHandoverHasItsPlace.watch⟩]
  scenario := courseOfPolicyValue 1 epcLocationHasItsPlace.respected ++ courseOfPolicyValue 2 untrustedLocationHasItsParts.respected ++ courseOfPolicyValue 3 epcAccessHasItsType.respected ++
    courseOfPolicyValue 4 newEpcAccessHasItsType.respected ++ courseOfPolicyValue 5 locationAfterTheHandoverHasItsPlace.respected
  together := Or.inr (by decide +kernel)

def interworkingRequestsSubject3 : Subject where
  title := "5G session policies: what the SMF sends for a UE in EPC: the update over EPC"
  members := [⟨epcUpdateHasItsContent.watch⟩, ⟨eutranHasNoSessionModificationByTheUe.watch⟩, ⟨returnTo5gsGivesTheFilterNumber.watch⟩, ⟨filterNumberIsRespected.watch⟩,
    ⟨returnTo5gsGivesTheMultiAccess.watch⟩]
  scenario := courseOfPolicyValue 1 epcUpdateHasItsContent.respected ++ courseOfPolicyDeed 2 eutranHasNoSessionModificationByTheUe.respected ++
    courseOfPolicyValue 3 returnTo5gsGivesTheFilterNumber.respected ++ courseOfPolicyDeed 4 filterNumberIsRespected.respected ++ courseOfPolicyValue 5 returnTo5gsGivesTheMultiAccess.respected
  together := Or.inr (by decide +kernel)

def interworkingRequestsSubject4 : Subject where
  title := "5G session policies: what the SMF sends for a UE in EPC: presence, charging and release, part 1"
  members := [⟨presenceInEpcIsReported.watch⟩, ⟨presenceIsAskedForInEpc.watch⟩, ⟨onlyTheSingleAreaIsReported.watch⟩, ⟨chargingIdentifierMayComeWithTheCreation.watch⟩,
    ⟨separateIdentifiersHaveNoSessionScope.watch⟩, ⟨separateIdentifiersHaveTheirAddress.watch⟩, ⟨separateIdentifiersHaveTheirRules.watch⟩]
  scenario := courseOfPolicyDeed 1 presenceInEpcIsReported.respected ++ courseOfPolicyDeed 2 presenceIsAskedForInEpc.respected ++ courseOfPolicyValue 3 onlyTheSingleAreaIsReported.respected ++
    courseOfPolicyDeed 4 chargingIdentifierMayComeWithTheCreation.respected ++ courseOfPolicyValue 5 separateIdentifiersHaveNoSessionScope.respected ++
    courseOfPolicyValue 6 separateIdentifiersHaveTheirAddress.respected ++ courseOfPolicyValue 7 separateIdentifiersHaveTheirRules.respected
  together := Or.inr (by decide +kernel)

def interworkingRequestsSubject5 : Subject where
  title := "5G session policies: what the SMF sends for a UE in EPC: presence, charging and release, part 2"
  members := [⟨separateIdentifiersHaveAllTheirRules.watch⟩, ⟨epsCausesAreReported.watch⟩, ⟨epsCausesHaveTheirPlace.watch⟩, ⟨epcDeletionHasItsContent.watch⟩]
  scenario := courseOfPolicyValue 1 separateIdentifiersHaveAllTheirRules.respected ++ courseOfPolicyDeed 2 epsCausesAreReported.respected ++ courseOfPolicyValue 3 epsCausesHaveTheirPlace.respected ++
    courseOfPolicyValue 4 epcDeletionHasItsContent.respected
  together := Or.inr (by decide +kernel)

def interworkingRequestsSubject6 : Subject where
  title := "5G session policies: what the SMF sends for a UE in EPC: the time of the request"
  members := [⟨epcTimesArePassedOn.watch⟩, ⟨epcTimesAreChecked.watch⟩]
  scenario := courseOfPolicyMessage 1 epcTimesArePassedOn.respected ++ courseOfPolicyDeed 2 epcTimesAreChecked.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
