import FiveG.SmPolicy.Creation

/-! The subjects of `FiveG/SmPolicy/Creation.lean`. Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.SmPolicy

def creationOperationsSubject : Subject where
  title := "5G session policies: creation: operations"
  members := [⟨servicesAreUsedForTheirTask.watch⟩, ⟨servicesAreStartedByTheirSide.watch⟩, ⟨creationServesItsProcedures.watch⟩, ⟨burstVolumeFitsTheFeaturesOfTheSmf.watch⟩]
  scenario := courseOfPolicyMessage 1 servicesAreUsedForTheirTask.respected ++ courseOfPolicyMessage 2 servicesAreStartedByTheirSide.respected ++
    courseOfPolicyDeed 3 creationServesItsProcedures.respected ++ courseOfPolicyValue 4 burstVolumeFitsTheFeaturesOfTheSmf.respected
  together := Or.inr (by decide +kernel)

def creationTheRequestSubject : Subject where
  title := "5G session policies: creation: the request"
  members := [⟨associationIsAskedForPerSession.watch⟩, ⟨pcfIsLeftOutWhenAsked.watch⟩, ⟨creationIsAPostOnThePolicies.watch⟩, ⟨creationCarriesTheSessionContext.watch⟩,
    ⟨creationGivesWhatTheSmfKnows.watch⟩, ⟨sessionAmbrComesFromTheRightSource.watch⟩, ⟨someFactsOfTheSessionAreAlwaysGiven.watch⟩, ⟨addressDomainMayBeGiven.watch⟩]
  scenario := courseOfPolicyDeed 1 associationIsAskedForPerSession.respected ++ courseOfPolicyDeed 2 pcfIsLeftOutWhenAsked.respected ++
    courseOfPolicyMessage 3 creationIsAPostOnThePolicies.respected ++ courseOfPolicyMessage 4 creationCarriesTheSessionContext.respected ++
    courseOfPolicyValue 5 creationGivesWhatTheSmfKnows.respected ++ courseOfPolicyValue 6 sessionAmbrComesFromTheRightSource.respected ++
    courseOfPolicyValue 7 someFactsOfTheSessionAreAlwaysGiven.respected ++ courseOfPolicyValue 8 addressDomainMayBeGiven.respected
  together := Or.inr (by decide +kernel)

def creationTheAnswerSubject : Subject where
  title := "5G session policies: creation: the answer"
  members := [⟨policiesAreAuthorizedFromWhatIsKnown.watch⟩, ⟨authorizedAssociationIsCreated.watch⟩, ⟨laterRequestsUseTheUriOfThePolicy.watch⟩, ⟨pcfMayUseWhatTheRequestOffers.watch⟩,
    ⟨pcfFollowsUpTheCreation.watch⟩, ⟨unknownUserIsRefused.watch⟩, ⟨creationMayBeRefused.watch⟩, ⟨refusedCreationSaysWhy.watch⟩, ⟨sessionIsRejectedAfterAnError.watch⟩,
    ⟨deniedSessionIsLeftToTheSmf.watch⟩]
  scenario := courseOfPolicyDeed 1 policiesAreAuthorizedFromWhatIsKnown.respected ++ courseOfPolicyMessage 2 authorizedAssociationIsCreated.respected ++
    courseOfPolicyMessage 3 laterRequestsUseTheUriOfThePolicy.respected ++ courseOfPolicyDeed 4 pcfMayUseWhatTheRequestOffers.respected ++
    courseOfPolicyDeed 5 pcfFollowsUpTheCreation.respected ++ courseOfPolicyMessage 6 unknownUserIsRefused.respected ++ courseOfPolicyMessage 7 creationMayBeRefused.respected ++
    courseOfPolicyMessage 8 refusedCreationSaysWhy.respected ++ courseOfPolicyDeed 9 sessionIsRejectedAfterAnError.respected ++ courseOfPolicyDeed 10 deniedSessionIsLeftToTheSmf.respected
  together := Or.inr (by decide +kernel)

def creationTheSamePcfSubject : Subject where
  title := "5G session policies: creation: the same PCF"
  members := [⟨bsfIsAskedForAnotherPcf.watch⟩, ⟨smfIsSentToTheOtherPcf.watch⟩, ⟨smfTurnsToTheOtherPcf.watch⟩]
  scenario := courseOfPolicyDeed 1 bsfIsAskedForAnotherPcf.respected ++ courseOfPolicyMessage 2 smfIsSentToTheOtherPcf.respected ++ courseOfPolicyDeed 3 smfTurnsToTheOtherPcf.respected
  together := Or.inr (by decide +kernel)

def creationLateRequestsSubject : Subject where
  title := "5G session policies: creation: late requests"
  members := [⟨originationTimestampIsPassedOn.watch⟩, ⟨creationMayHaveAnOriginationTimestamp.watch⟩, ⟨collidingRequestHasToBeNewer.watch⟩, ⟨requestWithoutTimestampIsTheNewerOne.watch⟩,
    ⟨lateRequestIsRefused.watch⟩]
  scenario := courseOfPolicyMessage 1 originationTimestampIsPassedOn.respected ++ courseOfPolicyMessage 2 creationMayHaveAnOriginationTimestamp.respected ++
    courseOfPolicyDeed 3 collidingRequestHasToBeNewer.respected ++ courseOfPolicyDeed 4 requestWithoutTimestampIsTheNewerOne.respected ++
    courseOfPolicyMessage 5 lateRequestIsRefused.respected
  together := Or.inr (by decide +kernel)

def creationAddressesSubject : Subject where
  title := "5G session policies: creation: addresses"
  members := [⟨prefixesOfTheUeHaveTheirLength.watch⟩, ⟨addressesOfTheUeMayBeOfEachKind.watch⟩, ⟨sessionMayHaveSeveralAddresses.watch⟩]
  scenario := courseOfPolicyValue 1 prefixesOfTheUeHaveTheirLength.respected ++ courseOfPolicyValue 2 addressesOfTheUeMayBeOfEachKind.respected ++
    courseOfPolicyDeed 3 sessionMayHaveSeveralAddresses.respected
  together := Or.inr (by decide +kernel)

end FiveG.SmPolicy
