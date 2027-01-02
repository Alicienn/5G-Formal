import FiveG.Smf.ProceduresNas

/-! The subjects of the rules of `FiveG/Smf/ProceduresNas.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfDeed courseOfAmfMessage)

def proceduresNasSubject1 : Subject where
  title := "5G SMF procedures: PDU session service of the SMF"
  members := [⟨sessionServiceHasItsFunctions.watch⟩, ⟨sessionServiceHasItsOperations.watch⟩, ⟨sharedNetworksActAsHomeRouted.watch⟩]
  scenario := courseOfAmfDeed 1 sessionServiceHasItsFunctions.respected ++
    courseOfAmfDeed 2 sessionServiceHasItsOperations.respected ++
    courseOfAmfDeed 3 sharedNetworksActAsHomeRouted.respected
  together := Or.inr (by decide +kernel)

def proceduresNasSubject2 : Subject where
  title := "5G SMF procedures: N1 SM information through a V-SMF or an I-SMF"
  members := [⟨visitedSidePassesN1On.watch⟩, ⟨n1InformationHasItsAttribute.watch⟩, ⟨visitedSideBuildsTheNasMessage.watch⟩, ⟨anchorTreatsUnknownN1.watch⟩,
    ⟨anchorDoesNotUseWhatItShouldDrop.watch⟩, ⟨newN1InformationShouldNotMatter.watch⟩]
  scenario := courseOfAmfDeed 1 visitedSidePassesN1On.respected ++
    courseOfAmfMessage 2 n1InformationHasItsAttribute.respected ++
    courseOfAmfDeed 3 visitedSideBuildsTheNasMessage.respected ++
    courseOfAmfDeed 4 anchorTreatsUnknownN1.respected ++
    courseOfAmfDeed 5 anchorDoesNotUseWhatItShouldDrop.respected ++
    courseOfAmfDeed 6 newN1InformationShouldNotMatter.respected
  together := Or.inr (by decide +kernel)

def proceduresNasSubject3 : Subject where
  title := "5G SMF procedures: requests that come late"
  members := [⟨creationHasItsOriginationTime.watch⟩, ⟨originationTimeIsForwarded.watch⟩, ⟨laterRequestIsAccepted.watch⟩, ⟨lateRequestIsNotAccepted.watch⟩,
    ⟨lateRequestIsRefused.watch⟩, ⟨timedRequestMayHaveItsHeaders.watch⟩, ⟨responseTimeIsCounted.watch⟩, ⟨intermediateMayTimeItsRequest.watch⟩]
  scenario := courseOfAmfMessage 1 creationHasItsOriginationTime.respected ++
    courseOfAmfDeed 2 originationTimeIsForwarded.respected ++
    courseOfAmfDeed 3 laterRequestIsAccepted.respected ++
    courseOfAmfDeed 4 lateRequestIsNotAccepted.respected ++
    courseOfAmfMessage 5 lateRequestIsRefused.respected ++
    courseOfAmfMessage 6 timedRequestMayHaveItsHeaders.respected ++
    courseOfAmfDeed 7 responseTimeIsCounted.respected ++
    courseOfAmfDeed 8 intermediateMayTimeItsRequest.respected
  together := Or.inr (by decide +kernel)

def proceduresNasSubject4 : Subject where
  title := "5G SMF procedures: the location of the UE"
  members := [⟨locationHasItsParts.watch⟩, ⟨locationMayHaveMore.watch⟩]
  scenario := courseOfAmfMessage 1 locationHasItsParts.respected ++
    courseOfAmfMessage 2 locationMayHaveMore.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
