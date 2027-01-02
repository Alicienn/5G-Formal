import FiveG.Smf.ProceduresContextRetrieval

/-! The subjects of the rules of `FiveG/Smf/ProceduresContextRetrieval.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Smf
open FiveG.Amf (courseOfAmfDeed courseOfAmfMessage)

def proceduresContextRetrievalSubject1 : Subject where
  title := "5G SMF procedures: the request for an SM context"
  members := [⟨contextIsRetrievedOnItsOccasion.watch⟩, ⟨retrievalGoesToItsContext.watch⟩, ⟨retrievalMayTellWhatItNeeds.watch⟩, ⟨retrievalDoesNotSayMore.watch⟩]
  scenario := courseOfAmfDeed 1 contextIsRetrievedOnItsOccasion.respected ++
    courseOfAmfMessage 2 retrievalGoesToItsContext.respected ++
    courseOfAmfMessage 3 retrievalMayTellWhatItNeeds.respected ++
    courseOfAmfMessage 4 retrievalDoesNotSayMore.respected
  together := Or.inr (by decide +kernel)

def proceduresContextRetrievalSubject2 : Subject where
  title := "5G SMF procedures: answer to the retrieval of an SM context (1)"
  members := [⟨retrievedContextHasItsCode.watch⟩, ⟨retrievedContextIsTheOneAskedFor.watch⟩, ⟨pdnTypeFitsTheMme.watch⟩, ⟨excludedBearersStayOut.watch⟩,
    ⟨bufferedDataAreAnnounced.watch⟩, ⟨bufferedDataGetATunnel.watch⟩, ⟨chargingStaysInTheNetwork.watch⟩, ⟨insertedPartShouldBeRecognized.watch⟩,
    ⟨securityPolicyGoesToEps.watch⟩, ⟨retrievedAnchorPrevails.watch⟩]
  scenario := courseOfAmfMessage 1 retrievedContextHasItsCode.respected ++
    courseOfAmfMessage 2 retrievedContextIsTheOneAskedFor.respected ++
    courseOfAmfDeed 3 pdnTypeFitsTheMme.respected ++
    courseOfAmfDeed 4 excludedBearersStayOut.respected ++
    courseOfAmfMessage 5 bufferedDataAreAnnounced.respected ++
    courseOfAmfDeed 6 bufferedDataGetATunnel.respected ++
    courseOfAmfMessage 7 chargingStaysInTheNetwork.respected ++
    courseOfAmfDeed 8 insertedPartShouldBeRecognized.respected ++
    courseOfAmfDeed 9 securityPolicyGoesToEps.respected ++
    courseOfAmfDeed 10 retrievedAnchorPrevails.respected
  together := Or.inr (by decide +kernel)

def proceduresContextRetrievalSubject3 : Subject where
  title := "5G SMF procedures: answer to the retrieval of an SM context (2)"
  members := [⟨breakoutInformationMayBeGiven.watch⟩, ⟨offloadingIsGivenOnce.watch⟩, ⟨monitoringGoesOnAtTheTarget.watch⟩]
  scenario := courseOfAmfMessage 1 breakoutInformationMayBeGiven.respected ++
    courseOfAmfDeed 2 offloadingIsGivenOnce.respected ++
    courseOfAmfDeed 3 monitoringGoesOnAtTheTarget.respected
  together := Or.inr (by decide +kernel)

def proceduresContextRetrievalSubject4 : Subject where
  title := "5G SMF procedures: refused retrievals"
  members := [⟨retrievalFailureHasAListedCode.watch⟩, ⟨retrievalFailureIsExplained.watch⟩, ⟨retrievalIsRefusedForItsReason.watch⟩]
  scenario := courseOfAmfMessage 1 retrievalFailureHasAListedCode.respected ++
    courseOfAmfMessage 2 retrievalFailureIsExplained.respected ++
    courseOfAmfMessage 3 retrievalIsRefusedForItsReason.respected
  together := Or.inr (by decide +kernel)

end FiveG.Smf
