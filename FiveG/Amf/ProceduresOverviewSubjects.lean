import FiveG.Amf.ProceduresOverview

/-! The subjects of the rules of `FiveG/Amf/ProceduresOverview.lean`. Each has a course of events where all its rules are at work: the good example of each, one after the other. -/
namespace FiveG.Amf

def procedureOverviewSubject : Subject where
  title := "5G AMF procedures: services and operations of the AMF"
  members := [⟨amfOffersItsOperations.watch⟩, ⟨procedureRequestsUseTheirApi.watch⟩, ⟨communicationServiceHasItsFunctions.watch⟩]
  scenario := courseOfAmfDeed 1 amfOffersItsOperations.respected ++ courseOfAmfMessage 2 procedureRequestsUseTheirApi.respected ++ courseOfAmfDeed 3 communicationServiceHasItsFunctions.respected
  together := Or.inr (by decide +kernel)

end FiveG.Amf
