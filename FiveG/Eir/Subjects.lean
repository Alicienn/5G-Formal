import FiveG.Eir.Check
import FiveG.Eir.Decisions

/-! The subjects of the service of the 5G-EIR (29.511). Each has a course of events where all its rules are at work: the good example of each rule, one after the other. -/
namespace FiveG.Eir
open FiveG.Sbi

def eirCheckSubject : Subject where
  title := "5G-EIR: check of a PEI"
  members := [⟨checkIsAGetOfTheStatus.watch⟩, ⟨eirApiVersionIsV1.watch⟩, ⟨checkGivesThePei.watch⟩, ⟨checkMayNameTheSubscriber.watch⟩, ⟨eirFeaturesAreTold.watch⟩, ⟨answerGivesTheStatus.watch⟩, ⟨unknownPeiGets404.watch⟩, ⟨unknownEquipmentMayBeSaid.watch⟩, ⟨unknownEquipmentMeansWhatItSays.watch⟩, ⟨eirCommonErrorsMayBeUsed.watch⟩, ⟨eirAnswerHasAListedCode.watch⟩, ⟨eirBodiesHaveTheirMediaType.watch⟩]
  scenario := eirCourseOfMessage 1 checkIsAGetOfTheStatus.respected ++
    eirCourseOfMessage 2 eirApiVersionIsV1.respected ++
    eirCourseOfMessage 3 checkGivesThePei.respected ++
    eirCourseOfMessage 4 checkMayNameTheSubscriber.respected ++
    eirCourseOfMessage 5 eirFeaturesAreTold.respected ++
    eirCourseOfMessage 6 answerGivesTheStatus.respected ++
    eirCourseOfMessage 7 unknownPeiGets404.respected ++
    eirCourseOfMessage 8 unknownEquipmentMayBeSaid.respected ++
    eirCourseOfMessage 9 unknownEquipmentMeansWhatItSays.respected ++
    eirCourseOfMessage 10 eirCommonErrorsMayBeUsed.respected ++
    eirCourseOfMessage 11 eirAnswerHasAListedCode.respected ++
    eirCourseOfMessage 12 eirBodiesHaveTheirMediaType.respected
  together := Or.inr (by decide +kernel)

def eirRedirectionSubject : Subject where
  title := "5G-EIR: redirections and routing"
  members := [⟨eirRedirectionMayBeUsed.watch⟩, ⟨eirRedirectionGivesAnotherUri.watch⟩, ⟨newEirIsNamed.watch⟩, ⟨eirTargetMayBeNamed.watch⟩, ⟨scpMayRedirectTheCheck.watch⟩, ⟨scpNamesTheNewEir.watch⟩, ⟨otherPlmnCheckGoesThroughTheSepp.watch⟩, ⟨eirScopeIsTheServiceName.watch⟩]
  scenario := eirCourseOfMessage 1 eirRedirectionMayBeUsed.respected ++
    eirCourseOfMessage 2 eirRedirectionGivesAnotherUri.respected ++
    eirCourseOfMessage 3 newEirIsNamed.respected ++
    eirCourseOfMessage 4 eirTargetMayBeNamed.respected ++
    eirCourseOfMessage 5 scpMayRedirectTheCheck.respected ++
    courseOfMessage 6 scpNamesTheNewEir.respected ++
    eirCourseOfMessage 7 otherPlmnCheckGoesThroughTheSepp.respected ++
    Nrf.nrfCourseOfMessage 8 eirScopeIsTheServiceName.respected
  together := Or.inr (by decide +kernel)

def eirDecisionsSubject : Subject where
  title := "5G-EIR: service, clauses and security"
  members := [⟨eirOffersItsService.watch⟩, ⟨identityCheckUsesTheOperation.watch⟩, ⟨amfMayCheckAtRegistration.watch⟩, ⟨consumerReadsTheAnswer.watch⟩, ⟨eirCommonClausesAreFollowed.watch⟩, ⟨eirContentTypesAreSupported.watch⟩, ⟨eirRequiredSupport.watch⟩, ⟨eirRedirectionFeatureIsCarriedOut.watch⟩, ⟨eirOldRedirectionWithoutTheFeature.watch⟩, ⟨eirAccessMayUseOauth.watch⟩, ⟨nrfGivesTokensForTheEir.watch⟩, ⟨eirValidatesTheToken.watch⟩, ⟨eirUsesTlsInThePlmn.watch⟩]
  scenario := eirCourseOf 1 eirOffersItsService.respected ++
    eirCourseOf 2 identityCheckUsesTheOperation.respected ++
    eirCourseOf 3 amfMayCheckAtRegistration.respected ++
    eirCourseOf 4 consumerReadsTheAnswer.respected ++
    eirCourseOf 5 eirCommonClausesAreFollowed.respected ++
    eirCourseOf 6 eirContentTypesAreSupported.respected ++
    eirCourseOf 7 eirRequiredSupport.respected ++
    eirCourseOf 8 eirRedirectionFeatureIsCarriedOut.respected ++
    eirCourseOf 9 eirOldRedirectionWithoutTheFeature.respected ++
    eirCourseOf 10 eirAccessMayUseOauth.respected ++
    eirCourseOf 11 nrfGivesTokensForTheEir.respected ++
    eirCourseOf 12 eirValidatesTheToken.respected ++
    eirCourseOf 13 eirUsesTlsInThePlmn.respected
  together := Or.inr (by decide +kernel)

end FiveG.Eir
