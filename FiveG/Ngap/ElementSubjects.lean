import FiveG.Ngap.ElementScenarios

/-! The subjects of the elements of the radio network layer and of the errors in messages (38.413 9.3.1 and 10), each with a course of events where all its rules are at work. -/
namespace FiveG.Ngap

def elementSubject : Subject where
  title := "NGAP: elements of the radio network layer"
  members := [⟨hasMandatoryParts.watch⟩, ⟨partsWithinRange.watch⟩, ⟨valuesWithinType.watch⟩, ⟨elementCriticalityAsAssigned.watch⟩, ⟨presentOnItsCondition.watch⟩, ⟨mayBePresent.watch⟩, ⟨ignoresParts.watch⟩,
    ⟨leavesOutUnusedValues.watch⟩, ⟨zeroSidelinkRateIsAnError.watch⟩, ⟨valuesMeanWhatTheTextSays.watch⟩, ⟨valuesAreChosenAsAdvised.watch⟩, ⟨valuesMayBe.watch⟩, ⟨setsTheValueOfTheCase.watch⟩, ⟨givesAmountsInTheirUnit.watch⟩,
    ⟨endsAfterItStarts.watch⟩, ⟨lowerValueIsHigherPriority.watch⟩, ⟨listsRecentVisitsFirst.watch⟩, ⟨timeStayedOfVisitedCells.watch⟩, ⟨nodeIdStartsItsCells.watch⟩, ⟨passesTransparentIes.watch⟩, ⟨keepsSecurityCapabilitiesWhole.watch⟩, ⟨interpretsNoOpaqueContent.watch⟩, ⟨leavesAddressesToTransportLayer.watch⟩]
  scenario := elementScenario
  together := Or.inr (by decide +kernel)

def errorSubject : Subject where
  title := "NGAP: unknown, unforeseen and erroneous protocol data"
  members := [⟨treatsErrorsByClass.watch⟩, ⟨rejectsOrTerminates.watch⟩, ⟨handlesLocally.watch⟩, ⟨ignoresAndContinues.watch⟩, ⟨handlesUnknownProcedures.watch⟩, ⟨indicatesTransferSyntaxErrors.watch⟩, ⟨reportsWhatWasWrong.watch⟩,
    ⟨causeReflectsTheEndingError.watch⟩, ⟨mayReportMore.watch⟩, ⟨readsTheWholeMessage.watch⟩, ⟨indicatesApIdErrors.watch⟩, ⟨releasesErroneousConnections.watch⟩]
  scenario := errorScenario
  together := Or.inr (by decide +kernel)

end FiveG.Ngap
