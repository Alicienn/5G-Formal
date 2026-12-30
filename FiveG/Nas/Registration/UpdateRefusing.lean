import FiveG.Nas.Registration.Vocabulary

/-! How the network rejects a registration for mobility and periodic registration update (24.501 5.5.1.3.5) -/
namespace FiveG.Nas

def handlesMmeIntegrityFailureCases : List StepCase :=
  [([forUpdate, afterS1Change, mmeIntegrityFailed, contextFound], [], [handlesAsAccepted]),
   ([forUpdate, mmeIntegrityFailed, mustRejectUpdate], [], [rejectsWith 9])]

/-- Told that the TRACKING AREA UPDATE REQUEST failed the integrity check in the MME, an AMF that retrieves the current 5G NAS security context goes on as 5.5.1.3.4 says; if it has to reject the update, it does so with #9. -/
abbrev handlesMmeIntegrityFailure : Rule (Step amfGetsUpdate) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase handlesMmeIntegrityFailureCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (afterS1Change, true), (mmeIntegrityFailed, true), (contextFound, true)], deed := handlesAsAccepted, done := true }
  broken := { facts := [(forUpdate, true), (afterS1Change, true), (mmeIntegrityFailed, true), (contextFound, true)], deed := handlesAsAccepted, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesMmeIntegrityFailure.watch : Watch handlesMmeIntegrityFailure where read := fun es => onlyAbout (handlesMmeIntegrityFailureCases.flatMap (·.2.2)) (networkSteps amfGetsUpdate .whole es)

def mayIdentifyAfterMmeFailureCases : List StepCase :=
  [([forUpdate, afterS1Change, mmeIntegrityFailed], [contextFound], [asksIdentityForUpdate])]

/-- If it cannot retrieve that context, or the UE sent no ngKSI or 5G-GUTI, it may start the identification procedure. -/
abbrev mayIdentifyAfterMmeFailure : Rule (Step amfGetsUpdate) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayIdentifyAfterMmeFailureCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (afterS1Change, true), (mmeIntegrityFailed, true), (contextFound, false)], deed := asksIdentityForUpdate, done := true }
  broken := { facts := [(forUpdate, true), (afterS1Change, true), (mmeIntegrityFailed, true), (contextFound, false)], deed := asksIdentityForUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayIdentifyAfterMmeFailure.watch : Watch mayIdentifyAfterMmeFailure where read := fun es => onlyAbout (mayIdentifyAfterMmeFailureCases.flatMap (·.2.2)) (networkSteps amfGetsUpdate .whole es)

def rejectsWhenDisasterEndsCases : List StepCase :=
  [([forUpdate, disasterEndedHere, plmnForbiddenForUe], [], [rejectsWith 11]),
   ([forUpdate, disasterEndedHere], [plmnForbiddenForUe], [rejectsWith 13])]

/-- Rejecting the update of a UE that supports MINT because the disaster condition no longer applies where it is, the network uses #11 if the PLMN is forbidden for the UE, and #13 otherwise. -/
abbrev rejectsWhenDisasterEnds : Rule (Step refusesInitial) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.inCase rejectsWhenDisasterEndsCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (disasterEndedHere, true), (plmnForbiddenForUe, true)], deed := rejectsWith 11, done := true }
  broken := { facts := [(forUpdate, true), (disasterEndedHere, true), (plmnForbiddenForUe, true)], deed := rejectsWith 11, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsWhenDisasterEnds.watch : Watch rejectsWhenDisasterEnds where read := fun es => onlyAbout (rejectsWhenDisasterEndsCases.flatMap (·.2.2)) (networkSteps refusesInitial .whole es)

end FiveG.Nas
