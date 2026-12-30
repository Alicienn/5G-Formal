import FiveG.Pfcp.SessionScenarios
import FiveG.Pfcp.SessionFlags

/-! The flags that the tables of the session related messages ask for, held together. -/
namespace FiveG.Pfcp

/-- A session; the SMF asks the UPF to drop what it buffers, in a modification, then in the answer to a report; it has the measurement of the charging URRs stopped, then resumed; at last the S-NSSAI changes. -/
def flagScenario : List Event := course (together ++ [
  establish 1 7 (uplinkRules ++ [countingRule]), established 1 7 9 [group 8 [pdrId 1, fteidIs 1]],
  does "smf" (.circumstance dropAsked true), modify 2 9 [ie 49 [1]], modified 2 7,
  report 1 7 [ie 39 [1], group 83 [pdrId 1]], goes "smf" "upf" (sessionMessage .sessionReportResponse 9 1 [causeIs 1, ie 50 [1]]),
  does "smf" (.circumstance dropAsked false), modify 3 9 [group 9 [pdrId 1, ie 29 [0, 0, 0, 8]]], modified 3 7,
  does "smf" (.circumstance pauseAsked true), does "smf" (.circumstance resumeAsked false), modify 4 9 [ie 49 [8]], modified 4 7,
  does "smf" (.circumstance pauseAsked false), does "smf" (.circumstance resumeAsked true), modify 5 9 [ie 49 [16]], modified 5 7, does "smf" (.circumstance resumeAsked false),
  does "smf" (.circumstance "the S-NSSAI of the PDU session given before to the UP function has changed" true), modify 6 9 [ie 257 [1]], modified 6 7])

def sessionFlagsSubject : Subject where
  title := "PFCP sessions: the flags that the tables ask for"
  members := [⟨flagsSetWhenDue.watch⟩, ⟨noFlagOutsideItsCondition.watch⟩, ⟨noFlagWhereNotApplicable.watch⟩]
  scenario := flagScenario
  together := Or.inr (by decide +kernel)

def sessionElementsSubject : Subject where
  title := "PFCP sessions: the elements that the tables ask for and recommend"
  members := [⟨mandatoryElementsPresent.watch⟩, ⟨cpRecommendedElementsPresent.watch⟩]
  scenario := flagScenario
  together := Or.inr (by decide +kernel)

end FiveG.Pfcp
