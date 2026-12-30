import FiveG.Mac.BwpCourses

/-! Subjects of the bandwidth parts and of beam failure: the rules that work together, each with one course of events where all of them are at work. -/
namespace FiveG.Mac

def bwpSubject : Subject where
  title := "Switching of bandwidth parts and bwp-InactivityTimer"
  members := [⟨bwpSwitchReasons.watch⟩, ⟨bwpFirstActive.watch⟩, ⟨bwpSwitchCommon.watch⟩, ⟨hoppingBwpActive.watch⟩, ⟨activeBwpUse.watch⟩, ⟨inactiveBwpUse.watch⟩, ⟨bwpActivated.watch⟩, ⟨bwpDeactivated.watch⟩,
    ⟨noReportWithoutGrant.watch⟩, ⟨pdcchSwitchesBwp.watch⟩, ⟨rrcSwitchEffects.watch⟩, ⟨inactivityRestart.watch⟩, ⟨inactivityExpiry.watch⟩, ⟨inactivityAfterSwitch.watch⟩, ⟨raBwpSwitch.watch⟩]
  scenario := bwpCourse
  together := Or.inr (by decide +kernel)

def dormancySubject : Subject where
  title := "Dormant bandwidth part of an SCell"
  members := [⟨dormantOnlyOnSCells.watch⟩, ⟨bwpFirstActive.watch⟩, ⟨pdcchSwitchesBwp.watch⟩, ⟨dormantEntered.watch⟩, ⟨dormantBwpUse.watch⟩, ⟨activeBwpUse.watch⟩, ⟨bwpActivated.watch⟩, ⟨bwpDeactivated.watch⟩, ⟨bwpSwitchReasons.watch⟩]
  scenario := dormancyCourse
  together := Or.inr (by decide +kernel)

def bwpRaSubject : Subject where
  title := "Bandwidth parts of a Random Access procedure"
  members := [⟨raBwpSwitch.watch⟩, ⟨raStopsInactivity.watch⟩, ⟨raOnActiveBwps.watch⟩, ⟨redCapRaBwps.watch⟩, ⟨switchDuringRa.watch⟩, ⟨switchChoiceFollowed.watch⟩, ⟨bwpSwitchReasons.watch⟩]
  scenario := bwpRaCourse
  together := Or.inr (by decide +kernel)

def beamFailureSubject : Subject where
  title := "Beam failure detection and recovery without two BFD-RS sets"
  members := [⟨bfdCounts.watch⟩, ⟨bfdMaxOneSet.watch⟩, ⟨bfdCounterReset.watch⟩, ⟨bfrCeOrSr.watch⟩, ⟨bfrCancelledBySending.watch⟩, ⟨bfrDoneByGrant.watch⟩, ⟨bfrDoneByDeactivation.watch⟩, ⟨bfrConfigRestart.watch⟩, ⟨bfrDoneByRa.watch⟩]
  scenario := beamFailureCourse
  together := Or.inr (by decide +kernel)

def beamFailureSetsSubject : Subject where
  title := "Beam failure detection and recovery with two BFD-RS sets"
  members := [⟨bfdCounts.watch⟩, ⟨bfdMaxTwoSets.watch⟩, ⟨bfdCounterReset.watch⟩, ⟨bfrCeOrSr.watch⟩, ⟨bfrCancelledBySending.watch⟩, ⟨bfrDoneByGrant.watch⟩, ⟨bfrDoneByRa.watch⟩]
  scenario := beamFailureSetsCourse
  together := Or.inr (by decide +kernel)

def deactivatedScgSubject : Subject where
  title := "Bandwidth part and beam failure of the PSCell of a deactivated SCG"
  members := [⟨bwpDeactivated.watch⟩, ⟨inactiveBwpUse.watch⟩, ⟨bfdOnDeactivatedScg.watch⟩, ⟨bfdCounts.watch⟩, ⟨bfdMaxOneSet.watch⟩]
  scenario := deactivatedScgCourse
  together := Or.inr (by decide +kernel)

end FiveG.Mac
