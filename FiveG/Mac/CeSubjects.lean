import FiveG.Mac.CeCourses

/-! Subjects of the handling of the MAC CEs (38.321 5.18). -/
namespace FiveG.Mac

def ceActivationSubject : Subject where
  title := "MAC CEs for lower layers, what they activate, and what is deactivated without them"
  members := [⟨ceToLowerLayers.watch⟩, ⟨networkMaySendCe.watch⟩, ⟨onDemandSsbToUpper.watch⟩, ⟨pathlossOffsetKeepsRrc.watch⟩, ⟨subConfigurationsMay.watch⟩, ⟨predictionMay.watch⟩, ⟨initiallyDeactivated.watch⟩,
    ⟨candidateDeactivation.watch⟩, ⟨candidateTciLeftOut.watch⟩, ⟨gapCommands.watch⟩, ⟨gapCommandNeedsConfiguration.watch⟩, ⟨ppwInitiallyDeactivated.watch⟩, ⟨psiDiscardToUpper.watch⟩]
  scenario := ceActivationCourse
  together := Or.inr (by decide +kernel)

def ceRateSubject : Subject where
  title := "Recommended bit rates and bit rate queries"
  members := [⟨recommendedRateToUpper.watch⟩, ⟨networkMayRecommendRate.watch⟩, ⟨rateQueryTriggered.watch⟩, ⟨rateQueryOnRequestOnly.watch⟩, ⟨bitRateQuerySent.watch⟩, ⟨ulRateListing.watch⟩, ⟨ulRateControlSent.watch⟩, ⟨ulRateQueryDone.watch⟩]
  scenario := ceRateCourse
  together := Or.inr (by decide +kernel)

def ceLtmSubject : Subject where
  title := "The LTM Cell Switch Command MAC CEs"
  members := [⟨networkMayCommandLtm.watch⟩, ⟨enhancedLtmCommand.watch⟩, ⟨ltmSwitchToUpper.watch⟩, ⟨ltmWaitsForReset.watch⟩, ⟨ltmRachLess.watch⟩, ⟨ltmSrConfiguration.watch⟩, ⟨ltmTciToLower.watch⟩]
  scenario := ceLtmCourse
  together := Or.inr (by decide +kernel)

def iabCeSubject : Subject where
  title := "MAC CEs of an IAB node"
  members := [⟨iabTimingOffset.watch⟩, ⟨iabSlots.watch⟩, ⟨guardSymbolsToLower.watch⟩, ⟨iabQueryMay.watch⟩, ⟨iabQueryNotTwice.watch⟩, ⟨iabQuerySent.watch⟩]
  scenario := iabCourse
  together := Or.inr (by decide +kernel)

def ncrCeSubject : Subject where
  title := "MAC CEs of a network-controlled repeater"
  members := [⟨ncrBackhaulBeam.watch⟩, ⟨ncrAccessLinkBeam.watch⟩]
  scenario := ncrCourse
  together := Or.inr (by decide +kernel)

end FiveG.Mac
