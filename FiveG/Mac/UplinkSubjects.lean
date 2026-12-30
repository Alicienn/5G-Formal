import FiveG.Mac.UplinkCourses

/-! Subjects of the uplink grants and the uplink HARQ operation, each with one course of events where all their rules are at work. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

def dynamicGrantSubject : Subject where
  title := "Uplink grants on the PDCCH and in a Random Access Response"
  members := [⟨ulDelivery.watch⟩, ⟨ulForcedToggle.watch⟩, ⟨ulNdiComparison.watch⟩, ⟨grantTimers.watch⟩, ⟨ulRachLessDone.watch⟩, ⟨csGrantNdi1.watch⟩, ⟨cgType2.watch⟩]
  scenario := dynamicCourse
  together := Or.inr (by decide +kernel)

def uplinkHarqSubject : Subject where
  title := "The uplink HARQ entity and HARQ process"
  members := [⟨harqNewTransmission.watch⟩, ⟨harqRetransmission.watch⟩, ⟨raGrantProcess.watch⟩, ⟨bundleLimits.watch⟩, ⟨processStores.watch⟩, ⟨generateTransmission.watch⟩, ⟨feedbackStops.watch⟩]
  scenario := dynamicCourse
  together := Or.inr (by decide +kernel)

def configuredGrantSubject : Subject where
  title := "Configured uplink grants and their HARQ processes"
  members := [⟨cgDelivery.watch⟩, ⟨cgProcessId.watch⟩, ⟨transmissionTimers.watch⟩, ⟨feedbackStops.watch⟩, ⟨cgTimerExpiry.watch⟩, ⟨harqNewTransmission.watch⟩]
  scenario := configuredCourse
  together := Or.inr (by decide +kernel)

def cgRetransmissionSubject : Subject where
  title := "Configured grants with cg-RetransmissionTimer"
  members := [⟨cgDelivery.watch⟩, ⟨cgRetxSelection.watch⟩, ⟨cgUciToggle.watch⟩, ⟨retxSameTbs.watch⟩, ⟨transmissionTimers.watch⟩, ⟨pendingByTransmission.watch⟩, ⟨pendingCleared.watch⟩]
  scenario := retransmissionCourse
  together := Or.inr (by decide +kernel)

def grantPrioritySubject : Subject where
  title := "Prioritization between overlapping uplink grants"
  members := [⟨grantPrioritization.watch⟩, ⟨cancelledGrant.watch⟩, ⟨harqNewTransmission.watch⟩, ⟨ulDelivery.watch⟩]
  scenario := prioritizationCourse
  together := Or.inr (by decide +kernel)

end FiveG.Mac
