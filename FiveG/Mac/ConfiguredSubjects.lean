import FiveG.Mac.ConfiguredCourses

/-! Subjects of the transmission without dynamic scheduling and of the supplementary uplink: the rules that work together, each with one course of events where all of them are at work. -/
namespace FiveG.Mac

def spsSubject : Subject where
  title := "Semi-persistent scheduling, for unicast and for multicast"
  members := [⟨spsOccurrence.watch⟩, ⟨mbsSpsOneCell.watch⟩, ⟨mbsSpsConnectedOnly.watch⟩, ⟨activationPerCell.watch⟩, ⟨severalActive.watch⟩, ⟨configuredReleased.watch⟩, ⟨spsActivated.watch⟩]
  scenario := spsCourse
  together := Or.inr (by decide +kernel)

def configuredGrantLife : Subject where
  title := "Configured grants: configuration, times, activation, confirmation and release"
  members := [⟨cgTypeOneStored.watch⟩, ⟨cgTimeReference.watch⟩, ⟨cgPurposeTypes.watch⟩, ⟨cgTypesTogether.watch⟩, ⟨cgOccurrence.watch⟩, ⟨cgAdditionalAllocations.watch⟩, ⟨activationPerCell.watch⟩, ⟨severalActive.watch⟩,
    ⟨cgType2.watch⟩, ⟨cgNotClearedBefore.watch⟩, ⟨cgConfirmationSent.watch⟩, ⟨cgClearedOnceConfirmed.watch⟩, ⟨configuredReleased.watch⟩]
  scenario := cgLifeCourse
  together := Or.inr (by decide +kernel)

def configuredGrantUse : Subject where
  title := "Configured grants in use: availability, unused occasions, retransmission, mode-B reports"
  members := [⟨cgAvailable.watch⟩, ⟨cgUnavailableLeftOut.watch⟩, ⟨utoIndicated.watch⟩, ⟨utoBasis.watch⟩, ⟨cgRetxWaits.watch⟩, ⟨cgRetxMeans.watch⟩, ⟨modeBNoPdu.watch⟩]
  scenario := cgUseCourse
  together := Or.inr (by decide +kernel)

def configuredGrantSsb : Subject where
  title := "The SSB of configured grants for CG-SDT, RACH-less LTM cell switch and RACH-less handover"
  members := [⟨sdtGrantSsb.watch⟩, ⟨ltmGrantSsb.watch⟩, ⟨hoGrantSsb.watch⟩, ⟨noSsbRandomAccess.watch⟩]
  scenario := cgSsbCourse
  together := Or.inr (by decide +kernel)

def supplementaryUplink : Subject where
  title := "The supplementary uplink carrier"
  members := [⟨sulGrantIgnored.watch⟩, ⟨sulSwitchMeans.watch⟩, ⟨sulOneTag.watch⟩, ⟨ulDelivery.watch⟩]
  scenario := sulCourse
  together := Or.inr (by decide +kernel)

end FiveG.Mac
