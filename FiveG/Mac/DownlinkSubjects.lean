import FiveG.Mac.DownlinkCourses

/-! Subjects of the downlink data transfer, the PCH and the BCH: the rules that work together, each with one course of events where all of them are at work. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

def downlinkSubject : Subject where
  title := "Downlink assignments and the downlink HARQ operation"
  members := [⟨dlForcedToggle.watch⟩, ⟨dlNdiComparison.watch⟩, ⟨dlStopsTimers.watch⟩, ⟨dlRachLessDone.watch⟩, ⟨dlDelivery.watch⟩, ⟨dlCsNotToggled.watch⟩, ⟨spsDeactivated.watch⟩, ⟨spsActivated.watch⟩,
    ⟨configuredReception.watch⟩, ⟨spsProcessId.watch⟩, ⟨tbAllocation.watch⟩, ⟨tbNewOrRetx.watch⟩, ⟨tbDecoding.watch⟩, ⟨tbDelivery.watch⟩, ⟨tbAcknowledgement.watch⟩, ⟨demultiplexing.watch⟩]
  scenario := downlinkCourse
  together := Or.inr (by decide +kernel)

def broadcastSubject : Subject where
  title := "Broadcast reception, PCH, BCH and multicast demultiplexing"
  members := [⟨broadcastReads.watch⟩, ⟨tbAllocation.watch⟩, ⟨tbNewOrRetx.watch⟩, ⟨tbDecoding.watch⟩, ⟨tbDelivery.watch⟩, ⟨tbAcknowledgement.watch⟩, ⟨pchReception.watch⟩, ⟨bchReception.watch⟩,
    ⟨demultiplexing.watch⟩, ⟨unconfiguredLcid.watch⟩, ⟨dlRachLessDone.watch⟩]
  scenario := broadcastCourse
  together := Or.inr (by decide +kernel)

end FiveG.Mac
