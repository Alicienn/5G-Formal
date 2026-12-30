import FiveG.Mac.DrxCourses

/-! Subjects of discontinuous reception: the rules that work together, each with one course of events where all of them are at work. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

def drxSubject : Subject where
  title := "Discontinuous reception: Active Time, timers and cycles"
  members := [⟨drxMonitoring.watch⟩, ⟨drxSleep.watch⟩, ⟨drxOnDuration.watch⟩, ⟨drxPdcchDownlink.watch⟩, ⟨drxPdcchUplink.watch⟩, ⟨drxNewTransmission.watch⟩, ⟨drxRoundTripExpiry.watch⟩, ⟨drxDownlinkFeedback.watch⟩,
    ⟨drxSpsReceived.watch⟩, ⟨drxCgTransmitted.watch⟩, ⟨drxSidelinkGrant.watch⟩, ⟨drxCommandStops.watch⟩, ⟨drxCycleChange.watch⟩]
  scenario := drxCourse
  together := Or.inr (by decide +kernel)

def drxWakeSubject : Subject where
  title := "Discontinuous reception: LP-WUS, counter of hyper frames, and uplink outside Active Time"
  members := [⟨drxSfnCounting.watch⟩, ⟨drxLpwusStarts.watch⟩, ⟨drxMonitoring.watch⟩, ⟨drxSleep.watch⟩, ⟨drxOnDuration.watch⟩, ⟨drxQuietOutside.watch⟩, ⟨drxCsiMasking.watch⟩, ⟨drxNeverSilent.watch⟩]
  scenario := drxWakeCourse
  together := Or.inr (by decide +kernel)

def drxMbsSubject : Subject where
  title := "Discontinuous reception of MBS broadcast and multicast"
  members := [⟨drxPtmSleep.watch⟩, ⟨drxPtmOnDuration.watch⟩, ⟨drxPtmMonitoring.watch⟩, ⟨drxMonitoring.watch⟩, ⟨drxPtmNewTransmission.watch⟩, ⟨drxMulticastReceived.watch⟩, ⟨drxRoundTripExpiry.watch⟩,
    ⟨drxUnicastWithoutDrx.watch⟩, ⟨drxPtmCommandStops.watch⟩]
  scenario := drxMbsCourse
  together := Or.inr (by decide +kernel)

def drxMixedSubject : Subject where
  title := "Multicast without a DRX of its own, beside unicast DRX"
  members := [⟨drxMulticastWithoutDrx.watch⟩, ⟨drxRoundTripExpiry.watch⟩, ⟨drxMonitoring.watch⟩, ⟨drxPtmMonitoring.watch⟩]
  scenario := drxMixedCourse
  together := Or.inr (by decide +kernel)

end FiveG.Mac
