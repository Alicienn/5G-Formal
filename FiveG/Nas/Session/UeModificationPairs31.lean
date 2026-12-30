import FiveG.Nas.Session.Addresses
import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Session.UeModificationCongestion
import FiveG.Nas.Session.UeModificationInitiation
import FiveG.Nas.Session.UeModificationRejected
import FiveG.Nas.ConfigurationPairs

/-! Pairs of the rules of the UE-requested PDU session modification and release (24.501 6.4.2, 6.4.3) with rules of the same type: those that never meet, and a situation for those that do. -/
namespace FiveG.Nas

theorem sessionTypeFromStack_or_urspReportsInModification : Apart sessionTypeFromStack urspReportsInModification := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem stopsTimerAt31_or_takesCongestionBackOff : Apart stopsTimerAt31 takesCongestionBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem stopsTimerAt31_or_takesRejectBackOff : Apart stopsTimerAt31 takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem takesCongestionBackOff_or_takesRejectBackOff : Apart takesCongestionBackOff takesRejectBackOff := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
