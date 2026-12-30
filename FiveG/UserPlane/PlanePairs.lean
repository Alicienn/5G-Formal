import FiveG.UserPlane.Addresses
import FiveG.UserPlane.UsageAndPolicy

/-! Pairs of rules of 23.501 that are about the same deeds: they never concern the same act. -/
namespace FiveG.UserPlane

theorem ipIndexMayBeGiven_pcfIndexOnlyWithoutAddress : Apart ipIndexMayBeGiven pcfIndexOnlyWithoutAddress := ⟨fun x ha hb => Conduct.apart (a := ipIndexMayBeGiven.table) (b := pcfIndexOnlyWithoutAddress.table) (by decide +kernel) x ha hb⟩
theorem upfMayNotifyHeaderEvents_headerEventsNeedReporting : Apart upfMayNotifyHeaderEvents headerEventsNeedReporting := ⟨fun x ha hb => Conduct.apart (a := upfMayNotifyHeaderEvents.table) (b := headerEventsNeedReporting.table) (by decide +kernel) x ha hb⟩

end FiveG.UserPlane
