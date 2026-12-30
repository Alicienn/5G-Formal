import FiveG.UserPlane.Addresses
import FiveG.UserPlane.Exposure
import FiveG.UserPlane.N4Parameters
import FiveG.UserPlane.UsageAndPolicy

/-! Pairs of rules of 23.501 that are about the same deeds or the same writings: they never concern the same one, or they can both be followed there. -/
namespace FiveG.UserPlane

theorem ipIndexMayBeGiven_pcfIndexOnlyWithoutAddress : Apart ipIndexMayBeGiven pcfIndexOnlyWithoutAddress := ⟨fun x ha hb => Conduct.apart (a := ipIndexMayBeGiven.table) (b := pcfIndexOnlyWithoutAddress.table) (by decide +kernel) x ha hb⟩
theorem upfMayNotifyHeaderEvents_headerEventsNeedReporting : Apart upfMayNotifyHeaderEvents headerEventsNeedReporting := ⟨fun x ha hb => Conduct.apart (a := upfMayNotifyHeaderEvents.table) (b := headerEventsNeedReporting.table) (by decide +kernel) x ha hb⟩
def importanceGivesTheMarking_qerMarksThePacket : Agree importanceGivesTheMarking qerMarksThePacket := ⟨⟨.outgoingPacket, [.importanceListGiven, .pduWithImportance, .qerHasQfi], [(.listedMarking, [115]), (.qfiOfQer, [317])], [(.marking, [115]), (.qfi, [317])], true⟩, by decide +kernel⟩
theorem reportsMayBeJoined_joiningNeedsTheSuggestion : Apart reportsMayBeJoined joiningNeedsTheSuggestion := ⟨fun x ha hb => Conduct.apart (a := reportsMayBeJoined.table) (b := joiningNeedsTheSuggestion.table) (by decide +kernel) x ha hb⟩

end FiveG.UserPlane
