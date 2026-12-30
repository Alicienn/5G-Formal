import FiveG.UserPlane.HomeRoutedRestoration
import FiveG.UserPlane.N4Restoration
import FiveG.UserPlane.PathRestoration
import FiveG.UserPlane.ProfileRestoration
import FiveG.UserPlane.ServiceRestoration
import FiveG.UserPlane.TimingRestoration

/-! Pairs of rules of 23.527 that are about the same deeds: they never concern the same act. -/
namespace FiveG.UserPlane

theorem sessionsMoveWithinTheSet_excludedSessionsDoNotMove : Apart sessionsMoveWithinTheSet excludedSessionsDoNotMove := ⟨fun x ha hb => Conduct.apart (a := sessionsMoveWithinTheSet.table) (b := excludedSessionsDoNotMove.table) (by decide +kernel) x ha hb⟩
theorem smfMayRestoreAfterAnRelease_smfRestoresOnlyItsUpfs : Apart smfMayRestoreAfterAnRelease smfRestoresOnlyItsUpfs := ⟨fun x ha hb => Conduct.apart (a := smfMayRestoreAfterAnRelease.table) (b := smfRestoresOnlyItsUpfs.table) (by decide +kernel) x ha hb⟩
theorem suspendedPeerMayBeCleanedUp_reachablePeerIsNotCleanedUp : Apart suspendedPeerMayBeCleanedUp reachablePeerIsNotCleanedUp := ⟨fun x ha hb => Conduct.apart (a := suspendedPeerMayBeCleanedUp.table) (b := reachablePeerIsNotCleanedUp.table) (by decide +kernel) x ha hb⟩
theorem consumersMayRestore_otherDataAreNotRestored : Apart consumersMayRestore otherDataAreNotRestored := ⟨fun x ha hb => Conduct.apart (a := consumersMayRestore.table) (b := otherDataAreNotRestored.table) (by decide +kernel) x ha hb⟩
theorem smfTellsWhatCanBeRestored_smfClaimsNoMore : Apart smfTellsWhatCanBeRestored smfClaimsNoMore := ⟨fun x ha hb => Conduct.apart (a := smfTellsWhatCanBeRestored.table) (b := smfClaimsNoMore.table) (by decide +kernel) x ha hb⟩
theorem amfMayStopTssReporting_otherTsctsfKeepsTheReporting : Apart amfMayStopTssReporting otherTsctsfKeepsTheReporting := ⟨fun x ha hb => Conduct.apart (a := amfMayStopTssReporting.table) (b := otherTsctsfKeepsTheReporting.table) (by decide +kernel) x ha hb⟩

end FiveG.UserPlane
