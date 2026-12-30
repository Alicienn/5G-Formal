import FiveG.UserPlane.HomeRoutedRestoration
import FiveG.UserPlane.MbsAccessRestoration
import FiveG.UserPlane.N4Restoration
import FiveG.UserPlane.PathRestoration
import FiveG.UserPlane.ProfileRestoration
import FiveG.UserPlane.ServiceRestoration
import FiveG.UserPlane.TimingRestoration
import FiveG.UserPlane.WarningRestoration

/-! Pairs of rules of 23.527 that are about the same deeds or the same writings: they never concern the same one, or they can both be followed there. -/
namespace FiveG.UserPlane

theorem restorationIsIndicated_newSessionsAreNotRestorations : Apart restorationIsIndicated newSessionsAreNotRestorations := ⟨fun x ha hb => Conduct.apart (a := restorationIsIndicated.table) (b := newSessionsAreNotRestorations.table) (by decide +kernel) x ha hb⟩
theorem sessionsMoveWithinTheSet_excludedSessionsDoNotMove : Apart sessionsMoveWithinTheSet excludedSessionsDoNotMove := ⟨fun x ha hb => Conduct.apart (a := sessionsMoveWithinTheSet.table) (b := excludedSessionsDoNotMove.table) (by decide +kernel) x ha hb⟩
def heartbeatHasTheOwnStartTime_heartbeatOfASetKeepsItsTime : Agree heartbeatHasTheOwnStartTime heartbeatOfASetKeepsItsTime := ⟨⟨.heartbeat, [.justRestarted, .smfOfSetRestarted, .setProceduresUsed], [(.ownStartTime, [37]), (.startTimeBefore, [37])], [(.startTime, [37])], true⟩, by decide +kernel⟩
theorem smfMayRestoreAfterAnRelease_smfRestoresOnlyItsUpfs : Apart smfMayRestoreAfterAnRelease smfRestoresOnlyItsUpfs := ⟨fun x ha hb => Conduct.apart (a := smfMayRestoreAfterAnRelease.table) (b := smfRestoresOnlyItsUpfs.table) (by decide +kernel) x ha hb⟩
theorem suspendedPeerMayBeCleanedUp_reachablePeerIsNotCleanedUp : Apart suspendedPeerMayBeCleanedUp reachablePeerIsNotCleanedUp := ⟨fun x ha hb => Conduct.apart (a := suspendedPeerMayBeCleanedUp.table) (b := reachablePeerIsNotCleanedUp.table) (by decide +kernel) x ha hb⟩
def suspendedPeerMayBeCleanedUp_suspendedServiceIsCleanedUp : Agree suspendedPeerMayBeCleanedUp suspendedServiceIsCleanedUp := ⟨⟨.cleansUpAfterFailure, [.peerReportedSuspended, .cannotReachPeer, .peerServiceReportedSuspended], true⟩, by decide +kernel⟩
theorem reachablePeerIsNotCleanedUp_suspendedServiceIsCleanedUp : Apart reachablePeerIsNotCleanedUp suspendedServiceIsCleanedUp := ⟨fun x ha hb => Conduct.apart (a := reachablePeerIsNotCleanedUp.table) (b := suspendedServiceIsCleanedUp.table) (by decide +kernel) x ha hb⟩
theorem consumersMayRestore_otherDataAreNotRestored : Apart consumersMayRestore otherDataAreNotRestored := ⟨fun x ha hb => Conduct.apart (a := consumersMayRestore.table) (b := otherDataAreNotRestored.table) (by decide +kernel) x ha hb⟩
theorem smfTellsWhatCanBeRestored_smfClaimsNoMore : Apart smfTellsWhatCanBeRestored smfClaimsNoMore := ⟨fun x ha hb => Conduct.apart (a := smfTellsWhatCanBeRestored.table) (b := smfClaimsNoMore.table) (by decide +kernel) x ha hb⟩
def reloadedWarningIsTheSame_warningAreaIsTheReloadedCells : Agree reloadedWarningIsTheSame warningAreaIsTheReloadedCells := ⟨⟨.reloadedWarning, [.resendingWarnings], [(.firstMessageIdentifier, [189]), (.firstSerialNumber, [193]), (.ranIdentityReceived, [173]), (.relevantCells, [199])], [(.messageIdentifier, [189]), (.serialNumber, [193]), (.ranIdentity, [173]), (.warningArea, [199])], true⟩, by decide +kernel⟩
theorem ranListIsThatOfTheAmf_anotherAmfOfTheSetIsAsked : Apart ranListIsThatOfTheAmf anotherAmfOfTheSetIsAsked := ⟨fun x ha hb => Writing.apart (a := ranListIsThatOfTheAmf.table) (b := anotherAmfOfTheSetIsAsked.table) (by decide +kernel) x ha.1 hb⟩
theorem amfMayStopTssReporting_otherTsctsfKeepsTheReporting : Apart amfMayStopTssReporting otherTsctsfKeepsTheReporting := ⟨fun x ha hb => Conduct.apart (a := amfMayStopTssReporting.table) (b := otherTsctsfKeepsTheReporting.table) (by decide +kernel) x ha hb⟩

end FiveG.UserPlane
