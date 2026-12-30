import FiveG.UserPlane.MbsRestoration

/-! The rules of `MbsRestoration.lean` together, each subject with a course where all of them are at work. -/
namespace FiveG.UserPlane

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def mbsRestorationCourse1 : List Event := [
  restoringSays 1 "mb-smf" .supportsMbUpfRestoration [] true,
  restoringSays 2 "mb-smf" .supportsRanRestoration [] true,
  restoringSays 3 "mb-smf" .supportsPathRestoration [.unicastOverN3mb] true,
  restoringSays 4 "mb-smf" .restoresBroadcastByAmf [.broadcastInFailedRan, .ranRestarted] true,
  restoringSays 5 "mb-smf" .restoresBroadcastByMbSmf [.broadcastInFailedRan, .ranRestarted] true,
  restoringSays 6 "mb-upf" .reusesOldMulticastAddress [.justRestarted, .mbsMulticastTransport] false,
  restoringSays 7 "mb-upf" .reusesOldIngressAddress [.justRestarted, .ingressUnicast] false,
  restoringSays 8 "mb-smf" .startsRestoringMbs [.mbAssociationIsBack] true,
  restoringSays 9 "mb-smf" .goesOnAsWithoutRestart [.restorationRefused] true,
  restoringSays 10 "mb-smf" .restoresAtAnotherMbUpf [.mbUpfFailedForGood] true,
  restoringSays 11 "mb-smf" .givesMbsRestorationIndication [.mbsRestoredAfterRestart] true,
  restoringSays 12 "mb-smf" .givesOldMulticastAddress [.mbsRestoredAfterRestart, .mbsMulticastTransport] true,
  restoringSays 13 "mb-smf" .givesOldIngressAddress [.mbsRestoredAfterRestart, .ingressUnicast] true,
  restoringSays 14 "mb-smf" .asksNewMulticastByFlag [.mbsRestoredAfterRestart, .mbsMulticastTransport] false,
  restoringSays 15 "mb-smf" .asksNewIngressByChoose [.mbsRestoredAfterRestart, .ingressUnicast] false,
  restoringSays 16 "mb-smf" .asksToJoinTheSource [.restoringAtAnotherMbUpf, .ingressMulticast] true,
  restoringSays 17 "mb-smf" .asksNewIngressAddress [.restoringAtAnotherMbUpf, .ingressUnicast] true,
  restoringSays 18 "mb-smf" .asksNewMulticastAddress [.restoringAtAnotherMbUpf, .mbsMulticastTransport] true,
  restoringSays 19 "mb-smf" .asksToSendToEndpoints [.restoringAtAnotherMbUpf, .mbsUnicastTransport] true,
  restoringSays 20 "mb-smf" .tellsAmfsMulticastSession [.newMbUpfInUse, .multicastOverN3mb, .multicastSession] true,
  restoringSays 21 "mb-smf" .tellsAmfsBroadcastSession [.newMbUpfInUse, .multicastOverN3mb, .broadcastSession] true,
  restoringSays 22 "mb-smf" .tellsSmfNewAddress [.newMbUpfInUse, .multicastOverN19mb, .multicastSession] true,
  restoringSays 23 "mb-smf" .tellsSourceNewIngress [.newMbUpfInUse, .ingressUnicast] true,
  restoringSays 24 "amf" .passesAddressToRan [.newAddressAtAmf] true,
  restoringSays 25 "amf" .ranChangesMulticastGroup [.newAddressAtRan] true,
  restoringSays 26 "amf" .tellsUpfNewAddress [.newAddressAtSmf] true,
  restoringSays 27 "amf" .upfChangesMulticastGroup [.newAddressAtUpf] true,
  restoringSays 28 "amf" .sendsToNewIngress [.newIngressAtSource] true
]

def mbsRestorationSubject1 : Subject where
  title := "23.527: failure of the MB-UPF"
  members := [⟨mbsRestorationIsOptional.watch⟩, ⟨mbUpfShouldNotReuseAtOnce.watch⟩, ⟨mbSmfMayRestore.watch⟩, ⟨mbsRestorationKeepsAddresses.watch⟩, ⟨mbsRestorationAsksNoNewAddress.watch⟩, ⟨newMbUpfIsSetUp.watch⟩, ⟨newMbUpfIsMadeKnown.watch⟩, ⟨newMbUpfAddressIsUsed.watch⟩]
  scenario := mbsRestorationCourse1
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
