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
  restoringSays 28 "amf" .sendsToNewIngress [.newIngressAtSource] true,
  restoringSays 29 "mb-smf" .givesMbsRestorationIndication [.newMbsSession] false,
  restoringWrites 30 "mb-smf" .mbsRestoration [.mbsRestoredAfterRestart, .mbsMulticastTransport] [(.formerLlSsm, [213]), (.formerCTeid, [219])] [(.llSsm, [213]), (.cTeid, [219])] true,
  restoringWrites 31 "mb-smf" .mbsRestoration [.mbsRestoredAfterRestart, .ingressUnicast] [(.formerIngressTunnel, [225])] [(.ingressTunnel, [225])] true,
  restoringWrites 32 "mb-smf" .newMbUpfSession [.restoringAtAnotherMbUpf, .ingressMulticast] [(.sourceGiven, [231])] [(.sourceToJoin, [231])] true,
  restoringWrites 33 "mb-smf" .newMbUpfSession [.restoringAtAnotherMbUpf, .mbsUnicastTransport] [(.endpointsWaiting, [235, 1235])] [(.endpoints, [235, 1235])] true,
  restoringWrites 34 "mb-smf" .newAddressForAmf [.newMbUpfInUse, .multicastOverN3mb] [(.newLlSsm, [213]), (.newCTeid, [219])] [(.llSsm, [213]), (.cTeid, [219])] true,
  restoringWrites 35 "mb-smf" .newAddressForSmf [.newMbUpfInUse, .multicastOverN19mb, .multicastSession] [(.newLlSsm, [213]), (.newCTeid, [219])] [(.llSsm, [213]), (.cTeid, [219]), (.transportChangeMark, [1])] true,
  restoringWrites 36 "mb-smf" .newAddressForSource [.newMbUpfInUse, .ingressUnicast] [(.newIngressTunnel, [225])] [(.ingressTunnel, [225]), (.ingressChangeMark, [1])] true
]

def mbsRestorationSubject1 : Subject where
  title := "23.527: failure of the MB-UPF"
  members := [⟨mbsRestorationIsOptional.watch⟩, ⟨mbUpfShouldNotReuseAtOnce.watch⟩, ⟨mbSmfMayRestore.watch⟩, ⟨mbsRestorationKeepsAddresses.watch⟩, ⟨mbsRestorationAsksNoNewAddress.watch⟩, ⟨newMbUpfIsSetUp.watch⟩, ⟨newMbUpfIsMadeKnown.watch⟩, ⟨newMbUpfAddressIsUsed.watch⟩, ⟨newMbsSessionsAreNotRestorations.watch⟩, ⟨restoredMbsSessionHasItsAddresses.watch⟩, ⟨newMbUpfGetsTheRightEnds.watch⟩, ⟨newAddressesAreGivenOn.watch⟩]
  scenario := mbsRestorationCourse1
  together := Or.inr (by decide +kernel)

/-- Each rule of the subject below meets each of its cases once, and is followed. -/
def mbsRestorationCourse2 : List Event := [
  restoringWrites 1 "amf" .newAddressForRan [.newAddressAtAmf] [(.newLlSsm, [213]), (.newCTeid, [219])] [(.llSsm, [213]), (.cTeid, [219])] true,
  restoringWrites 2 "amf" .newAddressForUpf [.newAddressAtSmf] [(.newLlSsm, [213]), (.newCTeid, [219])] [(.llSsm, [213]), (.cTeid, [219])] true
]

def mbsRestorationSubject2 : Subject where
  title := "23.527: failure of the MB-UPF (2)"
  members := [⟨newAddressArrivesUnchanged.watch⟩]
  scenario := mbsRestorationCourse2
  together := Or.inr (by decide +kernel)

end FiveG.UserPlane
