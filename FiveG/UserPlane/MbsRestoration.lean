import FiveG.UserPlane.RestoringEvents

/-! The rules of 23.527 8.2, and the options of 8: the restoration of MBS sessions after a failure of the MB-UPF. -/
namespace FiveG.UserPlane

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def mbsRestorationIsOptional.table : List (Line RestoringDeed RestoringCase) := [(.supportsMbUpfRestoration, [], []), (.supportsRanRestoration, [], []), (.supportsPathRestoration, [.unicastOverN3mb], []), (.restoresBroadcastByAmf, [.broadcastInFailedRan, .ranRestarted], []), (.restoresBroadcastByMbSmf, [.broadcastInFailedRan, .ranRestarted], [])]
/-- The restoration of MBS sessions after a failure of the MB-UPF, of the NG-RAN or of the N3mb path may be supported. After the restart of an NG-RAN, the AMF or the MB-SMF may restore a broadcast session. -/
abbrev mbsRestorationIsOptional : Rule (Conduct RestoringDeed RestoringCase [.supportsMbUpfRestoration, .supportsRanRestoration, .supportsPathRestoration, .restoresBroadcastByAmf, .restoresBroadcastByMbSmf]) where
  sources := [⟨"23.527", "8.2.1"⟩, ⟨"23.527", "8.3.1"⟩, ⟨"23.527", "8.3.2.1"⟩, ⟨"23.527", "8.3.2.2"⟩, ⟨"23.527", "8.3.2.3"⟩, ⟨"23.527", "8.3.3"⟩, ⟨"23.527", "8.3.4"⟩, ⟨"23.527", "8.5"⟩, ⟨"23.527", "8.6"⟩]
  strength := .may
  actors := ["MB-SMF", "MB-UPF", "AMF", "NG-RAN", "SMF", "UPF"]
  applies x := x.called mbsRestorationIsOptional.table = true
  demands x := x.done = true
  respected := ⟨.supportsMbUpfRestoration, [], true⟩
  broken := ⟨.supportsMbUpfRestoration, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsRestorationIsOptional.watch : Watch mbsRestorationIsOptional where read := restoringConducts [.supportsMbUpfRestoration, .supportsRanRestoration, .supportsPathRestoration, .restoresBroadcastByAmf, .restoresBroadcastByMbSmf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def mbUpfShouldNotReuseAtOnce.table : List (Line RestoringDeed RestoringCase) := [(.reusesOldMulticastAddress, [.justRestarted, .mbsMulticastTransport], []), (.reusesOldIngressAddress, [.justRestarted, .ingressUnicast], [])]
/-- After its restart, the MB-UPF does not use again at once the LL SSM addresses that it used for multicast transport over N3mb or N19mb, nor the ingress tunnel addresses that it used for unicast transport over N6mb or Nmb9. -/
abbrev mbUpfShouldNotReuseAtOnce : Rule (Conduct RestoringDeed RestoringCase [.reusesOldMulticastAddress, .reusesOldIngressAddress]) where
  sources := [⟨"23.527", "8.2.2"⟩]
  strength := .should
  actors := ["MB-UPF"]
  applies x := x.called mbUpfShouldNotReuseAtOnce.table = true
  demands x := x.done = false
  respected := ⟨.reusesOldMulticastAddress, [.justRestarted, .mbsMulticastTransport], false⟩
  broken := ⟨.reusesOldMulticastAddress, [.justRestarted, .mbsMulticastTransport], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbUpfShouldNotReuseAtOnce.watch : Watch mbUpfShouldNotReuseAtOnce where read := restoringConducts [.reusesOldMulticastAddress, .reusesOldIngressAddress]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def mbSmfMayRestore.table : List (Line RestoringDeed RestoringCase) := [(.startsRestoringMbs, [.mbAssociationIsBack], []), (.goesOnAsWithoutRestart, [.restorationRefused], []), (.restoresAtAnotherMbUpf, [.mbUpfFailedForGood], [])]
/-- The MB-SMF may start to restore the PFCP sessions right after the association with an MB-UPF that restarted is back. After a rejection it may go on as for an MB-UPF without restart, and when an MB-UPF failed without restart it may restore the sessions at another one. -/
abbrev mbSmfMayRestore : Rule (Conduct RestoringDeed RestoringCase [.startsRestoringMbs, .goesOnAsWithoutRestart, .restoresAtAnotherMbUpf]) where
  sources := [⟨"23.527", "8.2.2"⟩, ⟨"23.527", "8.2.3"⟩]
  strength := .may
  actors := ["MB-SMF"]
  applies x := x.called mbSmfMayRestore.table = true
  demands x := x.done = true
  respected := ⟨.startsRestoringMbs, [.mbAssociationIsBack], true⟩
  broken := ⟨.startsRestoringMbs, [.mbAssociationIsBack], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbSmfMayRestore.watch : Watch mbSmfMayRestore where read := restoringConducts [.startsRestoringMbs, .goesOnAsWithoutRestart, .restoresAtAnotherMbUpf]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def mbsRestorationKeepsAddresses.table : List (Line RestoringDeed RestoringCase) := [(.givesMbsRestorationIndication, [.mbsRestoredAfterRestart], []), (.givesOldMulticastAddress, [.mbsRestoredAfterRestart, .mbsMulticastTransport], []), (.givesOldIngressAddress, [.mbsRestoredAfterRestart, .ingressUnicast], [])]
/-- To restore an MBS session after a restart of the MB-UPF, the MB-SMF gives the MBS Restoration Indication, and the addresses used before: the LL SSM address and C-TEID for multicast transport over N3mb or N19mb, the ingress tunnel address for unicast transport over N6mb or Nmb9. -/
abbrev mbsRestorationKeepsAddresses : Rule (Conduct RestoringDeed RestoringCase [.givesMbsRestorationIndication, .givesOldMulticastAddress, .givesOldIngressAddress]) where
  sources := [⟨"23.527", "8.2.2"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called mbsRestorationKeepsAddresses.table = true
  demands x := x.done = true
  respected := ⟨.givesMbsRestorationIndication, [.mbsRestoredAfterRestart], true⟩
  broken := ⟨.givesMbsRestorationIndication, [.mbsRestoredAfterRestart], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsRestorationKeepsAddresses.watch : Watch mbsRestorationKeepsAddresses where read := restoringConducts [.givesMbsRestorationIndication, .givesOldMulticastAddress, .givesOldIngressAddress]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def mbsRestorationAsksNoNewAddress.table : List (Line RestoringDeed RestoringCase) := [(.asksNewMulticastByFlag, [.mbsRestoredAfterRestart, .mbsMulticastTransport], []), (.asksNewIngressByChoose, [.mbsRestoredAfterRestart, .ingressUnicast], [])]
/-- It then sets neither the PLLSSM flag nor the CHOOSE bit that ask for new ones. -/
abbrev mbsRestorationAsksNoNewAddress : Rule (Conduct RestoringDeed RestoringCase [.asksNewMulticastByFlag, .asksNewIngressByChoose]) where
  sources := [⟨"23.527", "8.2.2"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called mbsRestorationAsksNoNewAddress.table = true
  demands x := x.done = false
  respected := ⟨.asksNewMulticastByFlag, [.mbsRestoredAfterRestart, .mbsMulticastTransport], false⟩
  broken := ⟨.asksNewMulticastByFlag, [.mbsRestoredAfterRestart, .mbsMulticastTransport], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsRestorationAsksNoNewAddress.watch : Watch mbsRestorationAsksNoNewAddress where read := restoringConducts [.asksNewMulticastByFlag, .asksNewIngressByChoose]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def newMbUpfIsSetUp.table : List (Line RestoringDeed RestoringCase) := [(.asksToJoinTheSource, [.restoringAtAnotherMbUpf, .ingressMulticast], []), (.asksNewIngressAddress, [.restoringAtAnotherMbUpf, .ingressUnicast], []), (.asksNewMulticastAddress, [.restoringAtAnotherMbUpf, .mbsMulticastTransport], []), (.asksToSendToEndpoints, [.restoringAtAnotherMbUpf, .mbsUnicastTransport], [])]
/-- The MB-SMF asks another MB-UPF to join the multicast tree of the source or to allocate an ingress tunnel address, for multicast or unicast transport over N6mb or Nmb9; and to allocate an LL SSM address and C-TEID or to send to each endpoint, for multicast or unicast transport over N3mb or N19mb. -/
abbrev newMbUpfIsSetUp : Rule (Conduct RestoringDeed RestoringCase [.asksToJoinTheSource, .asksNewIngressAddress, .asksNewMulticastAddress, .asksToSendToEndpoints]) where
  sources := [⟨"23.527", "8.2.3"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called newMbUpfIsSetUp.table = true
  demands x := x.done = true
  respected := ⟨.asksToJoinTheSource, [.restoringAtAnotherMbUpf, .ingressMulticast], true⟩
  broken := ⟨.asksToJoinTheSource, [.restoringAtAnotherMbUpf, .ingressMulticast], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newMbUpfIsSetUp.watch : Watch newMbUpfIsSetUp where read := restoringConducts [.asksToJoinTheSource, .asksNewIngressAddress, .asksNewMulticastAddress, .asksToSendToEndpoints]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def newMbUpfIsMadeKnown.table : List (Line RestoringDeed RestoringCase) := [(.tellsAmfsMulticastSession, [.newMbUpfInUse, .multicastOverN3mb, .multicastSession], []), (.tellsAmfsBroadcastSession, [.newMbUpfInUse, .multicastOverN3mb, .broadcastSession], []), (.tellsSmfNewAddress, [.newMbUpfInUse, .multicastOverN19mb, .multicastSession], []), (.tellsSourceNewIngress, [.newMbUpfInUse, .ingressUnicast], [])]
/-- The MB-SMF then gives the new addresses: that of N3mb to the AMFs of the MBS session, that of N19mb to the SMF of a multicast session, and that of N6mb or Nmb9 to the AF, NEF or MBSF. -/
abbrev newMbUpfIsMadeKnown : Rule (Conduct RestoringDeed RestoringCase [.tellsAmfsMulticastSession, .tellsAmfsBroadcastSession, .tellsSmfNewAddress, .tellsSourceNewIngress]) where
  sources := [⟨"23.527", "8.2.3"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called newMbUpfIsMadeKnown.table = true
  demands x := x.done = true
  respected := ⟨.tellsAmfsMulticastSession, [.newMbUpfInUse, .multicastOverN3mb, .multicastSession], true⟩
  broken := ⟨.tellsAmfsMulticastSession, [.newMbUpfInUse, .multicastOverN3mb, .multicastSession], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newMbUpfIsMadeKnown.watch : Watch newMbUpfIsMadeKnown where read := restoringConducts [.tellsAmfsMulticastSession, .tellsAmfsBroadcastSession, .tellsSmfNewAddress, .tellsSourceNewIngress]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def newMbUpfAddressIsUsed.table : List (Line RestoringDeed RestoringCase) := [(.passesAddressToRan, [.newAddressAtAmf], []), (.ranChangesMulticastGroup, [.newAddressAtRan], []), (.tellsUpfNewAddress, [.newAddressAtSmf], []), (.upfChangesMulticastGroup, [.newAddressAtUpf], []), (.sendsToNewIngress, [.newIngressAtSource], [])]
/-- The AMF passes the new N3mb address on to the NG-RAN nodes, and these change over to it; the SMF gives the new N19mb address to the UPF, and this changes over to it; the AF or MBSF sends to the new ingress tunnel address. -/
abbrev newMbUpfAddressIsUsed : Rule (Conduct RestoringDeed RestoringCase [.passesAddressToRan, .ranChangesMulticastGroup, .tellsUpfNewAddress, .upfChangesMulticastGroup, .sendsToNewIngress]) where
  sources := [⟨"23.527", "8.2.3"⟩]
  strength := .must
  actors := ["AMF", "NG-RAN", "SMF", "UPF", "AF", "MBSF"]
  applies x := x.called newMbUpfAddressIsUsed.table = true
  demands x := x.done = true
  respected := ⟨.passesAddressToRan, [.newAddressAtAmf], true⟩
  broken := ⟨.passesAddressToRan, [.newAddressAtAmf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newMbUpfAddressIsUsed.watch : Watch newMbUpfAddressIsUsed where read := restoringConducts [.passesAddressToRan, .ranChangesMulticastGroup, .tellsUpfNewAddress, .upfChangesMulticastGroup, .sendsToNewIngress]

/-- The deeds of the rule below, each with the circumstances that must hold and those that must be missing. -/
def newMbsSessionsAreNotRestorations.table : List (Line RestoringDeed RestoringCase) := [(.givesMbsRestorationIndication, [.newMbsSession], [.mbsRestoredAfterRestart])]
/-- The MB-SMF gives no MBS Restoration Indication for an MBS session that did not exist before: it says that an existing one is restored. -/
abbrev newMbsSessionsAreNotRestorations : Rule (Conduct RestoringDeed RestoringCase [.givesMbsRestorationIndication]) where
  sources := [⟨"23.527", "8.2.2"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called newMbsSessionsAreNotRestorations.table = true
  demands x := x.done = false
  respected := ⟨.givesMbsRestorationIndication, [.newMbsSession], false⟩
  broken := ⟨.givesMbsRestorationIndication, [.newMbsSession], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newMbsSessionsAreNotRestorations.watch : Watch newMbsSessionsAreNotRestorations where read := restoringConducts [.givesMbsRestorationIndication]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def restoredMbsSessionHasItsAddresses.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.mbsRestoration, [.mbsRestoredAfterRestart, .mbsMulticastTransport], [], [.copies .llSsm .formerLlSsm, .copies .cTeid .formerCTeid]), (.mbsRestoration, [.mbsRestoredAfterRestart, .ingressUnicast], [], [.copies .ingressTunnel .formerIngressTunnel])]
/-- The request that restores the session of an MBS session has the very LL SSM address and C-TEID, or ingress tunnel address, that this one used before. -/
abbrev restoredMbsSessionHasItsAddresses : Rule (Writing RestoringMessage RestoringItem RestoringCase [.mbsRestoration]) where
  sources := [⟨"23.527", "8.2.2"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called restoredMbsSessionHasItsAddresses.table = true
  demands x := x.sent = true ∧ x.fits restoredMbsSessionHasItsAddresses.table = true
  respected := ⟨.mbsRestoration, [.mbsRestoredAfterRestart, .mbsMulticastTransport], [(.formerLlSsm, [213]), (.formerCTeid, [219])], [(.llSsm, [213]), (.cTeid, [219])], true⟩
  broken := ⟨.mbsRestoration, [.mbsRestoredAfterRestart, .mbsMulticastTransport], [(.formerLlSsm, [213]), (.formerCTeid, [219])], [(.llSsm, [214]), (.cTeid, [219])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restoredMbsSessionHasItsAddresses.watch : Watch restoredMbsSessionHasItsAddresses where read := restoringWritings [.mbsRestoration]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def newMbUpfGetsTheRightEnds.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.newMbUpfSession, [.restoringAtAnotherMbUpf, .ingressMulticast], [], [.copies .sourceToJoin .sourceGiven]), (.newMbUpfSession, [.restoringAtAnotherMbUpf, .mbsUnicastTransport], [], [.covers .endpoints .endpointsWaiting])]
/-- The new MB-UPF is asked to join the tree of the SSM address that the source had given, and to send to the DL F-TEIDs of all the endpoints that expect the data. -/
abbrev newMbUpfGetsTheRightEnds : Rule (Writing RestoringMessage RestoringItem RestoringCase [.newMbUpfSession]) where
  sources := [⟨"23.527", "8.2.3"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called newMbUpfGetsTheRightEnds.table = true
  demands x := x.sent = true ∧ x.fits newMbUpfGetsTheRightEnds.table = true
  respected := ⟨.newMbUpfSession, [.restoringAtAnotherMbUpf, .ingressMulticast], [(.sourceGiven, [231])], [(.sourceToJoin, [231])], true⟩
  broken := ⟨.newMbUpfSession, [.restoringAtAnotherMbUpf, .ingressMulticast], [(.sourceGiven, [231])], [(.sourceToJoin, [232])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newMbUpfGetsTheRightEnds.watch : Watch newMbUpfGetsTheRightEnds where read := restoringWritings [.newMbUpfSession]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def newAddressesAreGivenOn.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.newAddressForAmf, [.newMbUpfInUse, .multicastOverN3mb], [], [.copies .llSsm .newLlSsm, .copies .cTeid .newCTeid]), (.newAddressForSmf, [.newMbUpfInUse, .multicastOverN19mb, .multicastSession], [], [.copies .llSsm .newLlSsm, .copies .cTeid .newCTeid, .has .transportChangeMark]), (.newAddressForSource, [.newMbUpfInUse, .ingressUnicast], [], [.copies .ingressTunnel .newIngressTunnel, .has .ingressChangeMark])]
/-- The MB-SMF gives the addresses that the new MB-UPF allocated: the LL SSM address and C-TEID to the AMF and to the SMF, the ingress tunnel address to the AF, NEF or MBSF, with the event of each notification. -/
abbrev newAddressesAreGivenOn : Rule (Writing RestoringMessage RestoringItem RestoringCase [.newAddressForAmf, .newAddressForSmf, .newAddressForSource]) where
  sources := [⟨"23.527", "8.2.3"⟩]
  strength := .must
  actors := ["MB-SMF"]
  applies x := x.called newAddressesAreGivenOn.table = true
  demands x := x.sent = true ∧ x.fits newAddressesAreGivenOn.table = true
  respected := ⟨.newAddressForAmf, [.newMbUpfInUse, .multicastOverN3mb], [(.newLlSsm, [213]), (.newCTeid, [219])], [(.llSsm, [213]), (.cTeid, [219])], true⟩
  broken := ⟨.newAddressForAmf, [.newMbUpfInUse, .multicastOverN3mb], [(.newLlSsm, [213]), (.newCTeid, [219])], [(.llSsm, [214]), (.cTeid, [219])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAddressesAreGivenOn.watch : Watch newAddressesAreGivenOn where read := restoringWritings [.newAddressForAmf, .newAddressForSmf, .newAddressForSource]

/-- What the rule below wants of the values: the writing, the circumstances that must hold, those that must be missing, and the wants. -/
def newAddressArrivesUnchanged.table : List (Entry RestoringMessage RestoringItem RestoringCase) := [(.newAddressForRan, [.newAddressAtAmf], [], [.copies .llSsm .newLlSsm, .copies .cTeid .newCTeid]), (.newAddressForUpf, [.newAddressAtSmf], [], [.copies .llSsm .newLlSsm, .copies .cTeid .newCTeid])]
/-- The AMF gives the NG-RAN, and the SMF the UPF, the LL SSM address and C-TEID that the MB-SMF gave. -/
abbrev newAddressArrivesUnchanged : Rule (Writing RestoringMessage RestoringItem RestoringCase [.newAddressForRan, .newAddressForUpf]) where
  sources := [⟨"23.527", "8.2.3"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.called newAddressArrivesUnchanged.table = true
  demands x := x.sent = true ∧ x.fits newAddressArrivesUnchanged.table = true
  respected := ⟨.newAddressForRan, [.newAddressAtAmf], [(.newLlSsm, [213]), (.newCTeid, [219])], [(.llSsm, [213]), (.cTeid, [219])], true⟩
  broken := ⟨.newAddressForRan, [.newAddressAtAmf], [(.newLlSsm, [213]), (.newCTeid, [219])], [(.llSsm, [214]), (.cTeid, [219])], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newAddressArrivesUnchanged.watch : Watch newAddressArrivesUnchanged where read := restoringWritings [.newAddressForRan, .newAddressForUpf]

end FiveG.UserPlane
