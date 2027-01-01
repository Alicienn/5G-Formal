import FiveG.Nas.Registration.UpdateVocabulary

/-! The acceptance of the registration for mobility and periodic registration update, about slices, sessions, paging restriction and unavailability (24.501 5.5.1.3.4) -/
namespace FiveG.Nas

def allowsActivePdnSlicesCases : List StepCase :=
  [([forUpdate, saidEmmRegistered, hasN26Interface, hasPdnSlice], [], [allowsPdnSlices])]

/-- If the UE status IE says that the UE is in EMM-REGISTERED and the AMF supports N26, the allowed NSSAI has the S-NSSAI of each active PDN connection for which interworking to 5GS is supported. -/
abbrev allowsActivePdnSlices : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase allowsActivePdnSlicesCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (saidEmmRegistered, true), (hasN26Interface, true), (hasPdnSlice, true)], deed := allowsPdnSlices, done := true }
  broken := { facts := [(forUpdate, true), (saidEmmRegistered, true), (hasN26Interface, true), (hasPdnSlice, true)], deed := allowsPdnSlices, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowsActivePdnSlices.watch : Watch allowsActivePdnSlices where read := fun es => onlyAbout (allowsActivePdnSlicesCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def replacementInUpdateCases : List StepCase :=
  [([forUpdate, providesAltMapping], [], [putsAlternativeNssai, startsT3550Here, entersCommonInitiated]),
   ([forUpdate, providesAltMapping, altMissingAllowed], [], [putsAltInAllowed]),
   ([forUpdate, providesAltMapping, altMissingConfigured], [], [putsAltInConfigured]),
   ([forUpdate, someReplacedBack], [allReplacedBack], [putsAltWithoutBack, startsT3550Here, entersCommonInitiated]),
   ([forUpdate, allReplacedBack], [], [putsEmptyAlt, startsT3550Here, entersCommonInitiated]),
   ([forUpdate, replacedLeftAos], [], [putsAllowedWithoutReplaced, startsT3550Here, entersCommonInitiated])]

/-- At an update, the AMF that gives a UE supporting slice replacement the mapping to an alternative S-NSSAI includes in the REGISTRATION ACCEPT the Alternative NSSAI IE, and the alternative S-NSSAI in the allowed or partially allowed NSSAI and in the configured NSSAI where the UE lacks it. When a replaced S-NSSAI is available again, it gives an alternative NSSAI without it and its alternative, and one of length zero when all are; when a replaced S-NSSAI is unsupported because the UE left its NS-AoS while its alternative is available, it gives the allowed and partially allowed NSSAI without it. In all these cases it starts T3550 and enters 5GMM-COMMON-PROCEDURE-INITIATED. -/
abbrev replacementInUpdate : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase replacementInUpdateCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (providesAltMapping, true)], deed := putsAlternativeNssai, done := true }
  broken := { facts := [(forUpdate, true), (providesAltMapping, true)], deed := putsAlternativeNssai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacementInUpdate.watch : Watch replacementInUpdate where read := fun es => onlyAbout (replacementInUpdateCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def pendingSharesNssrgCases : List StepCase :=
  [([forUpdate, subscriptionHasNssrg, givesPendingNow, givesAllowedNow], [], [sharesNssrgWithPending])]

/-- With a pending NSSAI, if the subscription information has NSSRG information, the S-NSSAIs of the pending and of the allowed NSSAI have a common NSSRG value. -/
abbrev pendingSharesNssrg : Rule (Step givesSlicesInAccept) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase pendingSharesNssrgCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (subscriptionHasNssrg, true), (givesPendingNow, true), (givesAllowedNow, true)], deed := sharesNssrgWithPending, done := true }
  broken := { facts := [(forUpdate, true), (subscriptionHasNssrg, true), (givesPendingNow, true), (givesAllowedNow, true)], deed := sharesNssrgWithPending, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingSharesNssrg.watch : Watch pendingSharesNssrg where read := fun es => onlyAbout (pendingSharesNssrgCases.flatMap (·.2.2)) (networkSteps givesSlicesInAccept .whole es)

def keepsSessionsWithoutSupportCases : List StepCase :=
  [([forUpdate, acceptHas "IMS voice over PS session not supported"], [sessionSaidGone], [releasesPersistent]),
   ([forUpdate, acceptHas "emergency services not supported", emergencyPlaneUp], [sessionSaidGone], [dropsEmergencySessionLocally])]

/-- Unless the AMF says in the PDU session status IE that the session is inactive, the UE does not release locally a persistent PDU session because the network does not support IMS voice over PS sessions in N1 mode, nor an emergency PDU session with user-plane resources established because it does not support emergency services there. -/
abbrev keepsSessionsWithoutSupport : Rule (Step takesAcceptInterworking) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsSessionsWithoutSupportCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, true), (acceptHas "IMS voice over PS session not supported", true), (sessionSaidGone, false)], deed := releasesPersistent, done := false }
  broken := { facts := [(forUpdate, true), (acceptHas "IMS voice over PS session not supported", true), (sessionSaidGone, false)], deed := releasesPersistent, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsSessionsWithoutSupport.watch : Watch keepsSessionsWithoutSupport where read := fun es => onlyAbout (keepsSessionsWithoutSupportCases.flatMap (·.2.2)) (ueSteps takesAcceptInterworking .whole es)

def settlesPagingRestrictionCases : List StepCase :=
  [([forUpdate, servesMusim], [askedRestriction], [endsRestriction]),
   ([forUpdate, askedRestriction, canRestrictPaging, grantsPagingRestriction], [], [saysRestrictionAccepted, storesRestrictionAsked]),
   ([forUpdate, askedRestriction, canRestrictPaging], [grantsPagingRestriction], [saysRestrictionRejected, discardsRestrictionAsked, endsRestriction])]

/-- If a MUSIM UE asks for no paging restriction, the AMF deletes any it has stored and stops restricting paging. If the UE asks for one and the AMF supports it, the AMF answers in the 5GS additional request result IE: it stores and enforces a restriction that it accepts; it discards one that it rejects, deletes any it has stored and stops restricting paging. -/
abbrev settlesPagingRestriction : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase settlesPagingRestrictionCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (servesMusim, true), (askedRestriction, false)], deed := endsRestriction, done := true }
  broken := { facts := [(forUpdate, true), (servesMusim, true), (askedRestriction, false)], deed := endsRestriction, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def settlesPagingRestriction.watch : Watch settlesPagingRestriction where read := fun es => onlyAbout (settlesPagingRestrictionCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def releasesForMusimAskCases : List StepCase :=
  [([forUpdate, servesMusim, askedConnectionRelease, canReleaseOnAsk], [], [releasesAfterAskedUpdate])]

/-- If a MUSIM UE asks for the release of the NAS signalling connection and the AMF supports it, the AMF initiates this release after the update is completed. -/
abbrev releasesForMusimAsk : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase releasesForMusimAskCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (servesMusim, true), (askedConnectionRelease, true), (canReleaseOnAsk, true)], deed := releasesAfterAskedUpdate, done := true }
  broken := { facts := [(forUpdate, true), (servesMusim, true), (askedConnectionRelease, true), (canReleaseOnAsk, true)], deed := releasesAfterAskedUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesForMusimAsk.watch : Watch releasesForMusimAsk where read := fun es => onlyAbout (releasesForMusimAskCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def forgetsOldUnavailabilityCases : List StepCase :=
  [([forUpdate], [registrationRequestHad "the Unavailability information IE"], [forgetsUnavailability])]

/-- If the UE gives no Unavailability information IE, the AMF deletes what it has stored of a former one. -/
abbrev forgetsOldUnavailability : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase forgetsOldUnavailabilityCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (registrationRequestHad "the Unavailability information IE", false)], deed := forgetsUnavailability, done := true }
  broken := { facts := [(forUpdate, true), (registrationRequestHad "the Unavailability information IE", false)], deed := forgetsUnavailability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgetsOldUnavailability.watch : Watch forgetsOldUnavailability where read := fun es => onlyAbout (forgetsOldUnavailabilityCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def amfDropsMaPlaneCases : List StepCase :=
  [([forUpdate], [maOnOther], [maReleasedWhole]),
   ([forUpdate, maOnOther], [], [maPlaneReleasedHere])]

/-- The AMF releases locally an MA PDU session whose only user plane resources are on the access of the message, when the UE says that it has none there; if there are some on both accesses, it releases locally only those of this access. -/
abbrev amfDropsMaPlane : Rule (Step amfFindsMaPlaneGone) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfDropsMaPlaneCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (maOnOther, false)], deed := maReleasedWhole, done := true }
  broken := { facts := [(forUpdate, true), (maOnOther, false)], deed := maReleasedWhole, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfDropsMaPlane.watch : Watch amfDropsMaPlane where read := fun es => onlyAbout (amfDropsMaPlaneCases.flatMap (·.2.2)) (networkSteps amfFindsMaPlaneGone .whole es)

def ueDropsMaPlaneCases : List StepCase :=
  [([forUpdate], [maOnOther, statusIgnoredAfterS1], [maReleasedWhole]),
   ([forUpdate, maOnOther], [statusIgnoredAfterS1], [maPlaneReleasedHere]),
   ([forUpdate, maWithMbs], [maOnOther, statusIgnoredAfterS1], [leavesMaMbs]),
   ([forUpdate, maWithMbs, maOnOther, over .gpp], [statusIgnoredAfterS1], [leavesMaMbs])]

/-- The same in the UE, when the AMF says that it has no user plane resources there, unless the UE ignores the PDU session status IE after an inter-system change; it leaves locally the multicast MBS sessions associated with the MA PDU session if it releases the session, or its resources over 3GPP access. -/
abbrev ueDropsMaPlane : Rule (Step ueFindsMaPlaneGone) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueDropsMaPlaneCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, true), (maOnOther, false), (statusIgnoredAfterS1, false)], deed := maReleasedWhole, done := true }
  broken := { facts := [(forUpdate, true), (maOnOther, false), (statusIgnoredAfterS1, false)], deed := maReleasedWhole, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueDropsMaPlane.watch : Watch ueDropsMaPlane where read := fun es => onlyAbout (ueDropsMaPlaneCases.flatMap (·.2.2)) (ueSteps ueFindsMaPlaneGone .whole es)

def readsBothAsThisAccessCases : List StepCase :=
  [([acceptHas "the result both accesses"], [registeredOnOther], [holdsRegisteredHere])]

/-- If the result names both accesses while the UE is not registered over the other one, the UE considers itself registered only to the access of the message. -/
abbrev readsBothAsThisAccess : Rule (Step takesAcceptResult) where
  sources := [⟨"24.501", "5.5.1.2.7"⟩, ⟨"24.501", "5.5.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase readsBothAsThisAccessCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "the result both accesses", true), (registeredOnOther, false)], deed := holdsRegisteredHere, done := true }
  broken := { facts := [(acceptHas "the result both accesses", true), (registeredOnOther, false)], deed := holdsRegisteredHere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readsBothAsThisAccess.watch : Watch readsBothAsThisAccess where read := fun es => onlyAbout (readsBothAsThisAccessCases.flatMap (·.2.2)) (ueSteps takesAcceptResult .whole es)

end FiveG.Nas
