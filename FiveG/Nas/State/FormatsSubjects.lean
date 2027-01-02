import FiveG.Nas.State.Formats
import FiveG.Nas.Story

/-! The subjects of: How a NAS message is made up, the causes related to the subscription, and how timers get values from other timers (24.501 8 to 10, annex A.2). Then the rules about the same cause that never meet. -/
namespace FiveG.Nas

def formats0Scenario : List Event :=
  story 1000 "Formats0r0c0" (know [isUe, isPlain] ++ on composesNas [putsPlainParts] ++ ends)
  ++ story 1100 "Formats0r0c1" (know [isUe, ofSessionProtocol, isPlain] ++ on composesNas [putsSessionOctet, putsPtiOctet] ++ ends)
  ++ story 1200 "Formats0r0c2" (know [isUe, isProtected] ++ on composesNas [putsProtectedParts] ++ ends)
  ++ story 1300 "Formats0r0n" (know [isNetwork, isPlain] ++ on composesNas [putsPlainParts] ++ ends)
  ++ story 1400 "Formats0r1c0" (know [isUe, isPlain] ++ on composesNas [putsImperativeFirst, putsHalvesInOrder] ++ ends)
  ++ story 1500 "Formats0r1n" (know [isNetwork, isPlain] ++ on composesNas [putsImperativeFirst, putsHalvesInOrder] ++ ends)
  ++ story 1600 "Formats0r2c0" (know [isUe, isPlain] ++ lack [ofSessionProtocol] ++ on composesNas [] [putsSessionOctet, putsPtiOctet] ++ ends)
  ++ story 1700 "Formats0r2n" (know [isNetwork, isPlain] ++ lack [ofSessionProtocol] ++ on composesNas [] [putsSessionOctet, putsPtiOctet] ++ ends)
  ++ story 1800 "Formats0r3c0" (know [isUe] ++ lack [repetitionSpecified] ++ on composesNas [] [repeatsIe] ++ ends)
  ++ story 1900 "Formats0r3n" (know [isNetwork] ++ lack [repetitionSpecified] ++ on composesNas [] [repeatsIe] ++ ends)
  ++ story 2000 "Formats0r4c0" (know [isUe, is5gmm] ++ on composesNas [putsHeaderType] ++ ends)
  ++ story 2100 "Formats0r4c1" (know [isUe, is5gmm, isPlain] ++ lack [isProtected] ++ on composesNas [codesHeaderZero] ++ ends)
  ++ story 2200 "Formats0r4n" (know [isNetwork, is5gmm] ++ on composesNas [putsHeaderType] ++ ends)
  ++ story 2300 "Formats0r5c0" (know [isUe, is5gmm] ++ on composesNas [] [codesHeaderReserved] ++ ends)
  ++ story 2400 "Formats0r5c1" (know [isUe, is5gmm] ++ lack [isSmc] ++ on composesNas [] [codesHeaderNew] ++ ends)
  ++ story 2500 "Formats0r5c2" (know [isUe, is5gmm] ++ lack [isSmcComplete] ++ on composesNas [] [codesHeaderNewCiphered] ++ ends)
  ++ story 2600 "Formats0r5c3" (know [isUe, is5gmm, isProtected] ++ lack [isPlain] ++ on composesNas [] [codesHeaderZero] ++ ends)
  ++ story 2700 "Formats0r5n" (know [isNetwork, is5gmm] ++ on composesNas [] [codesHeaderReserved] ++ ends)
  ++ story 2800 "Formats0r6c0" (know [isUe, is5gmm, isSmc] ++ on composesNas [codesHeaderNew] ++ ends)
  ++ story 2900 "Formats0r6c1" (know [isUe, is5gmm, isSmcComplete] ++ on composesNas [codesHeaderNewCiphered] ++ ends)
  ++ story 3000 "Formats0r6n" (know [isNetwork, is5gmm, isSmc] ++ on composesNas [codesHeaderNew] ++ ends)
  ++ story 3100 "Formats0r7c0" (know [isUe, isProtected, contextAndSecurityOn] ++ on composesNas [putsMac] ++ ends)
  ++ story 3200 "Formats0r7n" (know [isNetwork, isProtected, contextAndSecurityOn] ++ on composesNas [putsMac] ++ ends)
  ++ story 3300 "Formats0r8c0" (know [isUe, isProtected] ++ on composesNas [putsWholePlain] ++ ends)
  ++ story 3400 "Formats0r8n" (know [isNetwork, isProtected] ++ on composesNas [putsWholePlain] ++ ends)
  ++ story 3500 "Formats0r9c0" (know [isUe] ++ on composesNas [] [nestsProtected] ++ ends)
  ++ story 3600 "Formats0r9n" (know [isNetwork] ++ on composesNas [] [nestsProtected] ++ ends)

def formats0Subject : Subject where
  title := "How a NAS message is made up, the causes related to the subscription, and how timers get values from other timers, part 1"
  members := [⟨plainComposed.watch⟩, ⟨elementsInOrder.watch⟩, ⟨no5gsmOctets.watch⟩, ⟨noRepeatedIe.watch⟩, ⟨headerTypeWritten.watch⟩, ⟨headerTypeNot.watch⟩, ⟨headerTypeMay.watch⟩, ⟨macIncluded.watch⟩, ⟨plainInside.watch⟩, ⟨protectedNotInside.watch⟩]
  scenario := formats0Scenario
  together := Or.inr (by decide +kernel)

def formats1Scenario : List Event :=
  story 1000 "Formats1r0c0" (know [isUe, headerZero] ++ on readsSecurityHeader [treatsAsPlain] ++ ends)
  ++ story 1100 "Formats1r0n" (know [isNetwork, headerZero] ++ on readsSecurityHeader [treatsAsPlain] ++ ends)
  ++ story 1200 "Formats1r1c0" (know [isUe, typeOneOrTwo] ++ lack [inTypeSixContainer, typeFourOrSix] ++ on readsUnknownIei [takesOneOctet] ++ ends)
  ++ story 1300 "Formats1r1c1" (know [isUe, typeFourOrSix] ++ lack [inTypeSixContainer, typeOneOrTwo] ++ on readsUnknownIei [takesLength] ++ ends)
  ++ story 1400 "Formats1r1c2" (know [isUe] ++ lack [inTypeSixContainer] ++ on readsUnknownIei [goesToNextIe] ++ ends)
  ++ story 1500 "Formats1r1n" (know [isNetwork, typeOneOrTwo] ++ lack [inTypeSixContainer, typeFourOrSix] ++ on readsUnknownIei [takesOneOctet] ++ ends)
  ++ story 1600 "Formats1r2c0" (know [isUe] ++ on ptiNoMoreUsed [releasesPtiAfterwards] ++ ends)
  ++ story 1700 "Formats1r3c0" (know [isUe] ++ on ptiNoMoreUsed [] [releasesPtiAtOnce] ++ ends)
  ++ story 1800 "Formats1r4c0" (know [isNetwork, peiNotAccepted] ++ on refusesBySubscription (causePei.map givesMmCause) ++ ends)
  ++ story 1900 "Formats1r4c1" (know [isNetwork, servicesNotAllowed] ++ on refusesBySubscription (causeServices.map givesMmCause) ++ ends)
  ++ story 2000 "Formats1r4c2" (know [isNetwork, plmnNotAllowedNow] ++ on refusesBySubscription (causePlmn.map givesMmCause) ++ ends)
  ++ story 2100 "Formats1r4c3" (know [isNetwork, taNotAllowedNow] ++ lack [otherTaToFind] ++ on refusesBySubscription (causeTa.map givesMmCause) ++ ends)
  ++ story 2200 "Formats1r4c4" (know [isNetwork, taNotAllowedNow, otherTaToFind] ++ on refusesBySubscription (causeCells.map givesMmCause) ++ ends)
  ++ story 2300 "Formats1r4c5" (know [isNetwork, roamingNotHere] ++ on refusesBySubscription (causeRoaming.map givesMmCause) ++ ends)
  ++ story 2400 "Formats1r4c6" (know [isNetwork, n1NotAllowedNow] ++ on refusesBySubscription (causeN1.map givesMmCause) ++ ends)
  ++ story 2500 "Formats1r4c7" (know [isNetwork, mustGoToEpc] ++ on refusesBySubscription (causeEpc.map givesMmCause) ++ ends)
  ++ story 2600 "Formats1r4c8" (know [isNetwork, iabNotSubscribed] ++ on refusesBySubscription (causeIab.map givesMmCause) ++ ends)
  ++ story 2700 "Formats1r4c9" (know [isNetwork, non3gppNotAllowed] ++ on refusesBySubscription (causeNon3gpp.map givesMmCause) ++ ends)
  ++ story 2800 "Formats1r4c10" (know [isNetwork, snpnWithoutSubscription] ++ lack [snpnPermanentlyRefused] ++ on refusesBySubscription (causeTemporarySnpn.map givesMmCause) ++ ends)
  ++ story 2900 "Formats1r4c11" (know [isNetwork, snpnPermanentlyRefused] ++ on refusesBySubscription (causePermanentSnpn.map givesMmCause) ++ ends)
  ++ story 3000 "Formats1r4c12" (know [isNetwork, notInCag] ++ on refusesBySubscription (causeCag.map givesMmCause) ++ ends)
  ++ story 3100 "Formats1r4c13" (know [isNetwork, wirelineNotAllowed] ++ on refusesBySubscription (causeWireline.map givesMmCause) ++ ends)
  ++ story 3200 "Formats1r4c14" (know [isNetwork, uasNotAllowed] ++ on refusesBySubscription (causeUas.map givesMmCause) ++ ends)
  ++ story 3300 "Formats1r4c15" (know [isNetwork, disasterNotProvided] ++ on refusesBySubscription (causeDisaster.map givesMmCause) ++ ends)
  ++ story 3400 "Formats1r4c16" (know [isNetwork, positioningNotAuthorized] ++ on refusesBySubscription (causePositioning.map givesMmCause) ++ ends)
  ++ story 3500 "Formats1r5c0" (know [isNetwork, disasterNoMore] ++ on refusesBySubscription (causePlmn.map givesMmCause ++ causeRoaming.map givesMmCause) ++ ends)
  ++ story 3600 "Formats1p4x5" (know [isNetwork, plmnNotAllowedNow, disasterNoMore] ++ on refusesBySubscription (causePlmn.map givesMmCause) ++ ends)

def formats1Subject : Subject where
  title := "How a NAS message is made up, the causes related to the subscription, and how timers get values from other timers, part 2"
  members := [⟨zeroIsPlain.watch⟩, ⟨unknownIeJumped.watch⟩, ⟨ptiReleased.watch⟩, ⟨ptiNotAtOnce.watch⟩, ⟨subscriptionCauses.watch⟩, ⟨disasterCauses.watch⟩]
  scenario := formats1Scenario
  together := Or.inr (by decide +kernel)

def formats2Scenario : List Event :=
  story 1000 "Formats2r0c0" (know [isUe, t3346Longer] ++ on setsUeTimer [setsNonDereg4] ++ ends)
  ++ story 1100 "Formats2r0c1" (know [isUe, rqTooLong] ++ on setsUeTimer [takesMaximumRq] ++ ends)
  ++ story 1200 "Formats2r0c2" (know [isUe, nbN1, timerWithNote] ++ on setsUeTimer [computesByNb] ++ ends)
  ++ story 1300 "Formats2r0c3" (know [isUe, backOffInRelease] ++ on setsUeTimer [restartsBackOff] ++ ends)
  ++ story 1400 "Formats2r1c0" (know [isNetwork] ++ lack [ownNetworkValue, servesEmergency, t3346LongerThan3512] ++ on setsNetworkTimer [setsReachable4] ++ ends)
  ++ story 1500 "Formats2r1c1" (know [isNetwork, servesEmergency] ++ on setsNetworkTimer [setsReachableSame] ++ ends)
  ++ story 1600 "Formats2r1c2" (know [isNetwork, t3346LongerThan3512] ++ on setsNetworkTimer [setsReachableSum] ++ ends)
  ++ story 1700 "Formats2r1c3" (know [isNetwork, micoGranted] ++ lack [ownNetworkValue, t3346LongerThan3512] ++ on setsNetworkTimer [setsImplicit4] ++ ends)
  ++ story 1800 "Formats2r1c4" (know [isNetwork] ++ lack [ownNetworkValue, t3346Longer] ++ on setsNetworkTimer [setsNonImplicit4] ++ ends)
  ++ story 1900 "Formats2r1c5" (know [isNetwork, t3346Longer] ++ on setsNetworkTimer [setsNonImplicit8] ++ ends)
  ++ story 2000 "Formats2r1c6" (know [isNetwork] ++ on setsNetworkTimer [setsMonitoringSame] ++ ends)
  ++ story 2100 "Formats2r1c7" (know [isNetwork, gaveT3324] ++ lack [servesEmergency] ++ on setsNetworkTimer [setsActiveSame] ++ ends)
  ++ story 2200 "Formats2r1c8" (know [isNetwork, nbN1, timerWithNote] ++ on setsNetworkTimer [computesByNb] ++ ends)
  ++ story 2300 "Formats2r1c9" (know [isNetwork, nbN1, pagingTimer] ++ on setsNetworkTimer [computesPaging] ++ ends)
  ++ story 2400 "Formats2r1c10" (know [isNetwork, ceBSupported, pagingTimer] ++ on setsNetworkTimer [computesPaging] ++ ends)
  ++ story 2500 "Formats2r2c0" (know [isNetwork, addressLifetimeGiven] ++ on setsSmfTimer [takesLifetime] ++ ends)
  ++ story 2600 "Formats2r2c1" (know [isNetwork, nbN1, timerWithNote] ++ on setsSmfTimer [computesByNb] ++ ends)

def formats2Subject : Subject where
  title := "How a NAS message is made up, the causes related to the subscription, and how timers get values from other timers, part 3"
  members := [⟨ueTimersDerived.watch⟩, ⟨amfTimersDerived.watch⟩, ⟨smfTimersDerived.watch⟩]
  scenario := formats2Scenario
  together := Or.inr (by decide +kernel)

theorem plainComposed_or_elementsInOrder : Apart plainComposed elementsInOrder := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem plainComposed_or_no5gsmOctets : Apart plainComposed no5gsmOctets := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem plainComposed_or_noRepeatedIe : Apart plainComposed noRepeatedIe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem plainComposed_or_headerTypeWritten : Apart plainComposed headerTypeWritten := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem plainComposed_or_headerTypeNot : Apart plainComposed headerTypeNot := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem plainComposed_or_headerTypeMay : Apart plainComposed headerTypeMay := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem plainComposed_or_macIncluded : Apart plainComposed macIncluded := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem plainComposed_or_plainInside : Apart plainComposed plainInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem plainComposed_or_protectedNotInside : Apart plainComposed protectedNotInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem elementsInOrder_or_no5gsmOctets : Apart elementsInOrder no5gsmOctets := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem elementsInOrder_or_noRepeatedIe : Apart elementsInOrder noRepeatedIe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem elementsInOrder_or_headerTypeWritten : Apart elementsInOrder headerTypeWritten := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem elementsInOrder_or_headerTypeNot : Apart elementsInOrder headerTypeNot := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem elementsInOrder_or_headerTypeMay : Apart elementsInOrder headerTypeMay := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem elementsInOrder_or_macIncluded : Apart elementsInOrder macIncluded := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem elementsInOrder_or_plainInside : Apart elementsInOrder plainInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem elementsInOrder_or_protectedNotInside : Apart elementsInOrder protectedNotInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem no5gsmOctets_or_noRepeatedIe : Apart no5gsmOctets noRepeatedIe := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem no5gsmOctets_or_headerTypeWritten : Apart no5gsmOctets headerTypeWritten := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem no5gsmOctets_or_headerTypeNot : Apart no5gsmOctets headerTypeNot := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem no5gsmOctets_or_headerTypeMay : Apart no5gsmOctets headerTypeMay := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem no5gsmOctets_or_macIncluded : Apart no5gsmOctets macIncluded := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem no5gsmOctets_or_plainInside : Apart no5gsmOctets plainInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem no5gsmOctets_or_protectedNotInside : Apart no5gsmOctets protectedNotInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRepeatedIe_or_headerTypeWritten : Apart noRepeatedIe headerTypeWritten := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRepeatedIe_or_headerTypeNot : Apart noRepeatedIe headerTypeNot := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRepeatedIe_or_headerTypeMay : Apart noRepeatedIe headerTypeMay := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRepeatedIe_or_macIncluded : Apart noRepeatedIe macIncluded := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRepeatedIe_or_plainInside : Apart noRepeatedIe plainInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem noRepeatedIe_or_protectedNotInside : Apart noRepeatedIe protectedNotInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem headerTypeWritten_or_headerTypeNot : Apart headerTypeWritten headerTypeNot := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem headerTypeWritten_or_headerTypeMay : Apart headerTypeWritten headerTypeMay := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem headerTypeWritten_or_macIncluded : Apart headerTypeWritten macIncluded := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem headerTypeWritten_or_plainInside : Apart headerTypeWritten plainInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem headerTypeWritten_or_protectedNotInside : Apart headerTypeWritten protectedNotInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem headerTypeNot_or_headerTypeMay : Apart headerTypeNot headerTypeMay := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem headerTypeNot_or_macIncluded : Apart headerTypeNot macIncluded := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem headerTypeNot_or_plainInside : Apart headerTypeNot plainInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem headerTypeNot_or_protectedNotInside : Apart headerTypeNot protectedNotInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem headerTypeMay_or_macIncluded : Apart headerTypeMay macIncluded := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem headerTypeMay_or_plainInside : Apart headerTypeMay plainInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem headerTypeMay_or_protectedNotInside : Apart headerTypeMay protectedNotInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem macIncluded_or_plainInside : Apart macIncluded plainInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem macIncluded_or_protectedNotInside : Apart macIncluded protectedNotInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem plainInside_or_protectedNotInside : Apart plainInside protectedNotInside := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem ptiReleased_or_ptiNotAtOnce : Apart ptiReleased ptiNotAtOnce := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def subscriptionCauses_with_disasterCauses : Agree subscriptionCauses disasterCauses := ⟨{ facts := [(plmnNotAllowedNow, true), (disasterNoMore, true)], deed := givesMmCause "11", done := true }, by decide +kernel⟩

end FiveG.Nas
