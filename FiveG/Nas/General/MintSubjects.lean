import FiveG.Nas.General.Mint
import FiveG.Nas.Story

/-! The subjects of mUSIM, PIN, MBSR, MWAB, indirect network sharing and non-3GPP device identifiers (24.501 4.25 to 4.30) -/
namespace FiveG.Nas

def genMint0Scenario : List Event :=
  story 1000 "Min0r0c0" (know [isUe] ++ on ueMusimRegisters [indicatesMusim] ++ ends)
  ++ story 1100 "Min0r0c1" (know [isUe, supportsReleaseOrReject, supportsPagingRestriction] ++ on ueMusimRegisters [indicatesPagingRestriction] ++ ends)
  ++ story 1200 "Min0r1c0" (know [isUe, nbOrCeB] ++ on ueMusimRegisters [] [indicatesVoicePagingIndication] ++ ends)
  ++ story 1300 "Min0r1c1" (know [isUe] ++ on ueMusimRegisters [] [indicatesCollisionControl] ++ ends)
  ++ story 1400 "Min0r2c0" (know [isNetwork] ++ lack [registeringEmergency] ++ on nwMusimAccepts [indicatesAcceptedMusim] ++ ends)
  ++ story 1500 "Min0r3c0" (know [isNetwork] ++ lack [acceptsReleaseOrReject] ++ on nwMusimAccepts [] [indicatesPagingRestriction] ++ ends)
  ++ story 1600 "Min0r3c1" (know [isNetwork, registeringEmergency] ++ on nwMusimAccepts [] [indicatesAnyMusim] ++ ends)
  ++ story 1700 "Min0r3c2" (know [isNetwork, registeringEmergency] ++ on nwMusimAccepts [] [indicatesAcceptedMusim] ++ ends)
  ++ story 1800 "Min0r4c0" (know [isUe] ++ on emergencyResultGoes [dropsMusimSupport] ++ ends)
  ++ story 1900 "Min0r5c0" (know [isUe] ++ on ueLeavesMusim [registersWithoutMusim] ++ ends)
  ++ story 2000 "Min0r6c0" (know [isUe, pinNeedsDifferentiation] ++ lack [pinHasSession] ++ on pegcSetsUpPin [pinSessionPerPin] ++ ends)
  ++ story 2100 "Min0r7c0" (know [isUe, pinHasSession] ++ on pegcSetsUpPin [] [pinSecondSession] ++ ends)
  ++ story 2200 "Min0r7c1" (know [isUe] ++ on pegcSetsUpPin [] [pinRedundant] ++ ends)

def genMint0Subject : Subject where
  title := "MUSIM, PIN, MBSR, MWAB, indirect network sharing and non-3GPP device identifiers, part 1"
  members := [⟨musimIndicates.watch⟩, ⟨musimDoesNotIndicate.watch⟩, ⟨nwIndicatesMusim.watch⟩, ⟨nwMusimLimits.watch⟩, ⟨emergencyResultDropsMusim.watch⟩, ⟨leavesMusimFeatures.watch⟩, ⟨pinSessions.watch⟩, ⟨pinLimits.watch⟩]
  scenario := genMint0Scenario
  together := Or.inr (by decide +kernel)

def genMint1Scenario : List Event :=
  story 1000 "Min1r0c0" (know [isUe] ++ lack [pinNeedsDifferentiation] ++ on pegcSetsUpPin [pinSharedSession] ++ ends)
  ++ story 1100 "Min1r1c0" (know [isUe] ++ on pegcGivesDelay [givesDelayBudget] ++ ends)
  ++ story 1200 "Min1r2c0" (know [isNetwork] ++ on amfSeesMbsrRequest [authorizesMbsrBySubscription] ++ ends)
  ++ story 1300 "Min1r3c0" (know [isNetwork] ++ on amfSeesMbsrRequest [tellsMbsrAllowed] ++ ends)
  ++ story 1400 "Min1r4c0" (know [isUe] ++ on mwabUeSetsUp [mwabByUrsp] ++ ends)
  ++ story 1500 "Min1r5c0" (know [isNetwork, selectedIsHome, requestedParticipating] ++ on amfShareSlices [mapsToHosting] ++ ends)
  ++ story 1600 "Min1r5c1" (know [isNetwork, selectedOtherCodeEhplmn, forInternalUse, requestedParticipating] ++ on amfShareSlices [mappedFromEhplmn] ++ ends)
  ++ story 1700 "Min1r5c2" (know [isNetwork, selectedOtherCodeEhplmn, toSendToUe] ++ on amfShareSlices [sendsParticipatingOnly] ++ ends)
  ++ story 1800 "Min1r6c0" (know [isNetwork, selectedOtherCodeEhplmn] ++ on smfShareSlices [smfParticipatingOnly] ++ ends)
  ++ story 1900 "Min1r7c0" (know [isUe] ++ lack [deviceIdBound] ++ on ueBindsDevice [bindsDeviceId] ++ ends)

def genMint1Subject : Subject where
  title := "MUSIM, PIN, MBSR, MWAB, indirect network sharing and non-3GPP device identifiers, part 2"
  members := [⟨mayPinShare.watch⟩, ⟨mayGivePegcDelayBudget.watch⟩, ⟨authorizesMbsr.watch⟩, ⟨mayTellMbsr.watch⟩, ⟨mwabSessions.watch⟩, ⟨hostingMapsSlices.watch⟩, ⟨hostingSmfSlice.watch⟩, ⟨bindsDeviceIdentifier.watch⟩]
  scenario := genMint1Scenario
  together := Or.inr (by decide +kernel)

def genMint2Scenario : List Event :=
  story 1000 "Min2r0c0" (know [isUe, deviceIdBound] ++ on ueBindsDevice [] [bindsTwice] ++ ends)
  ++ story 1100 "Min2r1c0" (know [isUe, sessionEthernet] ++ on ueAsksDeviceQos [givesEthernetInfo] ++ ends)
  ++ story 1200 "Min2r1c1" (know [isUe, sessionIpv4] ++ on ueAsksDeviceQos [givesIpv4Info] ++ ends)
  ++ story 1300 "Min2r1c2" (know [isUe, sessionIpv6] ++ on ueAsksDeviceQos [givesIpv6Info] ++ ends)
  ++ story 1400 "Min2r1c3" (know [isUe, sessionIpv4v6] ++ on ueAsksDeviceQos [givesIpInfo] ++ ends)
  ++ story 1500 "Min2r2c0" (know [isUe] ++ on ueSuspendsDeviceQos [suspendsByModification] ++ ends)

def genMint2Subject : Subject where
  title := "MUSIM, PIN, MBSR, MWAB, indirect network sharing and non-3GPP device identifiers, part 3"
  members := [⟨oneDevicePerIdentifier.watch⟩, ⟨deviceQosByType.watch⟩, ⟨maySuspendDeviceQos.watch⟩]
  scenario := genMint2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
