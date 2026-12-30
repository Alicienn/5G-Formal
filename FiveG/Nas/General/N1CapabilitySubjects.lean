import FiveG.Nas.General.N1Capability
import FiveG.Nas.Story

/-! The subjects of disabling and re-enabling the N1 mode and satellite NG-RAN capabilities, interworking with ePDG (24.501 4.9, 4.10) -/
namespace FiveG.Nas

def genN1Capability0Scenario : List Event :=
  story 1000 "N1C0r0c0" (know [isUe] ++ on ueResetsN1 [reenablesN1] ++ ends)
  ++ story 1100 "N1C0r0c1" (know [isUe, switchOffOrUsimGone] ++ on ueResetsN1 [reenablesSatellite] ++ ends)
  ++ story 1200 "N1C0r1c0" (know [isUe] ++ lack [idleMode3gpp] ++ on ueDisablesN1Gpp [] [disablesN1Gpp] ++ ends)
  ++ story 1300 "N1C0r2c0" (know [isUe, forPlmnNotRedirect, epcCellFound] ++ on ueDisablesN1Gpp [picksEpcCell] ++ ends)
  ++ story 1400 "N1C0r2c1" (know [isUe, forPlmnNotRedirect] ++ lack [epcCellFound, otherRatFound, nothingElse] ++ on ueDisablesN1Gpp [searchesPlmn] ++ ends)
  ++ story 1500 "N1C0r3c0" (know [isUe, forPlmnNotRedirect] ++ lack [epcCellFound] ++ on ueDisablesN1Gpp [picksOtherRat] ++ ends)
  ++ story 1600 "N1C0r3c1" (know [isUe, forPlmnNotRedirect, notByDeregistration] ++ lack [epcCellFound, otherRatFound] ++ on ueDisablesN1Gpp [reenablesForSelection] ++ ends)
  ++ story 1700 "N1C0r3c2" (know [isUe, forPlmnNotRedirect, withoutRplmn] ++ on ueDisablesN1Gpp [selectsOtherRatOfPlmn] ++ ends)
  ++ story 1800 "N1C0r3c3" (know [isUe, forPlmnNotRedirect, nothingElse] ++ lack [byImsVoice] ++ on ueDisablesN1Gpp [reenablesAndCamps] ++ ends)
  ++ story 1900 "N1C0r3c4" (know [isUe, forSnpn, notByDeregistration] ++ on ueDisablesN1Gpp [reenablesForSelection] ++ ends)
  ++ story 2000 "N1C0r3c5" (know [isUe, forSnpn] ++ lack [otherSnpnFree] ++ on ueDisablesN1Gpp [reenablesAndCamps] ++ ends)
  ++ story 2100 "N1C0r4c0" (know [isUe, forPlmnNotRedirect, nothingElse, byImsVoice, euTraDisabled] ++ on ueDisablesN1Gpp [reenablesBoth] ++ ends)
  ++ story 2200 "N1C0r4c1" (know [isUe, forPlmnNotRedirect, nothingElse, byImsVoice] ++ lack [supportsS1] ++ on ueDisablesN1Gpp [reenablesN1Stays] ++ ends)
  ++ story 2300 "N1C0r5c0" (know [isUe, forPlmnNotRedirect, nothingElse] ++ on ueDisablesN1Gpp [scansPeriodically] ++ ends)
  ++ story 2400 "N1C0r6c0" (know [isUe, forSnpn, otherSnpnFree] ++ on ueDisablesN1Gpp [searchesSnpn] ++ ends)
  ++ story 2500 "N1C0r7c0" (know [isUe, forRedirect31] ++ lack [epcCellUsable, noEpcCellAround] ++ on ueDisablesN1Gpp [searchesEpcCell] ++ ends)
  ++ story 2600 "N1C0r7c1" (know [isUe, forRedirect31, epcCellUsable] ++ on ueDisablesN1Gpp [selectsEpcCore] ++ ends)

def genN1Capability0Subject : Subject where
  title := "Disabling and re-enabling the N1 mode and satellite NG-RAN capabilities, interworking with ePDG, part 1"
  members := [⟨reenablesOnReset.watch⟩, ⟨disablesOnlyInIdle.watch⟩, ⟨afterDisablingForPlmn.watch⟩, ⟨mayAfterDisablingForPlmn.watch⟩, ⟨lastResortForVoice.watch⟩, ⟨mayScanAfterReenabling.watch⟩, ⟨afterDisablingForSnpn.watch⟩, ⟨afterRedirect.watch⟩]
  scenario := genN1Capability0Scenario
  together := Or.inr (by decide +kernel)

def genN1Capability1Scenario : List Event :=
  story 1000 "N1C1r0c0" (know [isUe, forRedirect31, noEpcCellAround] ++ on ueDisablesN1Gpp [campsLimitedWithTimer] ++ ends)
  ++ story 1100 "N1C1r1c0" (know [isUe, toSelectOtherRat, connectedAtDisabling, persistentSession] ++ on ueDisablesN1Gpp [waitsPersistentRelease] ++ ends)
  ++ story 1200 "N1C1r1c1" (know [isUe, toSelectOtherRat, connectedAtDisabling] ++ lack [persistentSession] ++ on ueDisablesN1Gpp [releasesNasLocally] ++ ends)
  ++ story 1300 "N1C1r2c0" (know [isUe, toSelectOtherRat] ++ on ueDisablesN1Gpp [] [deregistersBeforeRat] ++ ends)
  ++ story 1400 "N1C1r3c0" (know [isUe] ++ on ueDisablesN1Gpp [memorizesN1Network] ++ ends)
  ++ story 1500 "N1C1r4c0" (know [isUe] ++ on ueDisablesN1Gpp [startsN1Timer] ++ ends)
  ++ story 1600 "N1C1r5c0" (know [isUe] ++ on ueStaysInEpc [disablesN1Gpp] ++ ends)
  ++ story 1700 "N1C1r6c0" (know [isUe] ++ lack [byDeregistration, alreadyReenabled, byCase57] ++ on ueSelectsNetworkN1 [reenablesN1] ++ ends)
  ++ story 1800 "N1C1r7c0" (know [isUe, n1OffForVoice] ++ on ueGoesDataCentric [reenablesN1] ++ ends)
  ++ story 1900 "N1C1r7c1" (know [isUe, non3gppOffForVoice] ++ on ueGoesDataCentric [reenablesN1Non3gpp] ++ ends)
  ++ story 2000 "N1C1r7c2" (know [isUe, satelliteOffForVoice] ++ on ueGoesDataCentric [reenablesSatellite] ++ ends)

def genN1Capability1Subject : Subject where
  title := "Disabling and re-enabling the N1 mode and satellite NG-RAN capabilities, interworking with ePDG, part 2"
  members := [⟨mayStayAfterRedirect.watch⟩, ⟨leavesConnectedFirst.watch⟩, ⟨noDeregistrationOnDisabling.watch⟩, ⟨memorizesDisabledNetwork.watch⟩, ⟨mayTimeN1.watch⟩, ⟨staysInEpc.watch⟩, ⟨reenablesAtSelection.watch⟩, ⟨reenablesWhenDataCentric.watch⟩]
  scenario := genN1Capability1Scenario
  together := Or.inr (by decide +kernel)

def genN1Capability2Scenario : List Event :=
  story 1000 "N1C2r0c0" (know [isUe] ++ on ueUpperAsksDisable [disablesN1Gpp] ++ ends)
  ++ story 1100 "N1C2r1c0" (know [isUe] ++ on ueWantsBackIn5gs [enablesN1Gpp] ++ ends)
  ++ story 1200 "N1C2r2c0" (know [isUe, iuOrGbIdle] ++ on ueN1TimerExpires [enablesN1Gpp] ++ ends)
  ++ story 1300 "N1C2r2c1" (know [isUe, s1Idle] ++ on ueN1TimerExpires [enablesN1Gpp] ++ ends)
  ++ story 1400 "N1C2r2c2" (know [isUe, rrOrS1Connected] ++ on ueN1TimerExpires [delaysEnablingN1] ++ ends)
  ++ story 1500 "N1C2r3c0" (know [isUe, iuPsNoRr] ++ on ueN1TimerExpires [abortsPsBeforeEnabling] ++ ends)
  ++ story 1600 "N1C2r4c0" (know [isUe] ++ on ueEnablesN1 [forgetsN1Network] ++ ends)
  ++ story 1700 "N1C2r5c0" (know [isUe] ++ on ueSliceBackAfterN1Off [reenablesForSlice] ++ ends)
  ++ story 1800 "N1C2r6c0" (know [isUe, tnsuRuns] ++ on ueReenablesForSlice [stopsTnsu] ++ ends)
  ++ story 1900 "N1C2r6c1" (know [isUe] ++ on ueReenablesForSlice [forgetsNoSliceNetwork] ++ ends)
  ++ story 2000 "N1C2r7c0" (know [isUe] ++ on ueHasNoSlice [disablesN1ForSlices] ++ ends)
  ++ story 2100 "N1C2r7c1" (know [isUe] ++ on ueHasNoSlice [disablesN1Non3gppForSlices] ++ ends)

def genN1Capability2Subject : Subject where
  title := "Disabling and re-enabling the N1 mode and satellite NG-RAN capabilities, interworking with ePDG, part 3"
  members := [⟨disablesOnUpperRequest.watch⟩, ⟨enablesToReregister.watch⟩, ⟨onN1TimerExpiry.watch⟩, ⟨mayAbortPsOnExpiry.watch⟩, ⟨forgetsOnEnabling.watch⟩, ⟨mayReenableForSlice.watch⟩, ⟨cleansAfterSliceReenable.watch⟩, ⟨mayDisableForSlices.watch⟩]
  scenario := genN1Capability2Scenario
  together := Or.inr (by decide +kernel)

def genN1Capability3Scenario : List Event :=
  story 1000 "N1C3r0c0" (know [isUe] ++ on ueDisabledForSlices [memorizesNoSliceNetwork] ++ ends)
  ++ story 1100 "N1C3r1c0" (know [isUe] ++ on ueDisabledForSlices [startsTnsu] ++ ends)
  ++ story 1200 "N1C3r2c0" (know [isUe] ++ on ueNoSliceMemoryEnds [forgetsNoSliceNetwork] ++ ends)
  ++ story 1300 "N1C3r3c0" (know [isUe, n1OffForSlices] ++ on ueGetsEpsSliceBearer [enablesN1ForPlmnId] ++ ends)
  ++ story 1400 "N1C3r4c0" (know [isUe, n1OffForSlices, tnsuRuns] ++ on ueGetsEpsSliceBearer [stopsTnsu] ++ ends)
  ++ story 1500 "N1C3r5c0" (know [isUe] ++ on ueEmergencyWhereN1Off [enablesN1ForEmergency] ++ ends)
  ++ story 1600 "N1C3r6c0" (know [isUe] ++ lack [disabledBy27] ++ on ueLocalizedSnpnValid [reenablesForLocalized] ++ ends)
  ++ story 1700 "N1C3r7c0" (know [isUe, non3gppN1Off] ++ on ueNon3gppN1 [] [nasOverNon3gppN1] ++ ends)
  ++ story 1800 "N1C3r7c1" (know [isUe, staysNon3gppEpc] ++ on ueNon3gppN1 [] [movesPdnToN3gpp5gc] ++ ends)

def genN1Capability3Subject : Subject where
  title := "Disabling and re-enabling the N1 mode and satellite NG-RAN capabilities, interworking with ePDG, part 4"
  members := [⟨memorizesNoSlice.watch⟩, ⟨mayStartTnsu.watch⟩, ⟨forgetsNoSliceMemory.watch⟩, ⟨mayEnableOnEpsSlice.watch⟩, ⟨stopsTnsuOnEpsSlice.watch⟩, ⟨mayEnableForEmergency.watch⟩, ⟨mayReenableLocalized.watch⟩, ⟨quietWhenNon3gppOff.watch⟩]
  scenario := genN1Capability3Scenario
  together := Or.inr (by decide +kernel)

def genN1Capability4Scenario : List Event :=
  story 1000 "N1C4r0c0" (know [isUe] ++ on ueNewNon3gppNetwork [reenablesN1Non3gpp] ++ ends)
  ++ story 1100 "N1C4r1c0" (know [isUe] ++ on ueDisablesNon3gpp [startsNon3gppTimer] ++ ends)
  ++ story 1200 "N1C4r2c0" (know [isUe] ++ on ueNon3gppTimerExpires [reenablesN1Non3gpp] ++ ends)
  ++ story 1300 "N1C4r3c0" (know [isUe] ++ on ueDisablesSatellite [memorizesSatellitePlmn] ++ ends)
  ++ story 1400 "N1C4r4c0" (know [isUe] ++ lack [idleMode3gpp] ++ on ueDisablesSatellite [] [disablesSatellite] ++ ends)
  ++ story 1500 "N1C4r5c0" (know [isUe] ++ on ueDisablesSatellite [disablesNtn] ++ ends)
  ++ story 1600 "N1C4r5c1" (know [isUe] ++ on ueDisablesSatellite [startsSatelliteTimer] ++ ends)
  ++ story 1700 "N1C4r6c0" (know [isUe, idleAtExpiry] ++ on ueSatelliteTimerExpires [enablesSatellite] ++ ends)
  ++ story 1800 "N1C4r6c1" (know [isUe] ++ lack [idleAtExpiry] ++ on ueSatelliteTimerExpires [delaysSatellite] ++ ends)
  ++ story 1900 "N1C4r7c0" (know [isUe] ++ on ueEnablesSatellite [forgetsSatellitePlmn] ++ ends)

def genN1Capability4Subject : Subject where
  title := "Disabling and re-enabling the N1 mode and satellite NG-RAN capabilities, interworking with ePDG, part 5"
  members := [⟨reenablesNon3gppOnNewNetwork.watch⟩, ⟨mayTimeNon3gpp.watch⟩, ⟨onNon3gppTimerExpiry.watch⟩, ⟨disablesSatelliteProperly.watch⟩, ⟨satelliteOnlyInIdle.watch⟩, ⟨mayWithSatellite.watch⟩, ⟨onSatelliteTimerExpiry.watch⟩, ⟨forgetsSatellitePlmnOnEnable.watch⟩]
  scenario := genN1Capability4Scenario
  together := Or.inr (by decide +kernel)

def genN1Capability5Scenario : List Event :=
  story 1000 "N1C5r0c0" (know [isUe] ++ on ueToEpdg [followsSingleOrDual] ++ ends)
  ++ story 1100 "N1C5r1c0" (know [isUe, ethOrUnstructured] ++ on ueToEpdg [] [movesToEpdg] ++ ends)
  ++ story 1200 "N1C5r1c1" (know [isUe, ssc2or3] ++ on ueToEpdg [] [movesToEpdg] ++ ends)

def genN1Capability5Subject : Subject where
  title := "Disabling and re-enabling the N1 mode and satellite NG-RAN capabilities, interworking with ePDG, part 6"
  members := [⟨epdgInterworking.watch⟩, ⟨noTransferToEpdg.watch⟩]
  scenario := genN1Capability5Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
