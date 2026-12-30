import FiveG.Nas.Session.Ladn
import FiveG.Nas.Story

/-! The subjects of local area data networks: where the LADN information holds, what the UE may do inside and outside the LADN service area, and what the AMF and the SMF do (24.501 6.2.6). -/
namespace FiveG.Nas

def smLadn1aScenario : List Event :=
  story 1000 "L0ar0x0" (know [isUe, hasLadnArea, taiInLadnArea, taiOfRegistered] ++ on locatesForLadn [considersInsideLadn] ++ ends)
  ++   story 1100 "L0ar0x1" (know [isUe, hasLadnArea, taiInLadnArea, taiOfEquivalent] ++ lack [snpnMode] ++ on locatesForLadn [considersInsideLadn] ++ ends)
  ++   story 2000 "L0ar1x0" (know [isUe] ++ lack [hasLadnArea] ++ on locatesForLadn [] [considersInsideLadn] ++ ends)
  ++   story 2100 "L0ar1x1" (know [isUe, hasLadnArea] ++ lack [taiInLadnArea] ++ on locatesForLadn [] [considersInsideLadn] ++ ends)
  ++   story 2200 "L0ar1x2" (know [isUe, hasLadnArea, taiInLadnArea, snpnMode] ++ lack [taiOfRegistered] ++ on locatesForLadn [] [considersInsideLadn] ++ ends)
  ++   story 2300 "L0ar1x3" (know [isUe, hasLadnArea, taiInLadnArea] ++ lack [taiOfRegistered, taiOfEquivalent] ++ on locatesForLadn [] [considersInsideLadn] ++ ends)
  ++   story 3000 "L0ar2x0" (know [isUe, inEquivalentPlmn] ++ on locatesForLadn [treatsAsLadnDnn] ++ ends)
  ++   story 4000 "L0ar3x0" (know [isNetwork] ++ on givesLadnWithEquivalents [taisInRegistrationArea] ++ ends)
  ++   story 5000 "L0ar4x0" (know [isUe, insideLadn, inSubstate registeredNormal] ++ lack [outsideLadn] ++ on startsForLadn [initiates establishmentProc, initiates ueModificationProc, initiates serviceProcedure, initiates ciotTransportProc] ++ ends)
  ++   story 5100 "L0ar4x1" (know [isUe, insideLadn, inSubstate registeredNormal, extendedLadnKnown] ++ lack [outsideLadn] ++ on startsForLadn [establishmentWithLadnSlice] ++ ends)
  ++   story 6000 "L0ar5x0" (know [isUe, outsideLadn] ++ on startsForLadn [initiates ueReleaseProc] ++ ends)
  ++   story 6100 "L0ar5x1" (know [isUe, outsideLadn, dataOffChange] ++ on startsForLadn [initiates ueModificationProc] ++ ends)
  ++   story 7000 "L0ar6x0" (know [isUe, outsideLadn] ++ on startsForLadn [] [initiates establishmentProc, establishmentWithLadnSlice, initiates serviceProcedure, initiates ciotTransportProc] ++ ends)
  ++   story 7100 "L0ar6x1" (know [isUe, outsideLadn] ++ lack [dataOffChange] ++ on startsForLadn [] [initiates ueModificationProc] ++ ends)
  ++   story 8000 "L0ar7x0" (know [isNetwork, dnnInLadn, outsideLadnOfInfo] ++ on determinesLadnPresence [findsOutOfLadn] ++ ends)
  ++   story 8100 "L0ar7x1" (know [isNetwork, dnnSliceInExtended, outsideLadnOfExtended] ++ on determinesLadnPresence [findsOutOfLadn] ++ ends)
  ++   story 8200 "L0ar7x2" (know [isNetwork, dnnInExtended, noSliceForLadn] ++ on determinesLadnPresence [findsOutOfLadn] ++ ends)
  ++   story 8300 "L0ar7x3" (know [isNetwork, dnnInExtended, sliceNotOfLadn] ++ on determinesLadnPresence [findsOutOfLadn] ++ ends)
  ++   story 9000 "L0ar8x0" (know [isNetwork, ueSupportsLadnPerSlice, sessionOutsideExtended, outsideLadnOfExtended] ++ on determinesLadnPresence [asksSmfToRelease] ++ ends)
  ++   story 10000 "L0ar9x0" (know [isNetwork, ueSupportsLadnPerSlice, ladnSession] ++ on ladnAreaRemoved [asksSmfToRelease] ++ ends)

def smLadn1aSubject : Subject where
  title := "5GSM: LADN, part 1"
  members := [⟨ladnHoldsInItsArea.watch⟩, ⟨ladnHoldsNowhereElse.watch⟩, ⟨ladnDnnInEquivalentPlmns.watch⟩, ⟨equivalentTaisInRegistrationArea.watch⟩, ⟨mayUseLadnInside.watch⟩, ⟨mayReleaseOutside.watch⟩, ⟨nothingElseOutside.watch⟩, ⟨findsUeOutOfLadn.watch⟩, ⟨asksReleaseOutsideExtended.watch⟩, ⟨asksReleaseOfRemovedArea.watch⟩]
  scenario := smLadn1aScenario
  together := Or.inr (by decide +kernel)

def smLadn1bScenario : List Event :=
  story 1000 "L0br0x0" (know [isNetwork] ++ on ueLeftLadn [appliesLadnPolicy] ++ ends)
  ++   story 2000 "L0br1x0" (know [isNetwork, knownOutOfLadn] ++ on hasDlCiot [] [sendsCiotToUe] ++ ends)
  ++   story 3000 "L0br2x0" (know [isNetwork, withinPeriod, userPlaneKept, dlDataPending] ++ on ueBackInLadn [reestablishesForLadn] ++ ends)
  ++   story 3100 "L0br2x1" (know [isNetwork, withinPeriod, userPlaneKept, dlCiotPending] ++ on ueBackInLadn [sendsCiotToUe] ++ ends)
  ++   story 4000 "L0br3x0" (know [isNetwork, userPlaneKept] ++ on ladnPeriodOver [initiates nwReleaseProc] ++ ends)
  ++   story 5000 "L0br4x0" (know [isUe] ++ on movesToDeregistered [deletes ladnInformation, deletes extendedLadn] ++ ends)
  ++   story 6000 "L0br5x0" (know [isUe, (sessionOn .gpp).of (session 5), emmIdle, (ladnSession).of (session 5)] ++ on changesToS1 [] [(transfersToEps).of (session 5)] ++ ends)

def smLadn1bSubject : Subject where
  title := "5GSM: LADN, part 2"
  members := [⟨ladnPolicyWhenOut.watch⟩, ⟨noCiotToUeOutOfLadn.watch⟩, ⟨resumesWhenBack.watch⟩, ⟨mayReleaseAfterPeriod.watch⟩, ⟨deletesLadnWhenDeregistered.watch⟩, ⟨noLadnSessionToEpsInIdle.watch⟩]
  scenario := smLadn1bScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
