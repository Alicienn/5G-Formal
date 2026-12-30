import FiveG.Nas.Mobility.Congestion
import FiveG.Nas.Story

/-! The subjects of nAS level mobility management congestion control, DNN and S-NSSAI based congestion control (24.501 5.3.9, 5.3.10, 5.3.11). -/
namespace FiveG.Nas

def mmCongestion0Scenario : List Event :=
  story 1000 "C0r0c0n" (know [isNetwork, mmCongested] ++ lack [congestionExempt] ++ on getsMmRequest [rejectsRequest] ++ ends)
  ++ story 1100 "C0r1c0n" (know [isNetwork, mmCongested, congestionExempt] ++ on getsMmRequest [] [rejectsRequest] ++ ends)
  ++ story 1200 "C0r2c0n" (know [isNetwork] ++ on rejectsForCongestion [desynchronisesT3346] ++ ends)
  ++ story 1300 "C0r3c0n" (know [isNetwork, localizedSnpnAccess] ++ on rejectsForCongestion [putsOtherCause] ++ ends)
  ++ story 1400 "C0r4c0u" (know [isUe] ++ on getsT3346 [startsT3346Given] ++ ends)
  ++ story 1500 "C0r4c1u" (know [isUe, samePlmnOnBoth] ++ on getsT3346 [startsT3346Given, t3346OnBoth] ++ ends)
  ++ story 1600 "C0r5c0u" (know [isUe, runs t3346, samePlmnOnBoth] ++ lack [musimDeclines] ++ on pagedOrNotified [stopsT3346Both, answersPagingOrNotification] ++ ends)
  ++ story 1700 "C0r6c0u" (know [isUe, runs t3346, staysOnSameUsim] ++ on entersDeregisteredState [] [stops t3346] ++ ends)
  ++ story 1800 "C0r7c0u" (know [isUe, remainingLonger, elapsedKnown] ++ on switchedOnAgain [restartsT3346Rest] ++ ends)
  ++ story 1900 "C0r7c1u" (know [isUe] ++ lack [elapsedKnown] ++ on switchedOnAgain [restartsT3346Left] ++ ends)

def mmCongestion0Subject : Subject where
  title := "5GMM: congestion control, part 1"
  members := [⟨mayRejectInCongestion.watch⟩, ⟨shouldSpareRequests.watch⟩, ⟨shouldDesynchroniseT3346.watch⟩, ⟨mayGiveOtherCauseInLocalizedSnpn.watch⟩, ⟨startsT3346FromReject.watch⟩, ⟨pagingStopsT3346.watch⟩, ⟨t3346KeptWhenDeregistered.watch⟩, ⟨t3346AfterSwitchOn.watch⟩]
  scenario := mmCongestion0Scenario
  together := Or.inr (by decide +kernel)

def mmCongestion1Scenario : List Event :=
  story 1000 "C1r0c0u" (know [isUe, runs t3346] ++ on startsProcedureInNewNetwork [stops t3346] ++ ends)
  ++ story 1100 "C1r1c0u" (know [isUe, runs t3346, updated5u1] ++ on registrationAreaChanged [setsNotUpdated, enters attemptingUpdate] ++ ends)
  ++ story 1200 "C1r2c0u" (know [isUe, t3346RunningOrOff, highPriority] ++ on needsMmProcedure [mayStartMmProcedure] ++ ends)
  ++ story 1300 "C1r2c1u" (know [isUe, t3346RunningOrOff, forEmergencyOrFallback] ++ on needsMmProcedure [mayStartMmProcedure] ++ ends)
  ++ story 1400 "C1r2c2u" (know [isUe, t3346RunningOrOff, reportsUnavailabilityDc] ++ on needsMmProcedure [mayStartMmProcedure] ++ ends)
  ++ story 1500 "C1r3c0n" (know [isNetwork, dnnCriteria] ++ on meetsCongestion [startsDnnCongestion] ++ ends)
  ++ story 1600 "C1r4c0n" (know [isNetwork, sliceCriteria] ++ on meetsCongestion [startsSliceCongestion] ++ ends)
  ++ story 1700 "C1r4c1n" (know [isNetwork, outsideNsAosRequest] ++ on meetsCongestion [startsSliceCongestion] ++ ends)
  ++ story 1800 "C1r5c0n" (know [isNetwork, noDnnGiven] ++ lack [emergencyRequest] ++ on checksCongestion [usesSelectedDnn] ++ ends)
  ++ story 1900 "C1r5c1n" (know [isNetwork, noSliceGiven] ++ lack [emergencyRequest] ++ on checksCongestion [usesSelectedSlice] ++ ends)
  ++ story 2000 "C1r6c0n" (know [isNetwork] ++ on dnnCongestionActive [dnnControlAs545] ++ ends)
  ++ story 2100 "C1r7c0u" (know [isUe] ++ on dnnCongestionActive [controlAs627] ++ ends)

def mmCongestion1Subject : Subject where
  title := "5GMM: congestion control, part 2"
  members := [⟨t3346StopsInNewNetwork.watch⟩, ⟨t3346AreaChange.watch⟩, ⟨mayStartDespiteT3346.watch⟩, ⟨amfMayStartDnnCongestion.watch⟩, ⟨amfMayStartSliceCongestion.watch⟩, ⟨amfUsesSelectedDnn.watch⟩, ⟨amfDnnCongestionAs545.watch⟩, ⟨ueDnnCongestionAs627.watch⟩]
  scenario := mmCongestion1Scenario
  together := Or.inr (by decide +kernel)

def mmCongestion2Scenario : List Event :=
  story 1000 "C2r0c0n" (know [isNetwork] ++ on sliceCongestionActive [sliceControlAs545] ++ ends)
  ++ story 1100 "C2r1c0u" (know [isUe] ++ on sliceCongestionActive [controlAs628] ++ ends)

def mmCongestion2Subject : Subject where
  title := "5GMM: congestion control, part 3"
  members := [⟨amfSliceCongestionAs545.watch⟩, ⟨ueSliceCongestionAs628.watch⟩]
  scenario := mmCongestion2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
