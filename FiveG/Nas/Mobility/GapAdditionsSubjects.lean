import FiveG.Nas.Mobility.GapAdditions
import FiveG.Nas.Story

/-! The subjects of: more on service gap control, unavailability and LP-WUSPS (24.501 5.3.17, 5.3.26, 5.3.27.3) -/
namespace FiveG.Nas

def mobilityGapAdditions0Scenario : List Event :=
  story 1000 "mobilityGapAdditions0r0c0" (know [isNetwork] ++ on updatesSgc [newT3447Value, stopsT3447OfUe] ++ ends)
  ++ story 1100 "mobilityGapAdditions0r0c1" (know [isNetwork] ++ on updatesSgc [newT3447Value, stopsT3447OfUe] ++ ends)
  ++ story 1200 "mobilityGapAdditions0r1c0" (know [isUe, openedForPaging] ++ on connectionGone [] [startsGapTimer] ++ ends)
  ++ story 1300 "mobilityGapAdditions0r1c1" (know [isUe, openedForInitialNoFollowOn] ++ on connectionGone [] [startsGapTimer] ++ ends)
  ++ story 1400 "mobilityGapAdditions0r1c2" (know [isUe, openedForUpdateNoFollowOn] ++ on connectionGone [] [startsGapTimer] ++ ends)
  ++ story 1500 "mobilityGapAdditions0r1c3" (know [isUe, openedForEmergency] ++ on connectionGone [] [startsGapTimer] ++ ends)
  ++ story 1600 "mobilityGapAdditions0r1c4" (know [isUe, openedForExceptionData] ++ on connectionGone [] [startsGapTimer] ++ ends)
  ++ story 1700 "mobilityGapAdditions0r2c0" (know [isNetwork, openedForPaging] ++ on connectionGone [] [startsGapTimer] ++ ends)
  ++ story 1800 "mobilityGapAdditions0r2c1" (know [isNetwork, openedForInitialNoFollowOn] ++ on connectionGone [] [startsGapTimer] ++ ends)
  ++ story 1900 "mobilityGapAdditions0r2c2" (know [isNetwork, openedForUpdateNoFollowOn] ++ on connectionGone [] [startsGapTimer] ++ ends)
  ++ story 2000 "mobilityGapAdditions0r2c3" (know [isNetwork, openedForEmergency] ++ on connectionGone [] [startsGapTimer] ++ ends)
  ++ story 2100 "mobilityGapAdditions0r2c4" (know [isNetwork, openedForExceptionData] ++ on connectionGone [] [startsGapTimer] ++ ends)
  ++ story 2200 "mobilityGapAdditions0r3c0" (know [isNetwork] ++ on unavailabilityGivenInRegistration [weighsPeriod, fitsTimersToPeriod] ++ ends)

def mobilityGapAdditions0Subject : Subject where
  title := "More on service gap control, unavailability and LP-WUSPS (24.501 5.3.17, 5.3.26, 5.3.27.3), part 1"
  members := [⟨mayUpdateT3447.watch⟩, ⟨ueSparesT3447.watch⟩, ⟨networkSparesT3447.watch⟩, ⟨mayFitToUnavailability.watch⟩]
  scenario := mobilityGapAdditions0Scenario
  together := Or.inr (by decide +kernel)

def mobilityGapAdditions1Scenario : List Event :=
  story 1000 "mobilityGapAdditions1r0c0" (know [isUe, saysLpWuspsSupported] ++ on lpWuspsRequest [putsPagingProbability] ++ ends)

def mobilityGapAdditions1Subject : Subject where
  title := "More on service gap control, unavailability and LP-WUSPS (24.501 5.3.17, 5.3.26, 5.3.27.3), part 2"
  members := [⟨mayGivePagingProbability.watch⟩]
  scenario := mobilityGapAdditions1Scenario
  together := Or.inr (by decide +kernel)

def mobilityGapAdditions9Scenario : List Event :=
  story 1000 "mobilityGapAdditions9r0c0" (know [isUe, t3540Case "b", commandWithoutAck] ++ on getsCommonMessage [] [stops t3540] ++ ends)
  ++ story 1100 "mobilityGapAdditions9r0c1" (know [isUe, t3540Case "b", commonIsStatus] ++ on getsCommonMessage [] [stops t3540] ++ ends)
  ++ story 1200 "mobilityGapAdditions9r0c2" (know [isUe, t3540Case "f", commandWithoutAck] ++ on getsCommonMessage [] [stops t3540] ++ ends)
  ++ story 1300 "mobilityGapAdditions9r0c3" (know [isUe, t3540Case "f", commonIsStatus] ++ on getsCommonMessage [] [stops t3540] ++ ends)
  ++ story 1400 "mobilityGapAdditions9r0c4" (know [isUe, t3540Case "i", commandWithoutAck] ++ on getsCommonMessage [] [stops t3540] ++ ends)
  ++ story 1500 "mobilityGapAdditions9r0c5" (know [isUe, t3540Case "i", commonIsStatus] ++ on getsCommonMessage [] [stops t3540] ++ ends)

def mobilityGapAdditions9Subject : Subject where
  title := "What does not stop T3540 (24.501 5.3.1.3)"
  members := [⟨t3540GoesOnThen.watch⟩]
  scenario := mobilityGapAdditions9Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
