import FiveG.Nas.Mobility.Timers
import FiveG.Nas.Story

/-! The subjects of the periodic registration update timer, the mobile reachable timer, the de-registration timers and T3502 (24.501 5.3.7, 5.3.8). -/
namespace FiveG.Nas

def mmTimers0Scenario : List Event :=
  story 1000 "T0r0c0n" (know [isNetwork, registeredNon3gpp] ++ on non3gppReleased [starts non3gppImplicitTimer] ++ ends)
  ++ story 1100 "T0r1c0u" (know [isUe, registeredNon3gpp] ++ on non3gppReleased [resets non3gppDeregTimer, starts non3gppDeregTimer] ++ ends)
  ++ story 1200 "T0r2c0u" (know [isUe, runs non3gppDeregTimer] ++ on entersNon3gppConnectedOrDeregistered [stops non3gppDeregTimer] ++ ends)
  ++ story 1300 "T0r3c0u" (know [isUe, runs non3gppDeregTimer] ++ on non3gppConnectionEstablished [stops non3gppDeregTimer] ++ ends)
  ++ story 1400 "T0r4c0n" (know [isNetwork] ++ on setsTimerValues [] [implicitNotLonger] ++ ends)
  ++ story 1500 "T0r5c0u" (know [isUe] ++ lack [t3512Deactivated] ++ on getsT3512 [appliesT3512InTaiList] ++ ends)
  ++ story 1600 "T0r6c0u" (know [isUe, t3512Off] ++ on periodicMoment [] [periodicUpdate] ++ ends)
  ++ story 1700 "T0r6c1u" (know [isUe, onlyNon3gppRegistered] ++ on periodicMoment [] [periodicUpdate] ++ ends)
  ++ story 1800 "T0r7c0u" (know [isUe] ++ lack [strictlyPeriodicIndicated] ++ on toIdleOver3gpp [resets t3512, starts t3512] ++ ends)

def mmTimers0Subject : Subject where
  title := "5GMM: periodic and de-registration timers, part 1"
  members := [⟨amfStartsNon3gppImplicit.watch⟩, ⟨ueStartsNon3gppTimer.watch⟩, ⟨stopsNon3gppTimer.watch⟩, ⟨stopsNon3gppTimerOnConnection.watch⟩, ⟨non3gppImplicitLonger.watch⟩, ⟨appliesT3512.watch⟩, ⟨noPeriodicWhenDeactivated.watch⟩, ⟨t3512StartsInIdle.watch⟩]
  scenario := mmTimers0Scenario
  together := Or.inr (by decide +kernel)

def mmTimers1Scenario : List Event :=
  story 1000 "T1r0c0u" (know [isUe, runs t3512] ++ lack [strictlyPeriodicIndicated] ++ on entersConnectedOrDeregistered3gpp [stops t3512] ++ ends)
  ++ story 1100 "T1r1c0u" (know [isUe, strictlyPeriodicIndicated] ++ on completesRegistration [starts t3512] ++ ends)
  ++ story 1200 "T1r2c0u" (know [isUe, strictlyPeriodicIndicated] ++ on toIdleOver3gpp [] [stops t3512, resets t3512] ++ ends)
  ++ story 1300 "T1r3c0u" (know [isUe, strictlyPeriodicIndicated] ++ lack [entersDeregistered3gpp] ++ on entersConnectedOrDeregistered3gpp [] [stops t3512, resets t3512] ++ ends)
  ++ story 1400 "T1r4c0u" (know [isUe, registeredForEmergency] ++ on (expires t3512) [deregistersLocally] ++ ends)
  ++ story 1500 "T1r4c2u" (know [isUe, notNormalNorNonAllowed] ++ lack [registeredForEmergency] ++ on (expires t3512) [periodicDelayed] ++ ends)
  ++ story 1600 "T1r4c3u" (know [isUe, strictlyPeriodicIndicated, notIdle3gpp] ++ lack [registeredForEmergency] ++ on (expires t3512) [resets t3512, starts t3512] ++ ends)
  ++ story 1700 "T1r5c0u" (know [isUe, registeredForEmergency] ++ on (expires t3512) [] [periodicUpdate] ++ ends)
  ++ story 1800 "T1r6c0u" (know [isUe] ++ on emergencyRegisteredSuitable [regainsNormalService] ++ ends)
  ++ story 1900 "T1r7c0n" (know [isNetwork] ++ lack [registeredForEmergency] ++ on setsTimerValues [reachableLonger] ++ ends)
  ++ story 2000 "T1r7c1n" (know [isNetwork, registeredForEmergency] ++ on setsTimerValues [reachableEqual] ++ ends)

def mmTimers1Subject : Subject where
  title := "5GMM: periodic and de-registration timers, part 2"
  members := [⟨t3512StopsOutOfIdle.watch⟩, ⟨strictT3512AfterRegistration.watch⟩, ⟨strictT3512Kept.watch⟩, ⟨strictT3512KeptWhenConnected.watch⟩, ⟨t3512Expiry.watch⟩, ⟨noPeriodicForEmergency.watch⟩, ⟨mayReregisterAfterEmergency.watch⟩, ⟨reachableTimerValue.watch⟩]
  scenario := mmTimers1Scenario
  together := Or.inr (by decide +kernel)

def mmTimers2Scenario : List Event :=
  story 1000 "T2r0c0n" (know [isNetwork] ++ on amfReleases [resets reachableTimer, starts reachableTimer] ++ ends)
  ++ story 1100 "T2r1c0n" (know [isNetwork, runs reachableTimer] ++ on nasConnectionEstablished [stops reachableTimer] ++ ends)
  ++ story 1200 "T2r1c1n" (know [isNetwork, runs implicitTimer] ++ on nasConnectionEstablished [stops implicitTimer] ++ ends)
  ++ story 1300 "T2r2c0n" (know [isNetwork, runs non3gppImplicitTimer] ++ on non3gppConnectionEstablished [stops non3gppImplicitTimer] ++ ends)
  ++ story 1400 "T2r3c0n" (know [isNetwork, registeredForEmergency] ++ on (expires reachableTimer) [deregistersLocally] ++ ends)
  ++ story 1500 "T2r3c1n" (know [isNetwork] ++ lack [registeredForEmergency] ++ on (expires reachableTimer) [starts implicitTimer] ++ ends)
  ++ story 1600 "T2r4c0n" (know [isNetwork, micoAsActive] ++ on entersIdle [starts implicitTimer] ++ ends)
  ++ story 1700 "T2r5c0n" (know [isNetwork] ++ on (expires implicitTimer) [deregistersImplicitly] ++ ends)
  ++ story 1800 "T2r6c0n" (know [isNetwork] ++ on (expires non3gppImplicitTimer) [deregistersImplicitly, enteredDeregisteredNon3gpp] ++ ends)
  ++ story 1900 "T2r7c0u" (know [isUe] ++ on (expires non3gppDeregTimer) [enteredDeregisteredNon3gpp] ++ ends)

def mmTimers2Subject : Subject where
  title := "5GMM: periodic and de-registration timers, part 3"
  members := [⟨reachableTimerOnRelease.watch⟩, ⟨timersStopOnConnection.watch⟩, ⟨non3gppImplicitStops.watch⟩, ⟨reachableExpiry.watch⟩, ⟨implicitTimerWithMico.watch⟩, ⟨implicitExpiry.watch⟩, ⟨non3gppImplicitExpiry.watch⟩, ⟨non3gppDeregExpiry.watch⟩]
  scenario := mmTimers2Scenario
  together := Or.inr (by decide +kernel)

def mmTimers3Scenario : List Event :=
  story 1000 "T3r0c0n" (know [isNetwork, t3346OverT3512] ++ lack [deregistrationFor "3GPP access"] ++ on givesT3346Long [sumOverT3346] ++ ends)
  ++ story 1100 "T3r0c1n" (know [isNetwork, t3346OverNon3gppTimer] ++ lack [deregistrationFor "Non-3GPP access"] ++ on givesT3346Long [implicitPlus8] ++ ends)
  ++ story 1200 "T3r1c0u" (know [isUe, t3346OverNon3gppTimer] ++ lack [deregistrationFor "Non-3GPP access"] ++ on getsT3346Long [deregTimerPlus4] ++ ends)
  ++ story 1300 "T3r2c0u" (know [isUe, inRegistrationAcceptMessage, t3502Given] ++ lack [t3502DeactivatedGiven] ++ on getsT3502 [appliesT3502InArea] ++ ends)
  ++ story 1400 "T3r2c1u" (know [isUe, inInitialRejectProtected] ++ lack [t3502DeactivatedGiven] ++ on getsT3502 [appliesT3502Protected] ++ ends)
  ++ story 1500 "T3r3c0u" (know [isUe, unprotectedT3502Reject] ++ on getsT3502 [usesDefaultT3502] ++ ends)
  ++ story 1600 "T3r3c1u" (know [isUe, inRegistrationAcceptMessage] ++ lack [t3502Given, periodicRequested] ++ on getsT3502 [usesDefaultT3502] ++ ends)
  ++ story 1700 "T3r3c2u" (know [isUe, t3502DeactivatedGiven] ++ on getsT3502 [usesDefaultT3502] ++ ends)
  ++ story 1800 "T3r4c0u" (know [isUe, noStoredT3502] ++ on t3502Moment [usesDefaultT3502] ++ ends)
  ++ story 1900 "T3r4c1u" (know [isUe, newNetworkFiveFailures] ++ on t3502Moment [usesDefaultT3502] ++ ends)

def mmTimers3Subject : Subject where
  title := "5GMM: periodic and de-registration timers, part 4"
  members := [⟨timersCoverT3346.watch⟩, ⟨deregTimerCoversT3346.watch⟩, ⟨appliesT3502.watch⟩, ⟨defaultT3502.watch⟩, ⟨defaultT3502Otherwise.watch⟩]
  scenario := mmTimers3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
