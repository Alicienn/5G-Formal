import FiveG.Nas.Mobility.MicoAdditions
import FiveG.Nas.Story

/-! The subjects of: what MICO mode and T3346 exclude (24.501 5.3.6, 5.3.9) -/
namespace FiveG.Nas

def mobilityMicoAdditions0Scenario : List Event :=
  story 1000 "mobilityMicoAdditions0r0c0" (know [isUe] ++ lack [normalOrNonAllowed] ++ on micoAtStake [] [activatesMicoNoCell] ++ ends)
  ++ story 1100 "mobilityMicoAdditions0r0c1" (know [isUe] ++ lack [idleMode3gpp, t3324JustExpired] ++ on micoAtStake [] [activatesMicoNoCell] ++ ends)
  ++ story 1200 "mobilityMicoAdditions0r0c2" (know [isUe, activeTimeReceived] ++ lack [t3324JustExpired] ++ on micoAtStake [] [activatesMicoNoCell] ++ ends)
  ++ story 1300 "mobilityMicoAdditions0r1c0" (know [isNetwork] ++ lack [micoWasAsked] ++ on micoAnswered [] [sendsMicoIndication] ++ ends)
  ++ story 1400 "mobilityMicoAdditions0r1c1" (know [isNetwork] ++ lack [strictTimerSaid] ++ on micoAnswered [] [saysStrictTimerThere] ++ ends)
  ++ story 1500 "mobilityMicoAdditions0r2c0" (know [isUe] ++ lack [givesActiveTimeThere] ++ on asksMicoTimers [] [asksT3512Value] ++ ends)
  ++ story 1600 "mobilityMicoAdditions0r3c0" (know [isUe] ++ on micoStarts [] [stopsSearchTimers] ++ ends)

def mobilityMicoAdditions0Subject : Subject where
  title := "What MICO mode and T3346 exclude (24.501 5.3.6, 5.3.9), part 1"
  members := [⟨micoOnlyInThoseCases.watch⟩, ⟨micoOnlyWhenAsked.watch⟩, ⟨t3512OnlyWithActiveTime.watch⟩, ⟨micoKeepsSearchTimers.watch⟩]
  scenario := mobilityMicoAdditions0Scenario
  together := Or.inr (by decide +kernel)

def mobilityMicoAdditions1Scenario : List Event :=
  story 1000 "mobilityMicoAdditions1r0c0" (know [isNetwork] ++ on congestedAmfRejects [putsT3346InReject] ++ ends)
  ++ story 1100 "mobilityMicoAdditions1r1c0" (know [isUe, t3346Bars] ++ lack [highPriority, sgcEmergency, coverageReport, exemptByProcedure] ++ on wantsMmProcedure [] [startsMmProcedure] ++ ends)

def mobilityMicoAdditions1Subject : Subject where
  title := "What MICO mode and T3346 exclude (24.501 5.3.6, 5.3.9), part 2"
  members := [⟨mayGiveT3346InReject.watch⟩, ⟨t3346BarsProcedures.watch⟩]
  scenario := mobilityMicoAdditions1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
