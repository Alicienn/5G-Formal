import FiveG.Nas.General.Wireline
import FiveG.Nas.Story

/-! The subjects of uE parameters update, ATSSS and wireline access (24.501 4.11, 4.12, 4.13) -/
namespace FiveG.Nas

def genWireline0Scenario : List Event :=
  story 1000 "Wir0r0c0" (know [isNetwork] ++ on nwUpdatesUeParameters [updatesByDlTransport] ++ ends)
  ++ story 1100 "Wir0r0c1" (know [isNetwork, inPlmnUpdate] ++ on nwUpdatesUeParameters [updatesPlmnParameters] ++ ends)
  ++ story 1200 "Wir0r0c2" (know [isNetwork, snpnMode] ++ on nwUpdatesUeParameters [updatesSnpnParameters] ++ ends)
  ++ story 1300 "Wir0r1c0" (know [isUe] ++ on ueAcksParameters [acksByUlTransport] ++ ends)
  ++ story 1400 "Wir0r2c0" (know [isUe] ++ on ueWantsMaSession [managesMaAs24193] ++ ends)
  ++ story 1500 "Wir0r3c0" (know [isUe, usesCiot] ++ on ueWantsMaSession [] [asksMaSession] ++ ends)
  ++ story 1600 "Wir0r4c0" (know [isUe] ++ lack [rgOverWireline] ++ on rgOverAccess [rgAppliesUe3gpp] ++ ends)
  ++ story 1700 "Wir0r4c1" (know [isUe, rgOverWireline] ++ on rgOverAccess [rgAppliesUeNon3gpp] ++ ends)
  ++ story 1800 "Wir0r4c2" (know [isUe, rgOverWireline, rgSessionsGone] ++ on rgOverAccess [rgKeepsN1Wireline] ++ ends)
  ++ story 1900 "Wir0r4c3" (know [isUe, rgBothSamePlmn] ++ on rgOverAccess [rgOneAmf] ++ ends)
  ++ story 2000 "Wir0r5c0" (know [isNetwork] ++ on wagfActs [wagfAppliesUeNon3gpp] ++ ends)
  ++ story 2100 "Wir0r5c1" (know [isNetwork, forN5gc, wagfRegistered] ++ lack [wagfHasSession] ++ on wagfActs [wagfAsksSession] ++ ends)
  ++ story 2200 "Wir0r6c0" (know [isNetwork, wagfHasSession, forN5gc] ++ on wagfActs [] [twifSecondSession] ++ ends)
  ++ story 2300 "Wir0r6c1" (know [isNetwork, wagfHasSession] ++ on wagfActs [] [wagfSessionAuth] ++ ends)
  ++ story 2400 "Wir0r7c0" (know [isUe, forAun3, aun3Registered] ++ lack [rgHasDeviceSession] ++ on rgActsForAun3 [rgAsksDeviceSession] ++ ends)
  ++ story 2500 "Wir0r7c1" (know [isUe] ++ lack [forAun3, rgHasDeviceSession] ++ on rgActsForAun3 [rgAsksDeviceSession] ++ ends)

def genWireline0Subject : Subject where
  title := "UE parameters update, ATSSS and wireline access, part 1"
  members := [⟨updatesParametersByNas.watch⟩, ⟨acksParameters.watch⟩, ⟨atsssByMaSession.watch⟩, ⟨noMaWithCiot.watch⟩, ⟨rgFollowsUeDemands.watch⟩, ⟨wagfFollowsUeDemands.watch⟩, ⟨wagfLimits.watch⟩, ⟨rgForDevices.watch⟩]
  scenario := genWireline0Scenario
  together := Or.inr (by decide +kernel)

def genWireline1Scenario : List Event :=
  story 1000 "Wir1r0c0" (know [isUe, forAun3] ++ lack [rgWirelineUp] ++ on rgActsForAun3 [] [rgRegistersAun3] ++ ends)
  ++ story 1100 "Wir1r0c1" (know [isUe, forAun3] ++ on rgActsForAun3 [] [rgRequestedNssaiAun3] ++ ends)
  ++ story 1200 "Wir1r0c2" (know [isUe, rgHasDeviceSession] ++ on rgActsForAun3 [] [rgSecondDeviceSession] ++ ends)
  ++ story 1300 "Wir1r1c0" (know [isUe] ++ on rgStateIndication [classmarkNoAndsp] ++ ends)
  ++ story 1400 "Wir1r2c0" (know [isNetwork] ++ on nwSetsUpQosFlow [providesN3qai] ++ ends)
  ++ story 1500 "Wir1r3c0" (know [isNetwork] ++ on amfNoRgForAun3 [deregistersAun3Locally] ++ ends)

def genWireline1Subject : Subject where
  title := "UE parameters update, ATSSS and wireline access, part 2"
  members := [⟨rgDeviceLimits.watch⟩, ⟨rgClassmark.watch⟩, ⟨mayGiveN3qai.watch⟩, ⟨dropsOrphanAun3.watch⟩]
  scenario := genWireline1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
