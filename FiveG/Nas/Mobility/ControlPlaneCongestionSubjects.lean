import FiveG.Nas.Mobility.ControlPlaneCongestion
import FiveG.Nas.Story

/-! The subjects of congestion control for user data via the control plane, and UEs configured to use timer T3245 (24.501 5.3.19, 5.3.19A). -/
namespace FiveG.Nas

def mmControlPlaneCongestion0Scenario : List Event :=
  story 1000 "P0r0c0n" (know [isNetwork] ++ on cpCongestionDecided [mayActivateCp] ++ ends)
  ++ story 1100 "P0r1c0n" (know [isNetwork, cpCongestionActive, inAcceptOrServiceAnswer] ++ on fillsMessage [putsT3448] ++ ends)
  ++ story 1200 "P0r2c0n" (know [isNetwork, cpCongestionActive, inAcceptOrServiceAnswer] ++ on fillsMessage [storesCpBackOff] ++ ends)
  ++ story 1300 "P0r3c0n" (know [isNetwork, cpCongestionActive, inAcceptOrServiceAnswer] ++ on fillsMessage [desynchronisesT3448] ++ ends)
  ++ story 1400 "P0r4c0u" (know [isUe, t3448Usable, integrityProtected] ++ on getsT3448 [startsT3448Given] ++ ends)
  ++ story 1500 "P0r5c0n" (know [isNetwork] ++ on stopsT3448ByAccept [acceptWithoutT3448] ++ ends)
  ++ story 1600 "P0r6c0n" (know [isNetwork, cpBackOffStored] ++ lack [highPriority] ++ on getsCpData [rejectsCpDataForBackOff] ++ ends)
  ++ story 1700 "P0r7c0n" (know [isNetwork, highPriority, policySparesHighPriority] ++ on getsCpData [] [rejectsCpDataForBackOff] ++ ends)

def mmControlPlaneCongestion0Subject : Subject where
  title := "5GMM: control plane data back-off and T3245, part 1"
  members := [⟨mayActivateCpCongestion.watch⟩, ⟨mayGiveT3448InCongestion.watch⟩, ⟨storesCpBackOffTime.watch⟩, ⟨shouldDesynchroniseT3448.watch⟩, ⟨startsT3448FromMessage.watch⟩, ⟨stopsT3448WithoutValue.watch⟩, ⟨mayRejectCpData.watch⟩, ⟨sparesHighPriorityCpData.watch⟩]
  scenario := mmControlPlaneCongestion0Scenario
  together := Or.inr (by decide +kernel)

def mmControlPlaneCongestion1Scenario : List Event :=
  story 1000 "P1r0c0u" (know [isUe, runs t3448] ++ lack [connected .gpp, exceptionAllowed] ++ on cpDataToSend [] [startsCpTransport] ++ ends)
  ++ story 1100 "P1r1c0u" (know [isUe, runs t3448, pagingWithoutData] ++ on cpServiceRequest [sendsCpServiceRequest] ++ ends)
  ++ story 1200 "P1r1c1u" (know [isUe, runs t3448, forEmergencyOrFallback] ++ on cpServiceRequest [sendsCpServiceRequest] ++ ends)
  ++ story 1300 "P1r2c0u" (know [isUe, runs t3448] ++ on leavesT3448Network [stops t3448] ++ ends)
  ++ story 1400 "P1r3c0u" (know [isUe, usesT3245] ++ lack [snpnMode, runs t3245] ++ on forbidsPlmnOrUsim [startsT3245As4116] ++ ends)
  ++ story 1500 "P1r4c0u" (know [isUe, usesT3245] ++ lack [snpnMode, registeredForDisasterRoaming] ++ on (expires t3245) [erasesForbiddenPlmns, selectsCellAgain] ++ ends)
  ++ story 1600 "P1r4c1u" (know [isUe, usesT3245, snpnMode] ++ on (expires t3245) [erasesForbiddenSnpns, selectsCellsAs38304] ++ ends)
  ++ story 1700 "P1r5c0u" (know [isUe, usesT3245, t3245Left, elapsedKnown] ++ on switchedOnWithT3245 [restartsT3245Rest] ++ ends)
  ++ story 1800 "P1r5c1u" (know [isUe, usesT3245, elapsedKnown] ++ lack [t3245Left] ++ on switchedOnWithT3245 [actsAsT3245Expired] ++ ends)
  ++ story 1900 "P1r5c2u" (know [isUe, usesT3245] ++ lack [elapsedKnown] ++ on switchedOnWithT3245 [restartsT3245Left] ++ ends)
  ++ story 2000 "P1r6c0u" (know [isUe, usesT3245, snpnMode] ++ lack [runs t3245] ++ on forbidsSnpnOrEntry [startsT3245Random] ++ ends)
  ++ story 2100 "P1r7c0u" (know [isUe, usesT3245, snpnMode, nextValidPeriod] ++ lack [runs t3245] ++ on forbidsLocalizedSnpn [startsT3245InPeriod] ++ ends)
  ++ story 2200 "P1r7c1u" (know [isUe, usesT3245, snpnMode] ++ lack [runs t3245, nextValidPeriod] ++ on forbidsLocalizedSnpn [startsT3245Random] ++ ends)

def mmControlPlaneCongestion1Subject : Subject where
  title := "5GMM: control plane data back-off and T3245, part 2"
  members := [⟨noCpDataDuringT3448.watch⟩, ⟨mayAnswerDuringT3448.watch⟩, ⟨stopsT3448OnLeaving.watch⟩, ⟨startsT3245OnForbidding.watch⟩, ⟨t3245ExpiryErases.watch⟩, ⟨t3245AfterSwitchOn.watch⟩, ⟨startsT3245ForSnpn.watch⟩, ⟨startsT3245ForLocalized.watch⟩]
  scenario := mmControlPlaneCongestion1Scenario
  together := Or.inr (by decide +kernel)

def mmControlPlaneCongestion2Scenario : List Event :=
  story 1000 "P2r0c0n" (know [isNetwork, inAcceptOrServiceAnswer] ++ lack [cpCongestionActive] ++ on fillsMessage [] [putsT3448] ++ ends)
  ++ story 1100 "P2r1c0u" (know [isUe, usesT3245, runs t3245] ++ lack [snpnMode] ++ on forbidsPlmnOrUsim [] [startsT3245As4116] ++ ends)
  ++ story 1200 "P2r2c0u" (know [isUe, usesT3245, snpnMode, runs t3245] ++ on forbidsSnpnOrEntry [] [startsT3245Random] ++ ends)
  ++ story 1300 "P2r3c0u" (know [isUe, usesT3245, snpnMode, runs t3245, nextValidPeriod] ++ on forbidsLocalizedSnpn [] [startsT3245InPeriod] ++ ends)
  ++ story 1400 "P2r4c0u" (know [isUe, usesT3245, registeredForDisasterRoaming] ++ lack [snpnMode] ++ on (expires t3245) [] [erasesForbiddenPlmns] ++ ends)

def mmControlPlaneCongestion2Subject : Subject where
  title := "5GMM: control plane data back-off and T3245, part 3"
  members := [⟨noT3448WithoutCongestion.watch⟩, ⟨t3245KeptRunning.watch⟩, ⟨t3245KeptRunningForSnpn.watch⟩, ⟨t3245KeptRunningForLocalized.watch⟩, ⟨t3245KeepsListsInDisaster.watch⟩]
  scenario := mmControlPlaneCongestion2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
