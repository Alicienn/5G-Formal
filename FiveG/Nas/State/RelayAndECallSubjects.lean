import FiveG.Nas.State.RelayAndECall
import FiveG.Nas.Story

/-! The subjects of: The eCall inactivity procedure and the authentication and key agreement for 5G ProSe relays (24.501 5.5.3, 5.5.4). Then the rules about the same cause that never meet. -/
namespace FiveG.Nas

def relayAndECall0Scenario : List Event :=
  story 1000 "RelayAndECall0r0c0" (know [isUe, forECallOnly, inServedSubstate, idleOrInactive, t3444Ended] ++ lack [runs "T3445"] ++ on eCallTimerEnds [startsECallInactivity] ++ ends)
  ++ story 1100 "RelayAndECall0r0c1" (know [isUe, forECallOnly, inServedSubstate, idleOrInactive, t3445Ended] ++ lack [runs "T3444"] ++ on eCallTimerEnds [startsECallInactivity] ++ ends)
  ++ story 1200 "RelayAndECall0r0c2" (know [isUe, forECallOnly, inServedSubstate, idleOrInactive, t3444Ended, t3445Ended] ++ on eCallTimerEnds [startsECallInactivity] ++ ends)
  ++ story 1300 "RelayAndECall0r1c0" (know [isUe] ++ lack [forECallOnly] ++ on eCallTimerEnds [] [startsECallInactivity] ++ ends)
  ++ story 1400 "RelayAndECall0r2c0" (know [isUe] ++ on eCallInactivityRuns [stopsNasTimers, resetsBothCounters, deletesIdentityData] ++ ends)
  ++ story 1500 "RelayAndECall0r2c1" (know [isUe, registered5gs] ++ on eCallInactivityRuns [deregistersForECall] ++ ends)
  ++ story 1600 "RelayAndECall0r2c2" (know [isUe, singleRegistration] ++ on eCallInactivityRuns [handlesEmmForECall] ++ ends)
  ++ story 1700 "RelayAndECall0r2c3" (know [isUe] ++ on eCallInactivityRuns [enters "5GMM-DEREGISTERED.eCALL-INACTIVE"] ++ ends)
  ++ story 1800 "RelayAndECall0r3c0" (know [isUe] ++ on eCallInactivityRuns [] [stopsExemptTimers] ++ ends)
  ++ story 1900 "RelayAndECall0r4c0" (know [isUe, forECallOnly, t3242Runs] ++ on fromGeranToNgran [startsT3444Rest, registersAfterGeran] ++ ends)
  ++ story 2000 "RelayAndECall0r4c1" (know [isUe, forECallOnly, t3243Runs] ++ on fromGeranToNgran [startsT3445Rest, registersAfterGeran] ++ ends)
  ++ story 2100 "RelayAndECall0r5c0" (know [isUe] ++ on directLinkRequest [allocatesPrti] ++ ends)
  ++ story 2200 "RelayAndECall0r6c0" (know [isUe, withSuciOrPruk, relaySecuredByControlPlane] ++ on directLinkRequest [allocatesPrti, sendsRelayRequest, putsAllocatedPrti, putsRelayParameters, startsT3527] ++ ends)
  ++ story 2300 "RelayAndECall0r7c0" (know [isUe] ++ on relayProcedureEnds [releasesPrti] ++ ends)
  ++ story 2400 "RelayAndECall0r8c0" (know [isNetwork] ++ on relayAuthStarts [sendsRelayAuthRequest, copiesRequestPrti, putsAusfEap] ++ ends)
  ++ story 2500 "RelayAndECall0p5x6" (know [isUe, withSuciOrPruk, relaySecuredByControlPlane] ++ on directLinkRequest [allocatesPrti] ++ ends)

def relayAndECall0Subject : Subject where
  title := "The eCall inactivity procedure and the authentication and key agreement for 5G ProSe relays, part 1"
  members := [⟨eCallInactivityStarts.watch⟩, ⟨eCallInactivityOnly.watch⟩, ⟨eCallInactivityActs.watch⟩, ⟨eCallInactivitySpares.watch⟩, ⟨eCallFromGeran.watch⟩, ⟨prtiAllocated.watch⟩, ⟨relayRequestSent.watch⟩, ⟨prtiReleased.watch⟩, ⟨relayAuthRequested.watch⟩]
  scenario := relayAndECall0Scenario
  together := Or.inr (by decide +kernel)

def relayAndECall1Scenario : List Event :=
  story 1000 "RelayAndECall1r0c0" (know [isUe] ++ on relayAuthRequestComes [stopsT3527, forwardsEap] ++ ends)
  ++ story 1100 "RelayAndECall1r1c0" (know [isUe] ++ on eapAnswerComes [sendsRelayAnswer, copiesAuthPrti, putsAnswerEap, startsT3527] ++ ends)
  ++ story 1200 "RelayAndECall1r2c0" (know [isNetwork, moreEap] ++ on relayAnswerComes [sendsRelayAuthRequest] ++ ends)
  ++ story 1300 "RelayAndECall1r3c0" (know [isNetwork] ++ on relaySucceeds [sendsRelayAccept, copiesRequestPrti, putsKeyAndNonce, putsPrukId] ++ ends)
  ++ story 1400 "RelayAndECall1r3c1" (know [isNetwork, eapSuccessGiven] ++ on relaySucceeds [putsSuccessEap] ++ ends)
  ++ story 1500 "RelayAndECall1r4c0" (know [isUe] ++ on relayAcceptComes [forwardsNonce, deemsRelaySuccess, storesPrukId] ++ ends)
  ++ story 1600 "RelayAndECall1r4c1" (know [isUe, eapSuccessGiven] ++ on relayAcceptComes [forwardsSuccess] ++ ends)
  ++ story 1700 "RelayAndECall1r5c0" (know [isNetwork] ++ on relayRefused [sendsRelayReject] ++ ends)
  ++ story 1800 "RelayAndECall1r5c1" (know [isNetwork, refusesRelayRequest] ++ on relayRefused [copiesRequestPrti] ++ ends)
  ++ story 1900 "RelayAndECall1r5c2" (know [isNetwork, eapFailureGiven] ++ on relayRefused [copiesAnswerPrti, putsFailureEap] ++ ends)
  ++ story 2000 "RelayAndECall1r6c0" (know [isUe] ++ on relayRejectComes [deemsRelayFailed, performsPc5Procedure] ++ ends)
  ++ story 2100 "RelayAndECall1r7c0" (know [isUe, toNetworkRelay] ++ on relayLowerFailure [abortsRelay, performsPc5Procedure] ++ ends)

def relayAndECall1Subject : Subject where
  title := "The eCall inactivity procedure and the authentication and key agreement for 5G ProSe relays, part 2"
  members := [⟨relayAuthForwarded.watch⟩, ⟨relayAnswerSent.watch⟩, ⟨relayAuthAgain.watch⟩, ⟨relayAccepted.watch⟩, ⟨relayAcceptUsed.watch⟩, ⟨relayRejected.watch⟩, ⟨relayRejectUsed.watch⟩, ⟨relayAbortsOnFailure.watch⟩]
  scenario := relayAndECall1Scenario
  together := Or.inr (by decide +kernel)

def relayAndECall2Scenario : List Event :=
  story 1000 "RelayAndECall2r0c0" (know [isUe, upToFourth] ++ lack [atFifthExpiry] ++ on t3527Expires [resendsRelay, restartsT3527] ++ ends)
  ++ story 1100 "RelayAndECall2r0c1" (know [isUe, atFifthExpiry] ++ on t3527Expires [abortsRelay] ++ ends)
  ++ story 1200 "RelayAndECall2r1c0" (know [isUe, atFifthExpiry] ++ on t3527Expires [] [resendsRelay] ++ ends)
  ++ story 1300 "RelayAndECall2r1c1" (know [isUe, upToFourth] ++ lack [atFifthExpiry] ++ on t3527Expires [] [abortsRelay] ++ ends)
  ++ story 1400 "RelayAndECall2r2c0" (know [isUe] ++ on relayMeetsDereg [abortsRelay, proceedsDereg, performsPc5Procedure] ++ ends)
  ++ story 1500 "RelayAndECall2r3c0" (know [isNetwork] ++ on relayMeetsDereg [abortsRelay, proceedsDereg] ++ ends)
  ++ story 1600 "RelayAndECall2r4c0" (know [isNetwork, beforeRelayAnswer] ++ on relayLowerFailureNw [abortsRelay] ++ ends)
  ++ story 1700 "RelayAndECall2r5c0" (know [isNetwork] ++ on relayMeetsOther [progressesBothProcedures] ++ ends)

def relayAndECall2Subject : Subject where
  title := "The eCall inactivity procedure and the authentication and key agreement for 5G ProSe relays, part 3"
  members := [⟨relayRepeats.watch⟩, ⟨relayRepeatsNoMore.watch⟩, ⟨relayYieldsToDereg.watch⟩, ⟨relayYieldsAtNetwork.watch⟩, ⟨relayFailsAtNetwork.watch⟩, ⟨relayBesidesOthers.watch⟩]
  scenario := relayAndECall2Scenario
  together := Or.inr (by decide +kernel)

theorem eCallInactivityStarts_or_eCallInactivityOnly : Apart eCallInactivityStarts eCallInactivityOnly := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
theorem eCallInactivityActs_or_eCallInactivitySpares : Apart eCallInactivityActs eCallInactivitySpares := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩
def prtiAllocated_with_relayRequestSent : Agree prtiAllocated relayRequestSent := ⟨{ facts := [(withSuciOrPruk, true), (relaySecuredByControlPlane, true)], deed := allocatesPrti, done := true }, by decide +kernel⟩
theorem relayRepeats_or_relayRepeatsNoMore : Apart relayRepeats relayRepeatsNoMore := ⟨fun _ h k => Step.casesApart (by decide +kernel) h k⟩

end FiveG.Nas
