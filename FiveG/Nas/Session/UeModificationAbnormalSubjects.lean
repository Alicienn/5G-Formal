import FiveG.Nas.Session.UeModificationAbnormal
import FiveG.Nas.Story

/-! The subjects of the abnormal cases of the UE-requested PDU session modification, in the UE and at the SMF (24.501 6.4.2.5, 6.4.2.6). -/
namespace FiveG.Nas

def uma1Scenario : List Event :=
  story 1000 "Umaar0x0" (know [isUe] ++ lack [fifthExpiry] ++ on t3581Expires [resendsSm modificationRequestName, smDeed "PDU session information of the first sending sent again", starts t3581] ++ ends)
  ++   story 1100 "Umaar0x1" (know [isUe, fifthExpiry] ++ on t3581Expires [aborts ueModificationProc, releasesPtiValue] ++ ends)
  ++   story 2000 "Umaar1x0" (know [isUe, smMessageIs modificationRejectName, smCauseIs 43] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [releasesLocally, stops t3581] ++ ends)
  ++   story 3000 "Umaar2x0" (know [isUe, smMessageIs releaseCommandName, modifyingOwnIt] ++ lack [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName] ++ on getsNetworkSm [aborts ueModificationProc, continues nwReleaseProc] ++ ends)
  ++   story 4000 "Umaar3x0" (know [isUe, ipOrEthernet, rqosRevoked] ++ on getsRqiPacket [ignoresRqi, handlesPacket] ++ ends)
  ++   story 5000 "Umaar4x0" (know [isUe, notForwardedBecause areaRestriction, withModificationRequestSent] ++ on getsSmNotForwarded [aborts ueModificationProc, stops t3581] ++ ends)
  ++   story 5100 "Umaar4x1" (know [isUe, notForwardedBecause routingFailure, withModificationRequestSent] ++ on getsSmNotForwarded [aborts ueModificationProc, stops t3581] ++ ends)

def uma1Subject : Subject where
  title := "5GSM: the abnormal UE-requested modification, part 1"
  members := [⟨repeatsModificationRequest.watch⟩, ⟨localReleaseAt43.watch⟩, ⟨releaseCommandWinsOverModification.watch⟩, ⟨ignoresRqiAfterRevocation.watch⟩, ⟨abortsUnforwardedModification.watch⟩]
  scenario := uma1Scenario
  together := Or.inr (by decide +kernel)

def uma2Scenario : List Event :=
  story 1000 "Umabr0x0" (know [isUe, modifyingOwnIt, requestOverExisting] ++ lack [lastRequestAfterExpiry] ++ on requestCut [resendsSm modificationRequestName, stops t3581, starts t3581] ++ ends)
  ++   story 2000 "Umabr1x0" (know [isUe, modifyingOwnIt] ++ lack [requestOverExisting] ++ on requestCut [] [resendsSm modificationRequestName] ++ ends)
  ++   story 2100 "Umabr1x1" (know [isUe, modifyingOwnIt, lastRequestAfterExpiry] ++ on requestCut [] [resendsSm modificationRequestName] ++ ends)
  ++   story 3000 "Umabr2x0" (know [isUe, smMessageIs modificationRejectName, smCauseIs 31, askedRuleDeletion] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [stops t3581] ++ ends)
  ++   story 4000 "Umabr3x0" (know [isUe, smMessageIs modificationRejectName, smCauseIs 31, askedRuleDeletion] ++ lack [smMessageIs releaseRejectName] ++ on getsOwnAnswer [releasesLocally, initiates ueReleaseProc] ++ ends)
  ++   story 5000 "Umabr4x0" (know [isUe, rejectedAt31AfterDeletion] ++ on releasesLocally [registersWithSessionStatus] ++ ends)

def uma2Subject : Subject where
  title := "5GSM: the abnormal UE-requested modification, part 2"
  members := [⟨mayResendModificationAfterCut.watch⟩, ⟨noImmediateResendOtherwise.watch⟩, ⟨stopsTimerAt31.watch⟩, ⟨mayReleaseAt31.watch⟩, ⟨registersAfterLocalReleaseAt31.watch⟩]
  scenario := uma2Scenario
  together := Or.inr (by decide +kernel)

def uma3Scenario : List Event :=
  story 1000 "Umacr0x0" (know [isNetwork, smMessageIs modificationRequestName, emergencySession] ++ lack [withIe smCauseIe, forCapabilityIndication, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [rejectsModificationWith 31] ++ ends)
  ++   story 1100 "Umacr0x1" (know [isNetwork, smMessageIs modificationRequestName, emergencySession, withIe smCauseIe] ++ lack [requestCauseAllowed, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [rejectsModificationWith 31] ++ ends)
  ++   story 2000 "Umacr1x0" (know [isNetwork, smMessageIs modificationRequestName, sessionState stateInactive] ++ lack [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [rejectsModificationWith 43] ++ ends)
  ++   story 3000 "Umacr2x0" (know [isNetwork, smMessageIs modificationRequestName, exemptedFrom "DNN based congestion activated in the AMF"] ++ lack [givesDataOffStatusIe, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [rejectsModificationWith 26] ++ ends)
  ++   story 3100 "Umacr2x1" (know [isNetwork, smMessageIs modificationRequestName, exemptedFrom "S-NSSAI and DNN based congestion activated in the AMF"] ++ lack [givesDataOffStatusIe, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [rejectsModificationWith 67] ++ ends)
  ++   story 4000 "Umacr3x0" (know [isNetwork, triggeredByUe] ++ lack [dueToHandover] ++ on commandNotForwarded [sendsSmMessage modificationRejectName] ++ ends)
  ++   story 5000 "Umacr4x0" (know [isNetwork, smMessageIs modificationRequestName, forMaModification, noSteeringIndicated] ++ lack [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [rejectsModificationWith 95] ++ ends)

def uma3Subject : Subject where
  title := "5GSM: the abnormal UE-requested modification, part 3"
  members := [⟨rejectsEmergencyModification.watch⟩, ⟨answersInactiveModification.watch⟩, ⟨rejectsExemptedModification.watch⟩, ⟨rejectsAfterUnforwardedCommand.watch⟩, ⟨rejectsMaWithoutSteering.watch⟩]
  scenario := uma3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
