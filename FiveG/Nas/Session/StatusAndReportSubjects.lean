import FiveG.Nas.Session.StatusAndReport
import FiveG.Nas.Story

/-! The subjects of the 5GSM status procedure, the exchange of extended protocol configuration options, and the 5G ProSe remote UE report (24.501 6.5, 6.6). -/
namespace FiveG.Nas

def sr1Scenario : List Event :=
  story 1000 "Srar0x0" (know [isUe, smCauseIs 43] ++ on getsSmStatus [aborts sessionProcedures, releasesLocally, stopsTheirTimers, setsSessionState stateInactive] ++ ends)
  ++   story 1100 "Srar0x1" (know [isUe, smCauseIs 47] ++ on getsSmStatus [aborts ptiProcedures, stopsTheirTimers] ++ ends)
  ++   story 1200 "Srar0x2" (know [isUe, smCauseIs 81] ++ on getsSmStatus [aborts ptiProcedures, stopsTheirTimers] ++ ends)
  ++   story 1300 "Srar0x3" (know [isUe, smCauseIs 97] ++ on getsSmStatus [aborts ptiOrSessionProcedures, stopsTheirTimers] ++ ends)
  ++   story 2000 "Srar1x0" (know [isUe] ++ lack [smCauseIs 43, smCauseIs 47, smCauseIs 81, smCauseIs 97] ++ on getsSmStatus [] [radioVisibleChange] ++ ends)
  ++   story 3000 "Srar2x0" (know [isNetwork, smCauseIs 43] ++ on getsSmStatus [aborts ptiOrSessionProcedures, stopsTheirTimers, releasesLocally] ++ ends)
  ++   story 3100 "Srar2x1" (know [isNetwork, smCauseIs 47] ++ on getsSmStatus [aborts ptiProcedures, stopsTheirTimers] ++ ends)
  ++   story 3200 "Srar2x2" (know [isNetwork, smCauseIs 47, ptiOfEstablishmentAccept] ++ on getsSmStatus [smDeed "local release of the PDU session of the PDU SESSION ESTABLISHMENT ACCEPT"] ++ ends)
  ++   story 3300 "Srar2x3" (know [isNetwork, smCauseIs 81] ++ on getsSmStatus [aborts ptiProcedures, stopsTheirTimers] ++ ends)
  ++   story 3400 "Srar2x4" (know [isNetwork, smCauseIs 96] ++ on getsSmStatus [aborts ptiOrSessionProcedures, stopsTheirTimers] ++ ends)
  ++   story 3500 "Srar2x5" (know [isNetwork, smCauseIs 97] ++ on getsSmStatus [aborts ptiOrSessionProcedures, stopsTheirTimers] ++ ends)
  ++   story 4000 "Srar3x0" (know [isNetwork] ++ on givesPco [setsSm "protocol configuration options" "in the Extended protocol configuration options IE"] ++ ends)
  ++   story 5000 "Srar4x0" (know [isUe, runsT t3396] ++ on remoteUesChange [] [initiates remoteReportProc] ++ ends)
  ++   story 5100 "Srar4x1" (know [isUe, runsT t3584] ++ on remoteUesChange [] [initiates remoteReportProc] ++ ends)
  ++   story 5200 "Srar4x2" (know [isUe, runsT t3585] ++ on remoteUesChange [] [initiates remoteReportProc] ++ ends)

def sr1Subject : Subject where
  title := "5GSM: status, ePCO and remote UE report, part 1"
  members := [⟨ueTakesStatus.watch⟩, ⟨ueQuietAtOtherStatus.watch⟩, ⟨smfTakesStatus.watch⟩, ⟨pcoInEpco.watch⟩, ⟨noReportWhileHeld.watch⟩]
  scenario := sr1Scenario
  together := Or.inr (by decide +kernel)

def sr2Scenario : List Event :=
  story 1000 "Srbr0x0" (know [isUe] ++ on remoteUesChange [reportHas "Remote UE context connected or disconnected" "the identities of the remote UEs connected or disconnected", reportHas "PDU session ID" "that of the PDU session of the remote UEs", reportHas "PTI" "a PTI not in use, allocated", transportsSm remoteReportName, starts t3586] ++ ends)
  ++   story 1100 "Srbr0x1" (know [isUe, userPlaneSecurity] ++ on remoteUesChange [reportHas "Remote UE ID" "the UP-PRUK ID of the remote UE"] ++ ends)
  ++   story 1200 "Srbr0x2" (know [isUe, controlPlaneSecurity] ++ on remoteUesChange [reportHas "Remote UE ID" "the CP-PRUK ID of the remote UE"] ++ ends)
  ++   story 1300 "Srbr0x3" (know [isUe, emergencyRscByPei] ++ on remoteUesChange [reportHas "Remote UE ID" "the PEI of the remote UE"] ++ ends)
  ++   story 1400 "Srbr0x4" (know [isUe, userPlaneSecurity, prukId64] ++ on remoteUesChange [reportHas "HPLMN ID" "that of the remote UE"] ++ ends)
  ++   story 1500 "Srbr0x5" (know [isUe, ipv4WithUdp] ++ on remoteUesChange [reportHas "UDP port range" "the one of the remote UE in the NAT function of the relay"] ++ ends)
  ++   story 1600 "Srbr0x6" (know [isUe, ipv4WithTcp] ++ on remoteUesChange [reportHas "TCP port range" "the one of the remote UE in the NAT function of the relay"] ++ ends)
  ++   story 2000 "Srbr1x0" (know [isNetwork, smMessageIs remoteReportName] ++ lack [releasingItNw, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs slaCompleteName] ++ on getsUeSm [sendsSmMessage remoteResponseName, setsSm "PTI of the REMOTE UE REPORT RESPONSE" "that of the REMOTE UE REPORT"] ++ ends)
  ++   story 2100 "Srbr1x1" (know [isNetwork, smMessageIs remoteReportName, dnEapOutcome] ++ lack [releasingItNw, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs slaCompleteName] ++ on getsUeSm [setsSm "EAP message IE of the REMOTE UE REPORT RESPONSE" "the EAP-success or EAP-failure of the DN"] ++ ends)
  ++   story 3000 "Srbr2x0" (know [isUe, smMessageIs remoteResponseName] ++ lack [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs slaCommandName] ++ on getsNetworkSm [stops t3586, setsSm "procedure transaction state" "PROCEDURE TRANSACTION INACTIVE"] ++ ends)
  ++   story 4000 "Srbr3x0" (know [isUe] ++ lack [thirdExpiry] ++ on t3586Expires [resendsSm remoteReportName, starts t3586] ++ ends)
  ++   story 4100 "Srbr3x1" (know [isUe, thirdExpiry] ++ on t3586Expires [aborts remoteReportProc, smDeed "resources of the remote UE report released"] ++ ends)
  ++   story 5000 "Srbr4x0" (know [isUe, smMessageIs releaseCommandName, reportingIt] ++ lack [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName] ++ on getsNetworkSm [aborts remoteReportProc, continues nwReleaseProc] ++ ends)
  ++   story 6000 "Srbr5x0" (know [isUe, reportOverExisting] ++ lack [lastSendAfterExpiry] ++ on reportCut [resendsSm remoteReportName, starts t3586] ++ ends)
  ++   story 7000 "Srbr6x0" (know [isNetwork, smMessageIs remoteReportName, releasingItNw] ++ lack [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs slaCompleteName] ++ on getsUeSm [aborts remoteReportProc, continues nwReleaseProc] ++ ends)
  ++   story 8000 "Srbr7x0" (know [isNetwork, smMessageIs remoteReportName, sessionState stateInactive] ++ lack [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs slaCompleteName] ++ on getsUeSm [comesToAnswer smStatusName 43] ++ ends)

def sr2Subject : Subject where
  title := "5GSM: status, ePCO and remote UE report, part 2"
  members := [⟨buildsRemoteReport.watch⟩, ⟨answersRemoteReport.watch⟩, ⟨endsRemoteReport.watch⟩, ⟨repeatsRemoteReport.watch⟩, ⟨reportYieldsToRelease.watch⟩, ⟨mayResendAfterCut.watch⟩, ⟨smfReportYieldsToRelease.watch⟩, ⟨smfAnswersInactiveReport.watch⟩]
  scenario := sr2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
