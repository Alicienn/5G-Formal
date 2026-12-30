import FiveG.Nas.Session.Vocabulary

/-! The 5GSM status procedure, the exchange of extended protocol configuration options, and the 5G ProSe remote UE report (24.501 6.5, 6.6). -/
namespace FiveG.Nas

def ueTakesStatusCases : List StepCase :=
  [([smCauseIs 43], [], [aborts sessionProcedures, releasesLocally, stopsTheirTimers, setsSessionState stateInactive]),
   ([smCauseIs 47], [], [aborts ptiProcedures, stopsTheirTimers]),
   ([smCauseIs 81], [], [aborts ptiProcedures, stopsTheirTimers]),
   ([smCauseIs 97], [], [aborts ptiOrSessionProcedures, stopsTheirTimers])]

/-- A 5GSM STATUS with #43 makes the UE abort the 5GSM procedures of the PDU session ID, release the PDU session locally, stop their timers and put the session in PDU SESSION INACTIVE; with #47 or #81, abort those of the PTI and stop their timers; with #97, those of the PTI or of the PDU session ID. -/
abbrev ueTakesStatus : Rule (Step getsSmStatus) where
  sources := [⟨"24.501", "6.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueTakesStatusCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 43, true)], deed := aborts sessionProcedures, done := true }
  broken := { facts := [(smCauseIs 43, true)], deed := aborts sessionProcedures, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueTakesStatus.watch : Watch ueTakesStatus where read := fun es => onlyAbout (ueTakesStatusCases.flatMap (·.2.2)) (ueSteps getsSmStatus .whole es)

def ueQuietAtOtherStatusCases : List StepCase :=
  [([], [smCauseIs 43, smCauseIs 47, smCauseIs 81, smCauseIs 97], [radioVisibleChange])]

/-- With another cause, no state transition and nothing seen on the radio interface; local actions are free. -/
abbrev ueQuietAtOtherStatus : Rule (Step getsSmStatus) where
  sources := [⟨"24.501", "6.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueQuietAtOtherStatusCases
  demands x := x.done = false
  respected := { facts := [(smCauseIs 43, false), (smCauseIs 47, false), (smCauseIs 81, false), (smCauseIs 97, false)], deed := radioVisibleChange, done := false }
  broken := { facts := [(smCauseIs 43, false), (smCauseIs 47, false), (smCauseIs 81, false), (smCauseIs 97, false)], deed := radioVisibleChange, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueQuietAtOtherStatus.watch : Watch ueQuietAtOtherStatus where read := fun es => onlyAbout (ueQuietAtOtherStatusCases.flatMap (·.2.2)) (ueSteps getsSmStatus .whole es)

def smfTakesStatusCases : List StepCase :=
  [([smCauseIs 43], [], [aborts ptiOrSessionProcedures, stopsTheirTimers, releasesLocally]),
   ([smCauseIs 47], [], [aborts ptiProcedures, stopsTheirTimers]),
   ([smCauseIs 47, ptiOfEstablishmentAccept], [], [smDeed "local release of the PDU session of the PDU SESSION ESTABLISHMENT ACCEPT"]),
   ([smCauseIs 81], [], [aborts ptiProcedures, stopsTheirTimers]),
   ([smCauseIs 96], [], [aborts ptiOrSessionProcedures, stopsTheirTimers]),
   ([smCauseIs 97], [], [aborts ptiOrSessionProcedures, stopsTheirTimers])]

/-- A 5GSM STATUS with #43 makes the SMF abort the 5GSM procedures of the PTI or PDU session ID, stop their timers and release the PDU session locally; with #47, abort those of the PTI and stop their timers, and release locally the PDU session of a PDU SESSION ESTABLISHMENT ACCEPT of this PTI; with #81, those of the PTI; with #96 or #97, those of the PTI or PDU session ID. Other causes are left to the implementation. -/
abbrev smfTakesStatus : Rule (Step getsSmStatus) where
  sources := [⟨"24.501", "6.5.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfTakesStatusCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 43, true)], deed := aborts ptiOrSessionProcedures, done := true }
  broken := { facts := [(smCauseIs 43, true)], deed := aborts ptiOrSessionProcedures, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfTakesStatus.watch : Watch smfTakesStatus where read := fun es => onlyAbout (smfTakesStatusCases.flatMap (·.2.2)) (networkSteps getsSmStatus .whole es)

def pcoInEpcoCases : List StepCase :=
  [([], [], [setsSm "protocol configuration options" "in the Extended protocol configuration options IE"])]

/-- The UE and the SMF give protocol configuration options in 5GSM procedures in the Extended protocol configuration options IE. -/
abbrev pcoInEpco : Rule (Step givesPco) where
  sources := [⟨"24.501", "6.6.1"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase pcoInEpcoCases
  demands x := x.done = true
  respected := { facts := [], deed := setsSm "protocol configuration options" "in the Extended protocol configuration options IE", done := true }
  broken := { facts := [], deed := setsSm "protocol configuration options" "in the Extended protocol configuration options IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcoInEpco.watch : Watch pcoInEpco where read := fun es => onlyAbout (pcoInEpcoCases.flatMap (·.2.2)) (ueSteps givesPco .whole es ++ networkSteps givesPco .whole es)

def noReportWhileHeldCases : List StepCase :=
  [([runsT t3396], [], [initiates remoteReportProc]),
   ([runsT t3584], [], [initiates remoteReportProc]),
   ([runsT t3585], [], [initiates remoteReportProc])]

/-- While T3396, T3584 or T3585 runs, the UE starts no remote UE report. -/
abbrev noReportWhileHeld : Rule (Step remoteUesChange) where
  sources := [⟨"24.501", "6.6.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noReportWhileHeldCases
  demands x := x.done = false
  respected := { facts := [(runsT t3396, true)], deed := initiates remoteReportProc, done := false }
  broken := { facts := [(runsT t3396, true)], deed := initiates remoteReportProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noReportWhileHeld.watch : Watch noReportWhileHeld where read := fun es => onlyAbout (noReportWhileHeldCases.flatMap (·.2.2)) (ueSteps remoteUesChange .whole es)

def buildsRemoteReportCases : List StepCase :=
  [([], [], [reportHas "Remote UE context connected or disconnected" "the identities of the remote UEs connected or disconnected", reportHas "PDU session ID" "that of the PDU session of the remote UEs", reportHas "PTI" "a PTI not in use, allocated", transportsSm remoteReportName, starts t3586]),
   ([userPlaneSecurity], [], [reportHas "Remote UE ID" "the UP-PRUK ID of the remote UE"]),
   ([controlPlaneSecurity], [], [reportHas "Remote UE ID" "the CP-PRUK ID of the remote UE"]),
   ([emergencyRscByPei], [], [reportHas "Remote UE ID" "the PEI of the remote UE"]),
   ([userPlaneSecurity, prukId64], [], [reportHas "HPLMN ID" "that of the remote UE"]),
   ([ipv4WithUdp], [], [reportHas "UDP port range" "the one of the remote UE in the NAT function of the relay"]),
   ([ipv4WithTcp], [], [reportHas "TCP port range" "the one of the remote UE in the NAT function of the relay"])]

/-- The REMOTE UE REPORT gives the identities of the remote UEs newly connected, or disconnected, in the Remote UE context connected or disconnected IE, the PDU session of these remote UEs, and a PTI not in use; the Remote UE ID is the UP-PRUK ID or CP-PRUK ID as the security runs over the user or control plane, or the PEI for an emergency RSC with a remote UE known by a PEI; a UP-PRUK ID of 64 bits comes with the HPLMN ID of the remote UE; an IPv4 address given with UDP, or TCP, comes with the port range of the NAT function. The UE transports it with the PDU session ID by the NAS transport of 5.4.5 and starts T3586. -/
abbrev buildsRemoteReport : Rule (Step remoteUesChange) where
  sources := [⟨"24.501", "6.6.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase buildsRemoteReportCases
  demands x := x.done = true
  respected := { facts := [], deed := reportHas "Remote UE context connected or disconnected" "the identities of the remote UEs connected or disconnected", done := true }
  broken := { facts := [], deed := reportHas "Remote UE context connected or disconnected" "the identities of the remote UEs connected or disconnected", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def buildsRemoteReport.watch : Watch buildsRemoteReport where read := fun es => onlyAbout (buildsRemoteReportCases.flatMap (·.2.2)) (ueSteps remoteUesChange .whole es)

def answersRemoteReportCases : List StepCase :=
  [([smMessageIs remoteReportName], [releasingItNw, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs slaCompleteName], [sendsSmMessage remoteResponseName, setsSm "PTI of the REMOTE UE REPORT RESPONSE" "that of the REMOTE UE REPORT"]),
   ([smMessageIs remoteReportName, dnEapOutcome], [releasingItNw, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs slaCompleteName], [setsSm "EAP message IE of the REMOTE UE REPORT RESPONSE" "the EAP-success or EAP-failure of the DN"])]

/-- The SMF answers a REMOTE UE REPORT with a REMOTE UE REPORT RESPONSE of the same PTI, with the EAP-success or EAP-failure that the DN gave for the remote UE, if any. -/
abbrev answersRemoteReport : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.6.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase answersRemoteReportCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs remoteReportName, true), (releasingItNw, false), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs slaCompleteName, false)], deed := sendsSmMessage remoteResponseName, done := true }
  broken := { facts := [(smMessageIs remoteReportName, true), (releasingItNw, false), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs slaCompleteName, false)], deed := sendsSmMessage remoteResponseName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersRemoteReport.watch : Watch answersRemoteReport where read := fun es => onlyAbout (answersRemoteReportCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

def endsRemoteReportCases : List StepCase :=
  [([smMessageIs remoteResponseName], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs slaCommandName], [stops t3586, setsSm "procedure transaction state" "PROCEDURE TRANSACTION INACTIVE"])]

/-- At the REMOTE UE REPORT RESPONSE the UE stops T3586 and enters PROCEDURE TRANSACTION INACTIVE. -/
abbrev endsRemoteReport : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.6.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase endsRemoteReportCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs remoteResponseName, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs releaseCommandName, false), (smMessageIs slaCommandName, false)], deed := stops t3586, done := true }
  broken := { facts := [(smMessageIs remoteResponseName, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs releaseCommandName, false), (smMessageIs slaCommandName, false)], deed := stops t3586, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsRemoteReport.watch : Watch endsRemoteReport where read := fun es => onlyAbout (endsRemoteReportCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def repeatsRemoteReportCases : List StepCase :=
  [([], [thirdExpiry], [resendsSm remoteReportName, starts t3586]),
   ([thirdExpiry], [], [aborts remoteReportProc, smDeed "resources of the remote UE report released"])]

/-- At the first and second expiry of T3586 the UE sends the REMOTE UE REPORT again and restarts T3586; at the third it aborts the procedure and frees its resources. -/
abbrev repeatsRemoteReport : Rule (Step t3586Expires) where
  sources := [⟨"24.501", "6.6.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase repeatsRemoteReportCases
  demands x := x.done = true
  respected := { facts := [(thirdExpiry, false)], deed := resendsSm remoteReportName, done := true }
  broken := { facts := [(thirdExpiry, false)], deed := resendsSm remoteReportName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatsRemoteReport.watch : Watch repeatsRemoteReport where read := fun es => onlyAbout (repeatsRemoteReportCases.flatMap (·.2.2)) (ueSteps t3586Expires .whole es)

def reportYieldsToReleaseCases : List StepCase :=
  [([smMessageIs releaseCommandName, reportingIt], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [aborts remoteReportProc, continues nwReleaseProc])]

/-- A PDU SESSION RELEASE COMMAND for the PDU session of the remote UE report under way aborts the report; the release goes on. -/
abbrev reportYieldsToRelease : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.6.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase reportYieldsToReleaseCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (reportingIt, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := aborts remoteReportProc, done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (reportingIt, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := aborts remoteReportProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportYieldsToRelease.watch : Watch reportYieldsToRelease where read := fun es => onlyAbout (reportYieldsToReleaseCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def mayResendAfterCutCases : List StepCase :=
  [([reportOverExisting], [lastSendAfterExpiry], [resendsSm remoteReportName, starts t3586])]

/-- If the report went first over an existing N1 NAS signalling connection and its last sending was not due to an expiry of T3586, the UE may send it again at once and restart T3586. -/
abbrev mayResendAfterCut : Rule (Step reportCut) where
  sources := [⟨"24.501", "6.6.2.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayResendAfterCutCases
  demands x := x.done = true
  respected := { facts := [(reportOverExisting, true), (lastSendAfterExpiry, false)], deed := resendsSm remoteReportName, done := true }
  broken := { facts := [(reportOverExisting, true), (lastSendAfterExpiry, false)], deed := resendsSm remoteReportName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayResendAfterCut.watch : Watch mayResendAfterCut where read := fun es => onlyAbout (mayResendAfterCutCases.flatMap (·.2.2)) (ueSteps reportCut .whole es)

def smfReportYieldsToReleaseCases : List StepCase :=
  [([smMessageIs remoteReportName, releasingItNw], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs slaCompleteName], [aborts remoteReportProc, continues nwReleaseProc])]

/-- A REMOTE UE REPORT for the PDU session that the SMF is releasing: the report is aborted, the release goes on. -/
abbrev smfReportYieldsToRelease : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.6.2.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfReportYieldsToReleaseCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs remoteReportName, true), (releasingItNw, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs slaCompleteName, false)], deed := aborts remoteReportProc, done := true }
  broken := { facts := [(smMessageIs remoteReportName, true), (releasingItNw, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs slaCompleteName, false)], deed := aborts remoteReportProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfReportYieldsToRelease.watch : Watch smfReportYieldsToRelease where read := fun es => onlyAbout (smfReportYieldsToReleaseCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

def smfAnswersInactiveReportCases : List StepCase :=
  [([smMessageIs remoteReportName, sessionState stateInactive], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs slaCompleteName], [comesToAnswer smStatusName 43])]

/-- A REMOTE UE REPORT for a PDU session in state PDU SESSION INACTIVE at the SMF is answered with a 5GSM STATUS of cause #43. -/
abbrev smfAnswersInactiveReport : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.6.2.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfAnswersInactiveReportCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs remoteReportName, true), (sessionState stateInactive, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs slaCompleteName, false)], deed := comesToAnswer smStatusName 43, done := true }
  broken := { facts := [(smMessageIs remoteReportName, true), (sessionState stateInactive, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs slaCompleteName, false)], deed := comesToAnswer smStatusName 43, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfAnswersInactiveReport.watch : Watch smfAnswersInactiveReport where read := fun es => onlyAbout (smfAnswersInactiveReportCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

end FiveG.Nas
