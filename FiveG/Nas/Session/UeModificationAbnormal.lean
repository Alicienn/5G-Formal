import FiveG.Nas.Session.Vocabulary

/-! The rules of the abnormal cases of the UE-requested PDU session modification, in the UE and at the SMF (24.501 6.4.2.5, 6.4.2.6). -/
namespace FiveG.Nas

def repeatsModificationRequestCases : List StepCase :=
  [([], [fifthExpiry], [resendsSm modificationRequestName, smDeed "PDU session information of the first sending sent again", starts t3581]),
   ([fifthExpiry], [], [aborts ueModificationProc, releasesPtiValue])]

/-- At the first four expiries of T3581 the UE sends the request again with the PDU session information of the first sending and restarts T3581; at the fifth it aborts the procedure and releases the PTI. -/
abbrev repeatsModificationRequest : Rule (Step t3581Expires) where
  sources := [⟨"24.501", "6.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase repeatsModificationRequestCases
  demands x := x.done = true
  respected := { facts := [(fifthExpiry, false)], deed := resendsSm modificationRequestName, done := true }
  broken := { facts := [(fifthExpiry, false)], deed := resendsSm modificationRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatsModificationRequest.watch : Watch repeatsModificationRequest where read := fun es => onlyAbout (repeatsModificationRequestCases.flatMap (·.2.2)) (ueSteps t3581Expires .whole es)

def localReleaseAt43Cases : List StepCase :=
  [([smMessageIs modificationRejectName, smCauseIs 43], [smMessageIs releaseRejectName], [releasesLocally, stops t3581])]

/-- A PDU SESSION MODIFICATION REJECT with #43 makes the UE release the PDU session locally and stop T3581. -/
abbrev localReleaseAt43 : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase localReleaseAt43Cases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 43, true), (smMessageIs releaseRejectName, false)], deed := releasesLocally, done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 43, true), (smMessageIs releaseRejectName, false)], deed := releasesLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localReleaseAt43.watch : Watch localReleaseAt43 where read := fun es => onlyAbout (localReleaseAt43Cases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def releaseCommandWinsOverModificationCases : List StepCase :=
  [([smMessageIs releaseCommandName, modifyingOwnIt], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [aborts ueModificationProc, continues nwReleaseProc])]

/-- A PDU SESSION RELEASE COMMAND for the PDU session whose modification the UE asked aborts this modification; the release goes on. -/
abbrev releaseCommandWinsOverModification : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releaseCommandWinsOverModificationCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (modifyingOwnIt, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := aborts ueModificationProc, done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (modifyingOwnIt, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := aborts ueModificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseCommandWinsOverModification.watch : Watch releaseCommandWinsOverModification where read := fun es => onlyAbout (releaseCommandWinsOverModificationCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def ignoresRqiAfterRevocationCases : List StepCase :=
  [([ipOrEthernet, rqosRevoked], [], [ignoresRqi, handlesPacket])]

/-- In an IP or Ethernet PDU session whose reflective QoS the UE revoked, the RQI of a DL user data packet is ignored and the packet handled. -/
abbrev ignoresRqiAfterRevocation : Rule (Step getsRqiPacket) where
  sources := [⟨"24.501", "6.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ignoresRqiAfterRevocationCases
  demands x := x.done = true
  respected := { facts := [(ipOrEthernet, true), (rqosRevoked, true)], deed := ignoresRqi, done := true }
  broken := { facts := [(ipOrEthernet, true), (rqosRevoked, true)], deed := ignoresRqi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresRqiAfterRevocation.watch : Watch ignoresRqiAfterRevocation where read := fun es => onlyAbout (ignoresRqiAfterRevocationCases.flatMap (·.2.2)) (ueSteps getsRqiPacket .whole es)

def abortsUnforwardedModificationCases : List StepCase :=
  [([notForwardedBecause areaRestriction, withModificationRequestSent], [], [aborts ueModificationProc, stops t3581]),
   ([notForwardedBecause routingFailure, withModificationRequestSent], [], [aborts ueModificationProc, stops t3581]),
   ([notForwardedBecause locationRefusal, withModificationRequestSent], [], [aborts ueModificationProc, stops t3581]),
   ([notForwardedBecause unexpectedCause, withModificationRequestSent], [], [aborts ueModificationProc, stops t3581])]

/-- When 5GMM returns the request as not forwarded for service area restrictions, a routing failure, a PLMN not allowed where a UE of satellite access is, or an unexpected cause, the UE aborts the procedure and stops T3581. -/
abbrev abortsUnforwardedModification : Rule (Step getsSmNotForwarded) where
  sources := [⟨"24.501", "6.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase abortsUnforwardedModificationCases
  demands x := x.done = true
  respected := { facts := [(notForwardedBecause areaRestriction, true), (withModificationRequestSent, true)], deed := aborts ueModificationProc, done := true }
  broken := { facts := [(notForwardedBecause areaRestriction, true), (withModificationRequestSent, true)], deed := aborts ueModificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsUnforwardedModification.watch : Watch abortsUnforwardedModification where read := fun es => onlyAbout (abortsUnforwardedModificationCases.flatMap (·.2.2)) (ueSteps getsSmNotForwarded .whole es)

def mayResendModificationAfterCutCases : List StepCase :=
  [([modifyingOwnIt, requestOverExisting], [lastRequestAfterExpiry], [resendsSm modificationRequestName, stops t3581, starts t3581])]

/-- When the N1 NAS signalling connection is released during the modification, which began over an existing connection and whose last sending was not due to an expiry of T3581, the UE may send the request again at once and restart T3581. -/
abbrev mayResendModificationAfterCut : Rule (Step requestCut) where
  sources := [⟨"24.501", "6.4.2.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayResendModificationAfterCutCases
  demands x := x.done = true
  respected := { facts := [(modifyingOwnIt, true), (requestOverExisting, true), (lastRequestAfterExpiry, false)], deed := resendsSm modificationRequestName, done := true }
  broken := { facts := [(modifyingOwnIt, true), (requestOverExisting, true), (lastRequestAfterExpiry, false)], deed := resendsSm modificationRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayResendModificationAfterCut.watch : Watch mayResendModificationAfterCut where read := fun es => onlyAbout (mayResendModificationAfterCutCases.flatMap (·.2.2)) (ueSteps requestCut .whole es)

def noImmediateResendOtherwiseCases : List StepCase :=
  [([modifyingOwnIt], [requestOverExisting], [resendsSm modificationRequestName]),
   ([modifyingOwnIt, lastRequestAfterExpiry], [], [resendsSm modificationRequestName]),
   ([releasingIt], [requestOverExisting], [resendsSm releaseRequestName]),
   ([releasingIt, lastRequestAfterExpiry], [], [resendsSm releaseRequestName])]

/-- Not at once when the procedure began without an existing connection, or the last sending came from an expiry of the timer; for the modification and for the release alike. -/
abbrev noImmediateResendOtherwise : Rule (Step requestCut) where
  sources := [⟨"24.501", "6.4.2.5"⟩, ⟨"24.501", "6.4.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noImmediateResendOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(modifyingOwnIt, true), (requestOverExisting, false)], deed := resendsSm modificationRequestName, done := false }
  broken := { facts := [(modifyingOwnIt, true), (requestOverExisting, false)], deed := resendsSm modificationRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noImmediateResendOtherwise.watch : Watch noImmediateResendOtherwise where read := fun es => onlyAbout (noImmediateResendOtherwiseCases.flatMap (·.2.2)) (ueSteps requestCut .whole es)

def stopsTimerAt31Cases : List StepCase :=
  [([smMessageIs modificationRejectName, smCauseIs 31, askedRuleDeletion], [smMessageIs releaseRejectName], [stops t3581])]

/-- A reject with #31 of a modification that asked to delete non-default QoS rules stops T3581. -/
abbrev stopsTimerAt31 : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase stopsTimerAt31Cases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 31, true), (askedRuleDeletion, true), (smMessageIs releaseRejectName, false)], deed := stops t3581, done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 31, true), (askedRuleDeletion, true), (smMessageIs releaseRejectName, false)], deed := stops t3581, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsTimerAt31.watch : Watch stopsTimerAt31 where read := fun es => onlyAbout (stopsTimerAt31Cases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def mayReleaseAt31Cases : List StepCase :=
  [([smMessageIs modificationRejectName, smCauseIs 31, askedRuleDeletion], [smMessageIs releaseRejectName], [releasesLocally, initiates ueReleaseProc])]

/-- As an implementation option the UE then releases the PDU session locally, or starts the UE-requested release of it. -/
abbrev mayReleaseAt31 : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.2.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayReleaseAt31Cases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 31, true), (askedRuleDeletion, true), (smMessageIs releaseRejectName, false)], deed := releasesLocally, done := true }
  broken := { facts := [(smMessageIs modificationRejectName, true), (smCauseIs 31, true), (askedRuleDeletion, true), (smMessageIs releaseRejectName, false)], deed := releasesLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReleaseAt31.watch : Watch mayReleaseAt31 where read := fun es => onlyAbout (mayReleaseAt31Cases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def registersAfterLocalReleaseAt31Cases : List StepCase :=
  [([rejectedAt31AfterDeletion], [], [registersWithSessionStatus])]

/-- After that local release the UE performs the registration for mobility and periodic registration update with the PDU session status IE. -/
abbrev registersAfterLocalReleaseAt31 : Rule (Step releasesLocally) where
  sources := [⟨"24.501", "6.4.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase registersAfterLocalReleaseAt31Cases
  demands x := x.done = true
  respected := { facts := [(rejectedAt31AfterDeletion, true)], deed := registersWithSessionStatus, done := true }
  broken := { facts := [(rejectedAt31AfterDeletion, true)], deed := registersWithSessionStatus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersAfterLocalReleaseAt31.watch : Watch registersAfterLocalReleaseAt31 where read := fun es => onlyAbout (registersAfterLocalReleaseAt31Cases.flatMap (·.2.2)) (ueSteps releasesLocally .whole es)

def rejectsEmergencyModificationCases : List StepCase :=
  [([smMessageIs modificationRequestName, emergencySession], [withIe smCauseIe, forCapabilityIndication, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [rejectsModificationWith 31]),
   ([smMessageIs modificationRequestName, emergencySession, withIe smCauseIe], [requestCauseAllowed, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [rejectsModificationWith 31])]

/-- For an emergency PDU session the SMF rejects with #31 a request without 5GSM cause that is not for item e) of 6.4.2.1, and one whose cause is none of #41, #42, #44, #45, #83, #84 and #85. -/
abbrev rejectsEmergencyModification : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.4.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectsEmergencyModificationCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRequestName, true), (emergencySession, true), (withIe smCauseIe, false), (forCapabilityIndication, false), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := rejectsModificationWith 31, done := true }
  broken := { facts := [(smMessageIs modificationRequestName, true), (emergencySession, true), (withIe smCauseIe, false), (forCapabilityIndication, false), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := rejectsModificationWith 31, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsEmergencyModification.watch : Watch rejectsEmergencyModification where read := fun es => onlyAbout (rejectsEmergencyModificationCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

def answersInactiveModificationCases : List StepCase :=
  [([smMessageIs modificationRequestName, sessionState stateInactive], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [rejectsModificationWith 43])]

/-- A request for a PDU session in PDU SESSION INACTIVE at the SMF gets a reject with #43. -/
abbrev answersInactiveModification : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.4.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase answersInactiveModificationCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRequestName, true), (sessionState stateInactive, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := rejectsModificationWith 43, done := true }
  broken := { facts := [(smMessageIs modificationRequestName, true), (sessionState stateInactive, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := rejectsModificationWith 43, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersInactiveModification.watch : Watch answersInactiveModification where read := fun es => onlyAbout (answersInactiveModificationCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

def rejectsExemptedModificationCases : List StepCase :=
  [([smMessageIs modificationRequestName, exemptedFrom "DNN based congestion activated in the AMF"], [givesDataOffStatusIe, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [rejectsModificationWith 26]),
   ([smMessageIs modificationRequestName, exemptedFrom "S-NSSAI and DNN based congestion activated in the AMF"], [givesDataOffStatusIe, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [rejectsModificationWith 67]),
   ([smMessageIs modificationRequestName, exemptedFrom "S-NSSAI only based congestion activated in the AMF"], [givesDataOffStatusIe, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [rejectsModificationWith 69])]

/-- Told by the AMF that the message was exempted from its DNN based congestion control, the SMF rejects with #26 a request that gives no 3GPP PS data off UE status; from its S-NSSAI and DNN based one, with #67; from its S-NSSAI only based one, with #69. -/
abbrev rejectsExemptedModification : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.4.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectsExemptedModificationCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRequestName, true), (exemptedFrom "DNN based congestion activated in the AMF", true), (givesDataOffStatusIe, false), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := rejectsModificationWith 26, done := true }
  broken := { facts := [(smMessageIs modificationRequestName, true), (exemptedFrom "DNN based congestion activated in the AMF", true), (givesDataOffStatusIe, false), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := rejectsModificationWith 26, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsExemptedModification.watch : Watch rejectsExemptedModification where read := fun es => onlyAbout (rejectsExemptedModificationCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

def rejectsAfterUnforwardedCommandCases : List StepCase :=
  [([triggeredByUe], [dueToHandover], [sendsSmMessage modificationRejectName])]

/-- When the command that answers a UE-requested modification was not forwarded for another reason than a handover, the SMF rejects the modification with a cause of its choice. -/
abbrev rejectsAfterUnforwardedCommand : Rule (Step commandNotForwarded) where
  sources := [⟨"24.501", "6.4.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectsAfterUnforwardedCommandCases
  demands x := x.done = true
  respected := { facts := [(triggeredByUe, true), (dueToHandover, false)], deed := sendsSmMessage modificationRejectName, done := true }
  broken := { facts := [(triggeredByUe, true), (dueToHandover, false)], deed := sendsSmMessage modificationRejectName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsAfterUnforwardedCommand.watch : Watch rejectsAfterUnforwardedCommand where read := fun es => onlyAbout (rejectsAfterUnforwardedCommandCases.flatMap (·.2.2)) (networkSteps commandNotForwarded .whole es)

def rejectsMaWithoutSteeringCases : List StepCase :=
  [([smMessageIs modificationRequestName, forMaModification, noSteeringIndicated], [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [rejectsModificationWith 95])]

/-- A request for an MA PDU session whose 5GSM capability indicates no steering functionality nor steering mode is rejected with #95. -/
abbrev rejectsMaWithoutSteering : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.4.2.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectsMaWithoutSteeringCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRequestName, true), (forMaModification, true), (noSteeringIndicated, true), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := rejectsModificationWith 95, done := true }
  broken := { facts := [(smMessageIs modificationRequestName, true), (forMaModification, true), (noSteeringIndicated, true), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := rejectsModificationWith 95, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsMaWithoutSteering.watch : Watch rejectsMaWithoutSteering where read := fun es => onlyAbout (rejectsMaWithoutSteeringCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

end FiveG.Nas
