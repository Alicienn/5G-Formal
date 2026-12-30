import FiveG.Nas.Session.Vocabulary

/-! The rules of the UE-requested PDU session release: its start, its refusal, its abnormal cases (24.501 6.4.3). -/
namespace FiveG.Nas

def mayReleaseDespiteBackOffCases : List StepCase :=
  [([runsT t3396], [], [initiates ueReleaseProc]),
   ([runsT t3584], [], [initiates ueReleaseProc]),
   ([runsT t3585], [], [initiates ueReleaseProc])]

/-- The UE may start the UE-requested release while T3396, T3584 or T3585 runs. -/
abbrev mayReleaseDespiteBackOff : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.4.3.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayReleaseDespiteBackOffCases
  demands x := x.done = true
  respected := { facts := [(runsT t3396, true)], deed := initiates ueReleaseProc, done := true }
  broken := { facts := [(runsT t3396, true)], deed := initiates ueReleaseProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReleaseDespiteBackOff.watch : Watch mayReleaseDespiteBackOff where read := fun es => onlyAbout (mayReleaseDespiteBackOffCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def createsReleaseRequestCases : List StepCase :=
  [([], [], [smDeed "PDU SESSION RELEASE REQUEST created", smDeed "PTI value not in use allocated", relRequestHas "PTI" "the PTI allocated", transportsSm releaseRequestName, smDeed "PDU session ID transported with the request", starts t3582])]

/-- To start the release the UE builds a PDU SESSION RELEASE REQUEST with a PTI value that no procedure uses, sends it with the PDU session ID by the NAS transport of 5.4.5 and starts T3582. -/
abbrev createsReleaseRequest : Rule (Step (initiates ueReleaseProc)) where
  sources := [⟨"24.501", "6.4.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase createsReleaseRequestCases
  demands x := x.done = true
  respected := { facts := [], deed := smDeed "PDU SESSION RELEASE REQUEST created", done := true }
  broken := { facts := [], deed := smDeed "PDU SESSION RELEASE REQUEST created", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createsReleaseRequest.watch : Watch createsReleaseRequest where read := fun es => onlyAbout (createsReleaseRequestCases.flatMap (·.2.2)) (ueSteps (initiates ueReleaseProc) .whole es)

def mayGiveReleaseRequestCauseCases : List StepCase :=
  [([], [], [relRequestHas smCauseIe "the reason of the release"])]

/-- It may say why in the 5GSM cause. -/
abbrev mayGiveReleaseRequestCause : Rule (Step (initiates ueReleaseProc)) where
  sources := [⟨"24.501", "6.4.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGiveReleaseRequestCauseCases
  demands x := x.done = true
  respected := { facts := [], deed := relRequestHas smCauseIe "the reason of the release", done := true }
  broken := { facts := [], deed := relRequestHas smCauseIe "the reason of the release", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveReleaseRequestCause.watch : Watch mayGiveReleaseRequestCause where read := fun es => onlyAbout (mayGiveReleaseRequestCauseCases.flatMap (·.2.2)) (ueSteps (initiates ueReleaseProc) .whole es)

def releaseCauseForErrorsCases : List StepCase :=
  [([releasesForErrors], [], [relRequestHas smCauseIe "a 5GSM cause as 6.3.2.4 and 6.4.1.3 say"])]

/-- Releasing for errors in QoS operations or packet filters, or because a maximum number it supports is reached, it gives the 5GSM cause as 6.3.2.4 and 6.4.1.3 say. -/
abbrev releaseCauseForErrors : Rule (Step (initiates ueReleaseProc)) where
  sources := [⟨"24.501", "6.4.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releaseCauseForErrorsCases
  demands x := x.done = true
  respected := { facts := [(releasesForErrors, true)], deed := relRequestHas smCauseIe "a 5GSM cause as 6.3.2.4 and 6.4.1.3 say", done := true }
  broken := { facts := [(releasesForErrors, true)], deed := relRequestHas smCauseIe "a 5GSM cause as 6.3.2.4 and 6.4.1.3 say", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseCauseForErrors.watch : Watch releaseCauseForErrors where read := fun es => onlyAbout (releaseCauseForErrorsCases.flatMap (·.2.2)) (ueSteps (initiates ueReleaseProc) .whole es)

def rejectsUnacceptedReleaseCases : List StepCase :=
  [([smMessageIs releaseRequestName, refusesRelease], [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [smDeed "PDU SESSION RELEASE REJECT created", sendsSmMessage releaseRejectName])]

/-- An SMF that does not accept the release builds a PDU SESSION RELEASE REJECT and sends it. -/
abbrev rejectsUnacceptedRelease : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.4.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rejectsUnacceptedReleaseCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseRequestName, true), (refusesRelease, true), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := smDeed "PDU SESSION RELEASE REJECT created", done := true }
  broken := { facts := [(smMessageIs releaseRequestName, true), (refusesRelease, true), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := smDeed "PDU SESSION RELEASE REJECT created", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsUnacceptedRelease.watch : Watch rejectsUnacceptedRelease where read := fun es => onlyAbout (rejectsUnacceptedReleaseCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

def givesReleaseRejectCauseCases : List StepCase :=
  [([], [], [relRejectHas smCauseIe "the reason of the rejection"])]

/-- Its 5GSM cause says why. -/
abbrev givesReleaseRejectCause : Rule (Step buildsReleaseReject) where
  sources := [⟨"24.501", "6.4.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesReleaseRejectCauseCases
  demands x := x.done = true
  respected := { facts := [], deed := relRejectHas smCauseIe "the reason of the rejection", done := true }
  broken := { facts := [], deed := relRejectHas smCauseIe "the reason of the rejection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesReleaseRejectCause.watch : Watch givesReleaseRejectCause where read := fun es => onlyAbout (givesReleaseRejectCauseCases.flatMap (·.2.2)) (networkSteps buildsReleaseReject .whole es)

def endsAtReleaseRejectCases : List StepCase :=
  [([smMessageIs releaseRejectName], [smMessageIs modificationRejectName], [stops t3582, releasesPtiValue, releasesLocally]),
   ([smMessageIs releaseRejectName, mbsAssociated], [smMessageIs modificationRejectName], [leavesMulticast])]

/-- At a PDU SESSION RELEASE REJECT the UE stops T3582, releases its PTI and the PDU session locally, and leaves locally its multicast MBS sessions. -/
abbrev endsAtReleaseReject : Rule (Step getsOwnAnswer) where
  sources := [⟨"24.501", "6.4.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase endsAtReleaseRejectCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseRejectName, true), (smMessageIs modificationRejectName, false)], deed := stops t3582, done := true }
  broken := { facts := [(smMessageIs releaseRejectName, true), (smMessageIs modificationRejectName, false)], deed := stops t3582, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsAtReleaseReject.watch : Watch endsAtReleaseReject where read := fun es => onlyAbout (endsAtReleaseRejectCases.flatMap (·.2.2)) (ueSteps getsOwnAnswer .whole es)

def repeatsReleaseRequestCases : List StepCase :=
  [([], [fifthExpiry], [resendsSm releaseRequestName, smDeed "PDU session information of the first sending sent again", starts t3582]),
   ([fifthExpiry], [], [aborts ueReleaseProc, releasesPtiValue, releasesLocally, registersOverAccesses]),
   ([fifthExpiry, mbsAssociated], [], [leavesMulticast])]

/-- At the first four expiries of T3582 the UE sends the request again with the PDU session information of the first sending and restarts T3582; at the fifth it aborts, releases the PTI and the PDU session locally, leaves its multicast MBS sessions, and registers for mobility and periodic update with the PDU session status IE over each access with user-plane resources of an MA PDU session, or the access of a single access one. -/
abbrev repeatsReleaseRequest : Rule (Step t3582Expires) where
  sources := [⟨"24.501", "6.4.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase repeatsReleaseRequestCases
  demands x := x.done = true
  respected := { facts := [(fifthExpiry, false)], deed := resendsSm releaseRequestName, done := true }
  broken := { facts := [(fifthExpiry, false)], deed := resendsSm releaseRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def repeatsReleaseRequest.watch : Watch repeatsReleaseRequest where read := fun es => onlyAbout (repeatsReleaseRequestCases.flatMap (·.2.2)) (ueSteps t3582Expires .whole es)

def ignoresCommandDuringReleaseCases : List StepCase :=
  [([smMessageIs modificationCommandName, releasingIt], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [ignores theMessage, continues ueReleaseProc])]

/-- A PDU SESSION MODIFICATION COMMAND for the PDU session whose release the UE asked is ignored; the release goes on. -/
abbrev ignoresCommandDuringRelease : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.4.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ignoresCommandDuringReleaseCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (releasingIt, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := ignores theMessage, done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (releasingIt, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := ignores theMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresCommandDuringRelease.watch : Watch ignoresCommandDuringRelease where read := fun es => onlyAbout (ignoresCommandDuringReleaseCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def releaseCollisionAtUeCases : List StepCase :=
  [([smMessageIs releaseCommandName, releasingIt, noPtiGiven, maSession, withIe accessTypeIe, userPlaneOnBoth], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [continues ueReleaseProc, continues nwReleaseProc]),
   ([smMessageIs releaseCommandName, releasingIt, noPtiGiven, maSession, withIe accessTypeIe, userPlaneOnOtherOnly], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [continues ueReleaseProc, continues nwReleaseProc]),
   ([smMessageIs releaseCommandName, releasingIt, noPtiGiven], [maSession, sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [aborts ueReleaseProc, stops t3582, continues nwReleaseProc]),
   ([smMessageIs releaseCommandName, releasingIt, noPtiGiven, maSession], [withIe accessTypeIe, sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [aborts ueReleaseProc, stops t3582, continues nwReleaseProc]),
   ([smMessageIs releaseCommandName, releasingIt, noPtiGiven, maSession, withIe accessTypeIe, userPlaneOnNamedOnly], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [aborts ueReleaseProc, stops t3582, continues nwReleaseProc])]

/-- A PDU SESSION RELEASE COMMAND without procedure transaction identity for the PDU session whose release the UE asked: for an MA PDU session with user-plane resources on an access other than that of its Access type IE, both releases go on; otherwise the UE aborts its own, stops T3582, and the release of the network goes on. -/
abbrev releaseCollisionAtUe : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.4.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releaseCollisionAtUeCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (releasingIt, true), (noPtiGiven, true), (maSession, true), (withIe accessTypeIe, true), (userPlaneOnBoth, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := continues ueReleaseProc, done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (releasingIt, true), (noPtiGiven, true), (maSession, true), (withIe accessTypeIe, true), (userPlaneOnBoth, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := continues ueReleaseProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseCollisionAtUe.watch : Watch releaseCollisionAtUe where read := fun es => onlyAbout (releaseCollisionAtUeCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def abortsUnforwardedReleaseCases : List StepCase :=
  [([notForwardedBecause routingFailure, withReleaseRequestSent], [], [stops t3582, aborts ueReleaseProc, releasesPtiValue, releasesLocally, registersOverAccesses]),
   ([notForwardedBecause routingFailure, withReleaseRequestSent, mbsAssociated], [], [leavesMulticast]),
   ([notForwardedBecause locationRefusal, withReleaseRequestSent], [], [stops t3582, aborts ueReleaseProc, releasesLocally]),
   ([notForwardedBecause unexpectedCause, withReleaseRequestSent], [], [stops t3582, aborts ueReleaseProc, releasesLocally])]

/-- When 5GMM returns the release request as not forwarded for a routing failure, the UE stops T3582, aborts, releases the PTI and the PDU session locally, leaves its multicast MBS sessions and registers with the PDU session status IE as at the fifth expiry; for a PLMN not allowed where a UE of satellite access is, or an unexpected cause, it stops T3582, aborts and releases the PDU session locally. -/
abbrev abortsUnforwardedRelease : Rule (Step getsSmNotForwarded) where
  sources := [⟨"24.501", "6.4.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase abortsUnforwardedReleaseCases
  demands x := x.done = true
  respected := { facts := [(notForwardedBecause routingFailure, true), (withReleaseRequestSent, true)], deed := stops t3582, done := true }
  broken := { facts := [(notForwardedBecause routingFailure, true), (withReleaseRequestSent, true)], deed := stops t3582, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsUnforwardedRelease.watch : Watch abortsUnforwardedRelease where read := fun es => onlyAbout (abortsUnforwardedReleaseCases.flatMap (·.2.2)) (ueSteps getsSmNotForwarded .whole es)

def restrictedReleaseOptionsCases : List StepCase :=
  [([], [], [delaysRelease, releasesPtiValue, releasesLocally, statusInNextRegistration])]

/-- When service area restrictions hold back the release signalling, the UE may wait until they no longer do, or may release the PTI and the PDU session locally and give the PDU session status IE in the next registration. -/
abbrev restrictedReleaseOptions : Rule (Step restrictedRelease) where
  sources := [⟨"24.501", "6.4.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase restrictedReleaseOptionsCases
  demands x := x.done = true
  respected := { facts := [], deed := delaysRelease, done := true }
  broken := { facts := [], deed := delaysRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictedReleaseOptions.watch : Watch restrictedReleaseOptions where read := fun es => onlyAbout (restrictedReleaseOptionsCases.flatMap (·.2.2)) (ueSteps restrictedRelease .whole es)

def leavesMbsAfterRestrictedReleaseCases : List StepCase :=
  [([releasedWhileRestricted, mbsAssociated], [], [leavesMulticast])]

/-- If it releases the PDU session locally then, it leaves locally its multicast MBS sessions. -/
abbrev leavesMbsAfterRestrictedRelease : Rule (Step releasesLocally) where
  sources := [⟨"24.501", "6.4.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesMbsAfterRestrictedReleaseCases
  demands x := x.done = true
  respected := { facts := [(releasedWhileRestricted, true), (mbsAssociated, true)], deed := leavesMulticast, done := true }
  broken := { facts := [(releasedWhileRestricted, true), (mbsAssociated, true)], deed := leavesMulticast, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesMbsAfterRestrictedRelease.watch : Watch leavesMbsAfterRestrictedRelease where read := fun es => onlyAbout (leavesMbsAfterRestrictedReleaseCases.flatMap (·.2.2)) (ueSteps releasesLocally .whole es)

def mayResendReleaseAfterCutCases : List StepCase :=
  [([releasingIt, requestOverExisting], [lastRequestAfterExpiry], [resendsSm releaseRequestName, stops t3582, starts t3582])]

/-- When the N1 NAS signalling connection is released during the release, which began over an existing connection and whose last sending was not due to an expiry of T3582, the UE may send the request again at once and restart T3582. -/
abbrev mayResendReleaseAfterCut : Rule (Step requestCut) where
  sources := [⟨"24.501", "6.4.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayResendReleaseAfterCutCases
  demands x := x.done = true
  respected := { facts := [(releasingIt, true), (requestOverExisting, true), (lastRequestAfterExpiry, false)], deed := resendsSm releaseRequestName, done := true }
  broken := { facts := [(releasingIt, true), (requestOverExisting, true), (lastRequestAfterExpiry, false)], deed := resendsSm releaseRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayResendReleaseAfterCut.watch : Watch mayResendReleaseAfterCut where read := fun es => onlyAbout (mayResendReleaseAfterCutCases.flatMap (·.2.2)) (ueSteps requestCut .whole es)

def answersInactiveReleaseCases : List StepCase :=
  [([smMessageIs releaseRequestName, sessionState stateInactive], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [comesToAnswer releaseRejectName 43])]

/-- A release request for a PDU session in PDU SESSION INACTIVE at the SMF gets a PDU SESSION RELEASE REJECT with #43. -/
abbrev answersInactiveRelease : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.4.3.6"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase answersInactiveReleaseCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseRequestName, true), (sessionState stateInactive, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := comesToAnswer releaseRejectName 43, done := true }
  broken := { facts := [(smMessageIs releaseRequestName, true), (sessionState stateInactive, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := comesToAnswer releaseRejectName 43, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersInactiveRelease.watch : Watch answersInactiveRelease where read := fun es => onlyAbout (answersInactiveReleaseCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

end FiveG.Nas
