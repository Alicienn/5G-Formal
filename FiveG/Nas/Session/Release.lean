import FiveG.Nas.Session.Vocabulary

/-! The network-requested PDU session release: the PDU SESSION RELEASE COMMAND, what the UE does with it, what the SMF does at its end and in the abnormal cases (24.501 6.3.3). -/
namespace FiveG.Nas

def givesReleaseCauseCases : List StepCase :=
  [([], [], [releaseHas smCauseIe "the reason of the release"])]

/-- The 5GSM cause of the command says why the PDU session is released; usually #8, #26, #29, #36, #38, #39, #46, #67 or #69. -/
abbrev givesReleaseCause : Rule (Step buildsReleaseCommand) where
  sources := [⟨"24.501", "6.3.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesReleaseCauseCases
  demands x := x.done = true
  respected := { facts := [], deed := releaseHas smCauseIe "the reason of the release", done := true }
  broken := { facts := [], deed := releaseHas smCauseIe "the reason of the release", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesReleaseCause.watch : Watch givesReleaseCause where read := fun es => onlyAbout (givesReleaseCauseCases.flatMap (·.2.2)) (networkSteps buildsReleaseCommand .whole es)

def asksReactivationAtReleaseCases : List StepCase :=
  [([sscMode 2, relocatesSsc2], [], [releaseHas smCauseIe "#39"]),
   ([sscMode 1, sliceToReplace], [], [releaseHas smCauseIe "#39", releaseHas alternativeIe ""]),
   ([sscMode 2, sliceToReplace], [], [releaseHas smCauseIe "#39", releaseHas alternativeIe ""]),
   ([sscMode 1, reestablishesOnReplaced], [], [releaseHas smCauseIe "#39", releaseHas alternativeIe "the replaced S-NSSAI"]),
   ([sscMode 2, reestablishesOnReplaced], [], [releaseHas smCauseIe "#39", releaseHas alternativeIe "the replaced S-NSSAI"])]

/-- Cause #39 when the SMF relocates the anchor of an SSC mode 2 PDU session with different PDU sessions; for SSC mode 1 or 2, #39 with the Alternative S-NSSAI IE when the S-NSSAI or mapped S-NSSAI is to be replaced, and #39 with the replaced S-NSSAI in this IE when the session is to be made again on it. -/
abbrev asksReactivationAtRelease : Rule (Step buildsReleaseCommand) where
  sources := [⟨"24.501", "6.3.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase asksReactivationAtReleaseCases
  demands x := x.done = true
  respected := { facts := [(sscMode 2, true), (relocatesSsc2, true)], deed := releaseHas smCauseIe "#39", done := true }
  broken := { facts := [(sscMode 2, true), (relocatesSsc2, true)], deed := releaseHas smCauseIe "#39", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksReactivationAtRelease.watch : Watch asksReactivationAtRelease where read := fun es => onlyAbout (asksReactivationAtReleaseCases.flatMap (·.2.2)) (networkSteps buildsReleaseCommand .whole es)

def noAccessTypeForRequestCases : List StepCase :=
  [([forReleaseRequest], [], [releaseHas accessTypeIe ""])]

/-- A release that answers a UE-requested release has no Access type IE. -/
abbrev noAccessTypeForRequest : Rule (Step buildsReleaseCommand) where
  sources := [⟨"24.501", "6.3.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noAccessTypeForRequestCases
  demands x := x.done = false
  respected := { facts := [(forReleaseRequest, true)], deed := releaseHas accessTypeIe "", done := false }
  broken := { facts := [(forReleaseRequest, true)], deed := releaseHas accessTypeIe "", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAccessTypeForRequest.watch : Watch noAccessTypeForRequest where read := fun es => onlyAbout (noAccessTypeForRequestCases.flatMap (·.2.2)) (networkSteps buildsReleaseCommand .whole es)

def removesFromMbsAtReleaseCases : List StepCase :=
  [([mbsAssociated], [releaseWithAccessType], [smDeed "UE removed from the multicast MBS sessions of the PDU session"]),
   ([mbsAssociated, releaseOver3gpp], [], [smDeed "UE removed from the multicast MBS sessions of the PDU session"])]

/-- A PDU session with multicast MBS sessions released without Access type IE, or with one saying 3GPP access: the SMF holds the UE removed from these sessions. -/
abbrev removesFromMbsAtRelease : Rule (Step buildsReleaseCommand) where
  sources := [⟨"24.501", "6.3.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase removesFromMbsAtReleaseCases
  demands x := x.done = true
  respected := { facts := [(mbsAssociated, true), (releaseWithAccessType, false)], deed := smDeed "UE removed from the multicast MBS sessions of the PDU session", done := true }
  broken := { facts := [(mbsAssociated, true), (releaseWithAccessType, false)], deed := smDeed "UE removed from the multicast MBS sessions of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removesFromMbsAtRelease.watch : Watch removesFromMbsAtRelease where read := fun es => onlyAbout (removesFromMbsAtReleaseCases.flatMap (·.2.2)) (networkSteps buildsReleaseCommand .whole es)

def mayReactivateAfterCiotMoveCases : List StepCase :=
  [([ciotModeMoved], [], [releaseHas smCauseIe "#39"])]

/-- Releasing after a move between NB and WB tracking areas, or for a PDU session no longer only for control plane CIoT, the SMF picks #39 or another cause. -/
abbrev mayReactivateAfterCiotMove : Rule (Step buildsReleaseCommand) where
  sources := [⟨"24.501", "6.3.3.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayReactivateAfterCiotMoveCases
  demands x := x.done = true
  respected := { facts := [(ciotModeMoved, true)], deed := releaseHas smCauseIe "#39", done := true }
  broken := { facts := [(ciotModeMoved, true)], deed := releaseHas smCauseIe "#39", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReactivateAfterCiotMove.watch : Watch mayReactivateAfterCiotMove where read := fun es => onlyAbout (mayReactivateAfterCiotMoveCases.flatMap (·.2.2)) (networkSteps buildsReleaseCommand .whole es)

def ladnReleaseCauseCases : List StepCase :=
  [([outOfLadnRelease], [], [releaseHas smCauseIe "#46"])]

/-- Releasing because the UE is out of the LADN service area, the SMF gives #46. -/
abbrev ladnReleaseCause : Rule (Step buildsReleaseCommand) where
  sources := [⟨"24.501", "6.3.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase ladnReleaseCauseCases
  demands x := x.done = true
  respected := { facts := [(outOfLadnRelease, true)], deed := releaseHas smCauseIe "#46", done := true }
  broken := { facts := [(outOfLadnRelease, true)], deed := releaseHas smCauseIe "#46", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ladnReleaseCause.watch : Watch ladnReleaseCause where read := fun es => onlyAbout (ladnReleaseCauseCases.flatMap (·.2.2)) (networkSteps buildsReleaseCommand .whole es)

def mayGiveReleaseBackOffCases : List StepCase :=
  [([releaseCauseIs 26], [priorityOrEmergency, releaseCauseIs 29], [releaseHas backOffValue ""]),
   ([releaseCauseIs 67], [priorityOrEmergency, releaseCauseIs 29], [releaseHas backOffValue ""]),
   ([releaseCauseIs 69], [priorityOrEmergency, releaseCauseIs 29], [releaseHas backOffValue ""])]

/-- With #26, #67 or #69 the SMF may give a back-off timer value. -/
abbrev mayGiveReleaseBackOff : Rule (Step buildsReleaseCommand) where
  sources := [⟨"24.501", "6.3.3.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveReleaseBackOffCases
  demands x := x.done = true
  respected := { facts := [(releaseCauseIs 26, true), (priorityOrEmergency, false), (releaseCauseIs 29, false)], deed := releaseHas backOffValue "", done := true }
  broken := { facts := [(releaseCauseIs 26, true), (priorityOrEmergency, false), (releaseCauseIs 29, false)], deed := releaseHas backOffValue "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveReleaseBackOff.watch : Watch mayGiveReleaseBackOff where read := fun es => onlyAbout (mayGiveReleaseBackOffCases.flatMap (·.2.2)) (networkSteps buildsReleaseCommand .whole es)

def noReleaseBackOffForPriorityCases : List StepCase :=
  [([releaseCauseIs 26, priorityOrEmergency], [releaseCauseIs 29], [releaseHas backOffValue ""]),
   ([releaseCauseIs 67, priorityOrEmergency], [releaseCauseIs 29], [releaseHas backOffValue ""]),
   ([releaseCauseIs 69, priorityOrEmergency], [releaseCauseIs 29], [releaseHas backOffValue ""])]

/-- Not to a UE of high priority access, nor for a PDU session established as an emergency one. -/
abbrev noReleaseBackOffForPriority : Rule (Step buildsReleaseCommand) where
  sources := [⟨"24.501", "6.3.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noReleaseBackOffForPriorityCases
  demands x := x.done = false
  respected := { facts := [(releaseCauseIs 26, true), (priorityOrEmergency, true), (releaseCauseIs 29, false)], deed := releaseHas backOffValue "", done := false }
  broken := { facts := [(releaseCauseIs 26, true), (priorityOrEmergency, true), (releaseCauseIs 29, false)], deed := releaseHas backOffValue "", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noReleaseBackOffForPriority.watch : Watch noReleaseBackOffForPriority where read := fun es => onlyAbout (noReleaseBackOffForPriorityCases.flatMap (·.2.2)) (networkSteps buildsReleaseCommand .whole es)

def shouldGiveBackOffFor29Cases : List StepCase :=
  [([releaseCauseIs 29], [releaseCauseIs 26, releaseCauseIs 67, releaseCauseIs 69], [releaseHas backOffValue ""])]

/-- With #29 it should give a back-off timer value. -/
abbrev shouldGiveBackOffFor29 : Rule (Step buildsReleaseCommand) where
  sources := [⟨"24.501", "6.3.3.2"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.inCase shouldGiveBackOffFor29Cases
  demands x := x.done = true
  respected := { facts := [(releaseCauseIs 29, true), (releaseCauseIs 26, false), (releaseCauseIs 67, false), (releaseCauseIs 69, false)], deed := releaseHas backOffValue "", done := true }
  broken := { facts := [(releaseCauseIs 29, true), (releaseCauseIs 26, false), (releaseCauseIs 67, false), (releaseCauseIs 69, false)], deed := releaseHas backOffValue "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldGiveBackOffFor29.watch : Watch shouldGiveBackOffFor29 where read := fun es => onlyAbout (shouldGiveBackOffFor29Cases.flatMap (·.2.2)) (networkSteps buildsReleaseCommand .whole es)

def releasesForUuaaCases : List StepCase :=
  [([uuaaSmWithdrawn], [], [initiates nwReleaseProc]),
   ([c2Revoked], [], [initiates nwReleaseProc])]

/-- A failed or revoked UUAA-SM of an established PDU session for UAS services, or a revoked C2 authorization of one for C2 communication, makes the SMF release the PDU session. -/
abbrev releasesForUuaa : Rule (Step uuaaWithdrawn) where
  sources := [⟨"24.501", "6.3.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase releasesForUuaaCases
  demands x := x.done = true
  respected := { facts := [(uuaaSmWithdrawn, true)], deed := initiates nwReleaseProc, done := true }
  broken := { facts := [(uuaaSmWithdrawn, true)], deed := initiates nwReleaseProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesForUuaa.watch : Watch releasesForUuaa where read := fun es => onlyAbout (releasesForUuaaCases.flatMap (·.2.2)) (networkSteps uuaaWithdrawn .whole es)

def givesUuaaRevocationCases : List StepCase :=
  [([uuaaSmWithdrawn], [], [releaseHas smCauseIe "#29", releaseHas slaaContainer "service-level-AA response with SLAR: not successful or revoked"]),
   ([c2Revoked], [], [releaseHas smCauseIe "#29", releaseHas slaaContainer "service-level-AA response with C2AR: not successful or revoked"])]

/-- Such a command has #29 and, in the Service-level-AA container IE, the service-level-AA response whose SLAR, or C2AR, field says that the authorization failed or is revoked. -/
abbrev givesUuaaRevocation : Rule (Step buildsReleaseCommand) where
  sources := [⟨"24.501", "6.3.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesUuaaRevocationCases
  demands x := x.done = true
  respected := { facts := [(uuaaSmWithdrawn, true)], deed := releaseHas smCauseIe "#29", done := true }
  broken := { facts := [(uuaaSmWithdrawn, true)], deed := releaseHas smCauseIe "#29", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesUuaaRevocation.watch : Watch givesUuaaRevocation where read := fun es => onlyAbout (givesUuaaRevocationCases.flatMap (·.2.2)) (networkSteps buildsReleaseCommand .whole es)

def sendsReleaseCommandCases : List StepCase :=
  [([], [], [sendsSmMessage releaseCommandName, starts t3592]),
   ([allowsSkip], [releaseCauseIs 39], [smDeed "N1 SM delivery skip allowed indication sent to the AMF"]),
   ([allowsSkip], [releaseWithAccessType], [smDeed "N1 SM delivery skip allowed indication sent to the AMF"])]

/-- The SMF sends the command towards the AMF and starts T3592; with the N1 SM delivery skip allowed indication when it lets the AMF skip the N1 SM container and the cause is not #39 or there is no Access type IE. -/
abbrev sendsReleaseCommand : Rule (Step buildsReleaseCommand) where
  sources := [⟨"24.501", "6.3.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase sendsReleaseCommandCases
  demands x := x.done = true
  respected := { facts := [], deed := sendsSmMessage releaseCommandName, done := true }
  broken := { facts := [], deed := sendsSmMessage releaseCommandName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsReleaseCommand.watch : Watch sendsReleaseCommand where read := fun es => onlyAbout (sendsReleaseCommandCases.flatMap (·.2.2)) (networkSteps buildsReleaseCommand .whole es)

def noSkipIndicationOtherwiseCases : List StepCase :=
  [([], [allowsSkip], [smDeed "N1 SM delivery skip allowed indication sent to the AMF"]),
   ([releaseCauseIs 39, releaseWithAccessType], [], [smDeed "N1 SM delivery skip allowed indication sent to the AMF"])]

/-- Not otherwise. -/
abbrev noSkipIndicationOtherwise : Rule (Step buildsReleaseCommand) where
  sources := [⟨"24.501", "6.3.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noSkipIndicationOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(allowsSkip, false)], deed := smDeed "N1 SM delivery skip allowed indication sent to the AMF", done := false }
  broken := { facts := [(allowsSkip, false)], deed := smDeed "N1 SM delivery skip allowed indication sent to the AMF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSkipIndicationOtherwise.watch : Watch noSkipIndicationOtherwise where read := fun es => onlyAbout (noSkipIndicationOtherwiseCases.flatMap (·.2.2)) (networkSteps buildsReleaseCommand .whole es)

def releasesAtCommandCases : List StepCase :=
  [([smMessageIs releaseCommandName], [sessionState stateInactive, maSession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "PDU session considered released", transportsSm releaseCompleteName]),
   ([smMessageIs releaseCommandName, maSession, withIe accessTypeIe, userPlaneOnBoth], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "user-plane resources on the access of the Access type IE considered released", transportsSm releaseCompleteName]),
   ([smMessageIs releaseCommandName, maSession, withIe accessTypeIe, userPlaneOnNamedOnly], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "PDU session considered released", transportsSm releaseCompleteName]),
   ([smMessageIs releaseCommandName, maSession], [sessionState stateInactive, withIe accessTypeIe, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "PDU session considered released", transportsSm releaseCompleteName])]

/-- At the command the UE holds a single access PDU session released, which a cause #46 also asks; an MA PDU session, released if the Access type IE is missing or names the only access of its user-plane resources, else only its user-plane resources on the access named. It transports a PDU SESSION RELEASE COMPLETE with the PDU session ID by the NAS transport of 5.4.5. -/
abbrev releasesAtCommand : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.3.2"⟩, ⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesAtCommandCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (sessionState stateInactive, false), (maSession, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "PDU session considered released", done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (sessionState stateInactive, false), (maSession, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "PDU session considered released", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesAtCommand.watch : Watch releasesAtCommand where read := fun es => onlyAbout (releasesAtCommandCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def releasesOnOtherAccessAnywayCases : List StepCase :=
  [([smMessageIs releaseCommandName, maSession, withIe accessTypeIe, userPlaneOnOtherOnly], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "user-plane resources on the access of the Access type IE considered released", transportsSm releaseCompleteName])]

/-- An MA PDU session with user-plane resources on the other access only: no error, the user-plane resources on the access named count as released. -/
abbrev releasesOnOtherAccessAnyway : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesOnOtherAccessAnywayCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (maSession, true), (withIe accessTypeIe, true), (userPlaneOnOtherOnly, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "user-plane resources on the access of the Access type IE considered released", done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (maSession, true), (withIe accessTypeIe, true), (userPlaneOnOtherOnly, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "user-plane resources on the access of the Access type IE considered released", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesOnOtherAccessAnyway.watch : Watch releasesOnOtherAccessAnyway where read := fun es => onlyAbout (releasesOnOtherAccessAnywayCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def leavesMbsAtReleaseCases : List StepCase :=
  [([smMessageIs releaseCommandName, mbsAssociated], [sessionState stateInactive, maSession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [leavesMulticast]),
   ([smMessageIs releaseCommandName, mbsAssociated, maSession], [sessionState stateInactive, withIe accessTypeIe, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [leavesMulticast]),
   ([smMessageIs releaseCommandName, mbsAssociated, maSession, withIe accessTypeIe, userPlaneOnNamedOnly], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [leavesMulticast]),
   ([smMessageIs releaseCommandName, mbsAssociated, maSession, userPlaneOnBoth, ieValue accessTypeIe "3GPP access"], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [leavesMulticast])]

/-- The UE leaves locally the multicast MBS sessions of a PDU session it holds released, and those of an MA PDU session whose user-plane resources on 3GPP access are released. -/
abbrev leavesMbsAtRelease : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesMbsAtReleaseCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (mbsAssociated, true), (sessionState stateInactive, false), (maSession, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := leavesMulticast, done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (mbsAssociated, true), (sessionState stateInactive, false), (maSession, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := leavesMulticast, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesMbsAtRelease.watch : Watch leavesMbsAtRelease where read := fun es => onlyAbout (leavesMbsAtReleaseCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def startsSliceTimerAtReleaseCases : List StepCase :=
  [([smMessageIs releaseCommandName, onDemandLeftUnused], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "slice deregistration inactivity timer of the on-demand S-NSSAI started over each access left without its use"])]

/-- Configured with on-demand S-NSSAIs and their slice deregistration inactivity timer, the UE starts this timer for the on-demand S-NSSAI of what is released over each access where no PDU session, nor user-plane resources of an MA PDU session, keeps this S-NSSAI. -/
abbrev startsSliceTimerAtRelease : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase startsSliceTimerAtReleaseCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (onDemandLeftUnused, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "slice deregistration inactivity timer of the on-demand S-NSSAI started over each access left without its use", done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (onDemandLeftUnused, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "slice deregistration inactivity timer of the on-demand S-NSSAI started over each access left without its use", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsSliceTimerAtRelease.watch : Watch startsSliceTimerAtRelease where read := fun es => onlyAbout (startsSliceTimerAtReleaseCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def shouldReestablishAfterReleaseCases : List StepCase :=
  [([smMessageIs releaseCommandName, smCauseIs 39], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [initiates establishmentProc, reestablishedWith "PDU session type" "that of the released PDU session", reestablishedWith "SSC mode" "that of the released PDU session", reestablishedWith "DNN" "that of the released PDU session", reestablishedWith "S-NSSAI" "that of the released PDU session, with the mapped S-NSSAI if given"])]

/-- After a release with #39 the UE should ask by 6.4.1 for a new PDU session of the PDU session type, SSC mode, DNN and S-NSSAI, with the mapped S-NSSAI given if any, of the released one. -/
abbrev shouldReestablishAfterRelease : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.3.3"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldReestablishAfterReleaseCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 39, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := initiates establishmentProc, done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 39, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := initiates establishmentProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldReestablishAfterRelease.watch : Watch shouldReestablishAfterRelease where read := fun es => onlyAbout (shouldReestablishAfterReleaseCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def bothSlicesAfterReleaseCases : List StepCase :=
  [([smMessageIs releaseCommandName, smCauseIs 39, withIe alternativeIe], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [reestablishedWith "S-NSSAIs" "the S-NSSAI to replace and the alternative S-NSSAI"])]

/-- With an Alternative S-NSSAI IE, that request has both the S-NSSAI to replace and the alternative one. -/
abbrev bothSlicesAfterRelease : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase bothSlicesAfterReleaseCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 39, true), (withIe alternativeIe, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := reestablishedWith "S-NSSAIs" "the S-NSSAI to replace and the alternative S-NSSAI", done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 39, true), (withIe alternativeIe, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := reestablishedWith "S-NSSAIs" "the S-NSSAI to replace and the alternative S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothSlicesAfterRelease.watch : Watch bothSlicesAfterRelease where read := fun es => onlyAbout (bothSlicesAfterReleaseCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def ignoresBackOffWith39Cases : List StepCase :=
  [([smMessageIs releaseCommandName, smCauseIs 39, backOffInMessage], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [ignores backOffValue])]

/-- With #39 the back-off timer value is ignored. -/
abbrev ignoresBackOffWith39 : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ignoresBackOffWith39Cases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 39, true), (backOffInMessage, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := ignores backOffValue, done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 39, true), (backOffInMessage, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := ignores backOffValue, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresBackOffWith39.watch : Watch ignoresBackOffWith39 where read := fun es => onlyAbout (ignoresBackOffWith39Cases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def ignoresReattemptWith26Cases : List StepCase :=
  [([smMessageIs releaseCommandName, smCauseIs 26, backOffInMessage], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [ignores "5GSM congestion re-attempt indicator IE"])]

/-- With #26 and a back-off timer value, the 5GSM congestion re-attempt indicator is ignored. -/
abbrev ignoresReattemptWith26 : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ignoresReattemptWith26Cases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 26, true), (backOffInMessage, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := ignores "5GSM congestion re-attempt indicator IE", done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 26, true), (backOffInMessage, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := ignores "5GSM congestion re-attempt indicator IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresReattemptWith26.watch : Watch ignoresReattemptWith26 where read := fun es => onlyAbout (ignoresReattemptWith26Cases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def takesReleaseBackOffCases : List StepCase :=
  [([smMessageIs releaseCommandName, smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3396], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs releaseCommandName, smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [startsAsReceived t3396]),
   ([smMessageIs releaseCommandName, smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated", runsForSession t3396], [sessionState stateInactive, dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs releaseCommandName, smCauseIs 26, backOffInMessage, backOffValueIs "neither zero nor deactivated"], [sessionState stateInactive, dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [startsAsReceived t3396]),
   ([smMessageIs releaseCommandName, smCauseIs 26, backOffInMessage, backOffValueIs "deactivated", dnnProvided, runsForSession t3396], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs releaseCommandName, smCauseIs 26, backOffInMessage, backOffValueIs "deactivated", dnnProvided], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [deactivates t3396]),
   ([smMessageIs releaseCommandName, smCauseIs 26, backOffInMessage, backOffValueIs "deactivated", runsForSession t3396], [sessionState stateInactive, dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs releaseCommandName, smCauseIs 26, backOffInMessage, backOffValueIs "deactivated"], [sessionState stateInactive, dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [deactivates t3396]),
   ([smMessageIs releaseCommandName, smCauseIs 26, backOffInMessage, backOffValueIs "zero", dnnProvided, runsForSession t3396], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs releaseCommandName, smCauseIs 26, backOffInMessage, backOffValueIs "zero", runsForSession t3396], [sessionState stateInactive, dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs releaseCommandName, smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided, runsForSession t3584], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3584]),
   ([smMessageIs releaseCommandName, smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated", dnnProvided], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [startsAsReceived t3584]),
   ([smMessageIs releaseCommandName, smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated", runsForSession t3584], [sessionState stateInactive, dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3584]),
   ([smMessageIs releaseCommandName, smCauseIs 67, backOffInMessage, backOffValueIs "neither zero nor deactivated"], [sessionState stateInactive, dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [startsAsReceived t3584]),
   ([smMessageIs releaseCommandName, smCauseIs 67, backOffInMessage, backOffValueIs "deactivated", dnnProvided, runsForSession t3584], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3584]),
   ([smMessageIs releaseCommandName, smCauseIs 67, backOffInMessage, backOffValueIs "deactivated", dnnProvided], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [deactivates t3584]),
   ([smMessageIs releaseCommandName, smCauseIs 67, backOffInMessage, backOffValueIs "deactivated", runsForSession t3584], [sessionState stateInactive, dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3584]),
   ([smMessageIs releaseCommandName, smCauseIs 67, backOffInMessage, backOffValueIs "deactivated"], [sessionState stateInactive, dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [deactivates t3584]),
   ([smMessageIs releaseCommandName, smCauseIs 67, backOffInMessage, backOffValueIs "zero", dnnProvided, runsForSession t3584], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3584]),
   ([smMessageIs releaseCommandName, smCauseIs 67, backOffInMessage, backOffValueIs "zero", runsForSession t3584], [sessionState stateInactive, dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3584]),
   ([smMessageIs releaseCommandName, smCauseIs 69, backOffInMessage, backOffValueIs "neither zero nor deactivated", sliceProvided, runsForSession t3585], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585]),
   ([smMessageIs releaseCommandName, smCauseIs 69, backOffInMessage, backOffValueIs "neither zero nor deactivated", sliceProvided], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [startsAsReceived t3585]),
   ([smMessageIs releaseCommandName, smCauseIs 69, backOffInMessage, backOffValueIs "neither zero nor deactivated", runsForSession t3585], [sessionState stateInactive, sliceProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585]),
   ([smMessageIs releaseCommandName, smCauseIs 69, backOffInMessage, backOffValueIs "neither zero nor deactivated"], [sessionState stateInactive, sliceProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [startsAsReceived t3585]),
   ([smMessageIs releaseCommandName, smCauseIs 69, backOffInMessage, backOffValueIs "deactivated", sliceProvided, runsForSession t3585], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585]),
   ([smMessageIs releaseCommandName, smCauseIs 69, backOffInMessage, backOffValueIs "deactivated", sliceProvided], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [deactivates t3585]),
   ([smMessageIs releaseCommandName, smCauseIs 69, backOffInMessage, backOffValueIs "deactivated", runsForSession t3585], [sessionState stateInactive, sliceProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585]),
   ([smMessageIs releaseCommandName, smCauseIs 69, backOffInMessage, backOffValueIs "deactivated"], [sessionState stateInactive, sliceProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [deactivates t3585]),
   ([smMessageIs releaseCommandName, smCauseIs 69, backOffInMessage, backOffValueIs "zero", sliceProvided, runsForSession t3585], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585]),
   ([smMessageIs releaseCommandName, smCauseIs 69, backOffInMessage, backOffValueIs "zero", runsForSession t3585], [sessionState stateInactive, sliceProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585])]

/-- A back-off timer value with #26 is for T3396, with #67 for T3584, with #69 for T3585. Neither zero nor deactivated, the UE stops this timer if it runs for what it gave at the establishment, in any of its reaches, and starts it with the value; deactivated, it stops it and holds it deactivated; zero, it stops it. For a PDU session established as an emergency one without DNN, or without S-NSSAI for T3585, the timer of no DNN or no S-NSSAI is left alone. -/
abbrev takesReleaseBackOff : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesReleaseBackOffCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 26, true), (backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (dnnProvided, true), (runsForSession t3396, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := stops t3396, done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 26, true), (backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (dnnProvided, true), (runsForSession t3396, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := stops t3396, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesReleaseBackOff.watch : Watch takesReleaseBackOff where read := fun es => onlyAbout (takesReleaseBackOffCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def takesAuthBackOffCases : List StepCase :=
  [([smMessageIs releaseCommandName, smCauseIs 29, backOffInMessage, backOffValueIs "neither zero nor deactivated"], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [startsAsReceived authBackOff]),
   ([smMessageIs releaseCommandName, smCauseIs 29, backOffInMessage, backOffValueIs "deactivated"], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [deactivates authBackOff])]

/-- With #29, a back-off timer value neither zero nor deactivated starts the back-off timer of the PDU session establishment for the PLMN or SNPN, with the selected entry or PLMN subscription in an SNPN, and the DNN and (mapped) S-NSSAI given at the establishment, or their absence; a deactivated one holds it deactivated. While it runs or is deactivated, until switch off, removal of the USIM, or in an SNPN an update of the selected entry, the UE does not ask again for this establishment. -/
abbrev takesAuthBackOff : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesAuthBackOffCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 29, true), (backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := startsAsReceived authBackOff, done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 29, true), (backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := startsAsReceived authBackOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesAuthBackOff.watch : Watch takesAuthBackOff where read := fun es => onlyAbout (takesAuthBackOffCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def mayAskAgainAfterReleaseCases : List StepCase :=
  [([smMessageIs releaseCommandName, smCauseIs 26, releaseFrees], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [initiates establishmentProc, initiates ueModificationProc]),
   ([smMessageIs releaseCommandName, smCauseIs 67, releaseFrees], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [initiates establishmentProc, initiates ueModificationProc]),
   ([smMessageIs releaseCommandName, smCauseIs 69, releaseFrees], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [initiates establishmentProc, initiates ueModificationProc]),
   ([smMessageIs releaseCommandName, smCauseIs 29, backOffInMessage, backOffValueIs "zero"], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [initiates establishmentProc])]

/-- A zero back-off timer value, or no back-off timer value with #26, #67 or #69, leaves the UE free to ask again for a PDU session establishment or modification for the same DNN, S-NSSAI or their absence; with #29 and a zero value, for the establishment. -/
abbrev mayAskAgainAfterRelease : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.3.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskAgainAfterReleaseCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 26, true), (releaseFrees, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := initiates establishmentProc, done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 26, true), (releaseFrees, true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := initiates establishmentProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskAgainAfterRelease.watch : Watch mayAskAgainAfterRelease where read := fun es => onlyAbout (mayAskAgainAfterReleaseCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def noAuthRetryWhileHeldCases : List StepCase :=
  [([blockedBy authBackOff], [], [initiates establishmentProc])]

/-- While the back-off timer of the PDU session establishment after #29 runs or is deactivated for the PLMN or SNPN, DNN and S-NSSAI of the request, the UE does not ask for this establishment. -/
abbrev noAuthRetryWhileHeld : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noAuthRetryWhileHeldCases
  demands x := x.done = false
  respected := { facts := [(blockedBy authBackOff, true)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(blockedBy authBackOff, true)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAuthRetryWhileHeld.watch : Watch noAuthRetryWhileHeld where read := fun es => onlyAbout (noAuthRetryWhileHeldCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def keepsBackOffAcrossChangesCases : List StepCase :=
  [([holdsTimer t3396], [], [stops t3396]),
   ([holdsTimer t3584], [], [stops t3584]),
   ([holdsTimer t3585], [], [stops t3585]),
   ([holdsTimer authBackOff], [], [stops authBackOff])]

/-- A change of PLMN or SNPN, an inter-system change, or a registration over the other access stops no back-off timer: T3396, T3584 and T3585 go on running, or stay deactivated, and so does the back-off timer of #29. -/
abbrev keepsBackOffAcrossChanges : Rule (Step changesNetwork) where
  sources := [⟨"24.501", "6.3.3.3"⟩, ⟨"24.501", "6.4.1.4.2"⟩, ⟨"24.501", "6.4.1.4.3"⟩, ⟨"24.501", "6.4.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsBackOffAcrossChangesCases
  demands x := x.done = false
  respected := { facts := [(holdsTimer t3396, true)], deed := stops t3396, done := false }
  broken := { facts := [(holdsTimer t3396, true)], deed := stops t3396, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsBackOffAcrossChanges.watch : Watch keepsBackOffAcrossChanges where read := fun es => onlyAbout (keepsBackOffAcrossChangesCases.flatMap (·.2.2)) (ueSteps changesNetwork .whole es)

def keepsBackOffWhenDeregisteredCases : List StepCase :=
  [([holdsTimer t3396], [], [stops t3396]),
   ([holdsTimer t3584], [], [stops t3584]),
   ([holdsTimer t3585], [], [stops t3585])]

/-- Entering 5GMM-DEREGISTERED, still switched on with the same USIM and entry of the list of subscriber data, the UE lets a running T3396, T3584 or T3585 run until it expires or is stopped. -/
abbrev keepsBackOffWhenDeregistered : Rule (Step deregisteredKeepingUsim) where
  sources := [⟨"24.501", "6.3.3.3"⟩, ⟨"24.501", "6.4.1.4.2"⟩, ⟨"24.501", "6.4.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsBackOffWhenDeregisteredCases
  demands x := x.done = false
  respected := { facts := [(holdsTimer t3396, true)], deed := stops t3396, done := false }
  broken := { facts := [(holdsTimer t3396, true)], deed := stops t3396, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsBackOffWhenDeregistered.watch : Watch keepsBackOffWhenDeregistered where read := fun es => onlyAbout (keepsBackOffWhenDeregisteredCases.flatMap (·.2.2)) (ueSteps deregisteredKeepingUsim .whole es)

def restartsBackOffAfterSwitchOnCases : List StepCase :=
  [([ranAtSwitchOff t3396, moreLeftThanOff], [offTimeUnknown], [startsAsReceived "T3396 with the time left at switch off less the time switched off"]),
   ([ranAtSwitchOff t3584, moreLeftThanOff], [offTimeUnknown], [startsAsReceived "T3584 with the time left at switch off less the time switched off"]),
   ([ranAtSwitchOff t3585, moreLeftThanOff], [offTimeUnknown], [startsAsReceived "T3585 with the time left at switch off less the time switched off"]),
   ([ranAtSwitchOff t3396, offTimeUnknown], [], [startsAsReceived "T3396 with the time left at switch off"]),
   ([ranAtSwitchOff t3584, offTimeUnknown], [], [startsAsReceived "T3584 with the time left at switch off"]),
   ([ranAtSwitchOff t3585, offTimeUnknown], [], [startsAsReceived "T3585 with the time left at switch off"])]

/-- Switched on again with the same USIM and entry after a switch off while T3396, T3584 or T3585 ran, the UE restarts it with the time it had left less the time switched off, if positive; with the time it had left, if it cannot tell the time switched off. -/
abbrev restartsBackOffAfterSwitchOn : Rule (Step switchedOnWithTimer) where
  sources := [⟨"24.501", "6.3.3.3"⟩, ⟨"24.501", "6.4.1.4.2"⟩, ⟨"24.501", "6.4.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase restartsBackOffAfterSwitchOnCases
  demands x := x.done = true
  respected := { facts := [(ranAtSwitchOff t3396, true), (moreLeftThanOff, true), (offTimeUnknown, false)], deed := startsAsReceived "T3396 with the time left at switch off less the time switched off", done := true }
  broken := { facts := [(ranAtSwitchOff t3396, true), (moreLeftThanOff, true), (offTimeUnknown, false)], deed := startsAsReceived "T3396 with the time left at switch off less the time switched off", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartsBackOffAfterSwitchOn.watch : Watch restartsBackOffAfterSwitchOn where read := fun es => onlyAbout (restartsBackOffAfterSwitchOnCases.flatMap (·.2.2)) (ueSteps switchedOnWithTimer .whole es)

def passesUuaaRevocationUpCases : List StepCase :=
  [([smMessageIs releaseCommandName, smCauseIs 29, ieValue slaaContainer "SLAR: not successful or revoked"], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [tellsUpper "service-level-AA response"])]

/-- With #29 and a service-level-AA response whose SLAR field says that the authorization failed or is revoked, the UE gives this response to the upper layers, which delete the UUAA authorization data as 33.256 says. -/
abbrev passesUuaaRevocationUp : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesUuaaRevocationUpCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 29, true), (ieValue slaaContainer "SLAR: not successful or revoked", true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := tellsUpper "service-level-AA response", done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (smCauseIs 29, true), (ieValue slaaContainer "SLAR: not successful or revoked", true), (sessionState stateInactive, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := tellsUpper "service-level-AA response", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesUuaaRevocationUp.watch : Watch passesUuaaRevocationUp where read := fun es => onlyAbout (passesUuaaRevocationUpCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def endsReleaseAtSmfCases : List StepCase :=
  [([smMessageIs releaseCompleteName], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [stops t3592, smDeed "PDU session considered released"])]

/-- At the PDU SESSION RELEASE COMPLETE the SMF stops T3592 and holds the PDU session released. -/
abbrev endsReleaseAtSmf : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase endsReleaseAtSmfCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCompleteName, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := stops t3592, done := true }
  broken := { facts := [(smMessageIs releaseCompleteName, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := stops t3592, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsReleaseAtSmf.watch : Watch endsReleaseAtSmf where read := fun es => onlyAbout (endsReleaseAtSmfCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

def endsReleaseAtSkipCases : List StepCase :=
  [([sentWithSkip], [], [stops t3592, smDeed "PDU session considered released"])]

/-- Told that N1 SM delivery was skipped for a command sent with the skip allowed indication, the SMF stops T3592 and holds the PDU session released. -/
abbrev endsReleaseAtSkip : Rule (Step deliverySkipped) where
  sources := [⟨"24.501", "6.3.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase endsReleaseAtSkipCases
  demands x := x.done = true
  respected := { facts := [(sentWithSkip, true)], deed := stops t3592, done := true }
  broken := { facts := [(sentWithSkip, true)], deed := stops t3592, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsReleaseAtSkip.watch : Watch endsReleaseAtSkip where read := fun es => onlyAbout (endsReleaseAtSkipCases.flatMap (·.2.2)) (networkSteps deliverySkipped .whole es)

def releaseRequestDuringReleaseCases : List StepCase :=
  [([smMessageIs releaseRequestName, releasingItNw, commandWithoutPti, maSession, releaseWithAccessType, userPlaneOnOtherAccess], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [continues ueReleaseProc, continues nwReleaseProc]),
   ([smMessageIs releaseRequestName, releasingItNw, commandWithoutPti], [maSession, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [ignores theMessage, continues nwReleaseProc]),
   ([smMessageIs releaseRequestName, releasingItNw, commandWithoutPti, maSession], [releaseWithAccessType, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [ignores theMessage, continues nwReleaseProc]),
   ([smMessageIs releaseRequestName, releasingItNw, commandWithoutPti, maSession, releaseWithAccessType], [userPlaneOnOtherAccess, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [ignores theMessage, continues nwReleaseProc])]

/-- A PDU SESSION RELEASE REQUEST for the PDU session that the SMF releases with a command without procedure transaction identity: for an MA PDU session with user-plane resources on an access other than that of the Access type IE sent, both releases go on; otherwise the request is ignored and the network-requested release goes on. -/
abbrev releaseRequestDuringRelease : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.3.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase releaseRequestDuringReleaseCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseRequestName, true), (releasingItNw, true), (commandWithoutPti, true), (maSession, true), (releaseWithAccessType, true), (userPlaneOnOtherAccess, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := continues ueReleaseProc, done := true }
  broken := { facts := [(smMessageIs releaseRequestName, true), (releasingItNw, true), (commandWithoutPti, true), (maSession, true), (releaseWithAccessType, true), (userPlaneOnOtherAccess, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := continues ueReleaseProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseRequestDuringRelease.watch : Watch releaseRequestDuringRelease where read := fun es => onlyAbout (releaseRequestDuringReleaseCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

end FiveG.Nas
