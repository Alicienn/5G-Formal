import FiveG.Nas.Reading

/-! The PDU sessions in the network during the service request procedure (24.501 5.6.1.4), and after a NOTIFICATION RESPONSE (5.6.3.3). -/
namespace FiveG.Nas

/-- If the PDU session status IE of the request indicates a PDU session of the access of the message as inactive while it is not in the AMF, the AMF performs a local release of it and requests the SMF to do the same. This is for a single access PDU session, and for an MA PDU session with user plane resources on this access only and no PDN connection as a user-plane resource. The same for the PDU sessions associated with 3GPP access after a NOTIFICATION RESPONSE, which does not set apart the MA PDU sessions with a PDN connection. -/
abbrev requestReleasesSessions : Rule (Step getsSessionStatus .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩, ⟨"24.501", "5.6.3.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.here ∧ x.is requestInactive ∧ (x.isNot maSession ∨ x.notElsewhere ∧ (x.isNot pdnLeg ∨ x.is byResponse)) ∧ x.concerns [releases, asksSmfRelease]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (sessionOn .gpp, true), (requestInactive, true), (maSession, false)], deed := releases, done := true }
  broken := { facts := [(over .gpp, true), (sessionOn .gpp, true), (requestInactive, true), (maSession, false)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestReleasesSessions.watch : Watch requestReleasesSessions where read := fun es => onlyAbout [releases, asksSmfRelease] (networkSteps getsSessionStatus .session es)

/-- For an MA PDU session with user plane resources on both accesses, or on this access only but with a PDN connection as a user-plane resource, the AMF then performs a local release of the user plane resources on the access of the message, and requests the SMF to do the same. After a NOTIFICATION RESPONSE, this is on 3GPP access, and only for user plane resources on both accesses. -/
abbrev requestFreesUserPlane : Rule (Step getsSessionStatus .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.3.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.here ∧ x.is requestInactive ∧ x.is maSession ∧ (x.elsewhere ∨ x.is pdnLeg ∧ ¬ x.is byResponse) ∧ (∃ a ∈ Access.all, x.is (over a) ∧ x.deed.access = some a) ∧ x.concerns [releasesUserPlane .gpp, releasesUserPlane .non, asksSmfUserPlaneRelease .gpp, asksSmfUserPlaneRelease .non]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (sessionOn .gpp, true), (sessionOn .non, true), (requestInactive, true), (maSession, true)], deed := releasesUserPlane .gpp, done := true }
  broken := { facts := [(over .gpp, true), (sessionOn .gpp, true), (sessionOn .non, true), (requestInactive, true), (maSession, true)], deed := releasesUserPlane .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestFreesUserPlane.watch : Watch requestFreesUserPlane where read := fun es => onlyAbout [releasesUserPlane .gpp, releasesUserPlane .non, asksSmfUserPlaneRelease .gpp, asksSmfUserPlaneRelease .non] (networkSteps getsSessionStatus .session es)

/-- The AMF does not release for this reason a PDU session that is not indicated as inactive, or that is not on the access of the message; nor, as a whole, an MA PDU session with user plane resources on both accesses or a PDN connection as a user-plane resource. Left out: a UE that the network has to restrict to emergency services, or refuses. -/
abbrev requestKeepsSessions : Rule (Step getsSessionStatus .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩, ⟨"24.501", "5.6.3.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (serviceCarries 0x50) ∧ ¬ x.is cannotAccept ∧ ¬ x.is taNotAllowed ∧ ¬ x.is cellNotAllowed ∧ (x.isNot requestInactive ∨ x.notHere ∧ x.elsewhere ∨ x.is maSession ∧ (x.elsewhere ∨ x.is pdnLeg ∧ ¬ x.is byResponse) ∧ x.isNot asksControlPlane) ∧ x.concerns [releases, asksSmfRelease]
  demands x := x.done = false
  respected := { facts := [(serviceCarries 0x50, true), (requestInactive, false)], deed := releases, done := false }
  broken := { facts := [(serviceCarries 0x50, true), (requestInactive, false)], deed := releases, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestKeepsSessions.watch : Watch requestKeepsSessions where read := fun es => onlyAbout [releases, asksSmfRelease] (networkSteps getsSessionStatus .session es)

/-- If a PDU session released this way is associated with multicast MBS sessions, the SMF considers the UE as removed from them. For an MA PDU session with user plane resources on both accesses, this is so if the message is sent over 3GPP access, or is a NOTIFICATION RESPONSE, whose status is about 3GPP access. -/
abbrev smfRemovesFromMulticast : Rule (Step getsSessionStatus .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩, ⟨"24.501", "5.6.3.3"⟩]
  strength := .must
  actors := ["SMF", "network"]
  applies x := x.here ∧ x.is requestInactive ∧ x.is inMulticast ∧ (x.isNot maSession ∨ x.notElsewhere ∧ (x.isNot pdnLeg ∨ x.is byResponse) ∨ x.elsewhere ∧ x.is (over .gpp)) ∧ x.concerns [leavesMulticast]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (sessionOn .gpp, true), (requestInactive, true), (inMulticast, true), (maSession, false)], deed := leavesMulticast, done := true }
  broken := { facts := [(over .gpp, true), (sessionOn .gpp, true), (requestInactive, true), (inMulticast, true), (maSession, false)], deed := leavesMulticast, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfRemovesFromMulticast.watch : Watch smfRemovesFromMulticast where read := fun es => onlyAbout [leavesMulticast] (networkSteps getsSessionStatus .session es)

/-- If the PDU session status IE was included in the request, or the AMF needs to initiate PDU session status synchronization, the AMF includes a PDU session status IE in SERVICE ACCEPT, or in SERVICE REJECT. -/
abbrev answerGivesStatus : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "8.2.17.2"⟩, ⟨"24.501", "8.2.18.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.is (serviceCarries 0x50) ∨ x.is needsSynchronization) ∧ x.concerns [includes 0x50]
  demands x := x.done = true
  respected := { facts := [(serviceCarries 0x50, true)], deed := includes 0x50, done := true }
  broken := { facts := [(serviceCarries 0x50, true)], deed := includes 0x50, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerGivesStatus.watch : Watch answerGivesStatus where read := fun es => onlyAbout [includes 0x50] (networkSteps answersService .whole es)

/-- This IE indicates as active the PDU sessions that are active in the AMF on the access of the message; an MA PDU session if its user plane resources are established on this access. Left out: a PDU session that the UE indicated as inactive, and a UE that the network restricts to emergency services. -/
abbrev answerStatusActive : Rule (Step answersService .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "8.2.17.2"⟩, ⟨"24.501", "8.2.18.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.here ∧ x.isNot requestInactive ∧ ¬ x.is taNotAllowed ∧ ¬ x.is cellNotAllowed ∧ x.concerns [saysActive]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (sessionOn .gpp, true), (requestInactive, false)], deed := saysActive, done := true }
  broken := { facts := [(over .gpp, true), (sessionOn .gpp, true), (requestInactive, false)], deed := saysActive, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerStatusActive.watch : Watch answerStatusActive where read := fun es => onlyAbout [saysActive] (networkSteps answersService .session es)

/-- This IE does not indicate as active a PDU session that is not on the access of the message, or that the AMF has just released on it because the UE indicated it as inactive. -/
abbrev answerStatusInactive : Rule (Step answersService .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "8.2.17.2"⟩, ⟨"24.501", "8.2.18.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.notHere ∧ x.elsewhere ∨ x.here ∧ x.is requestInactive) ∧ x.concerns [saysActive]
  demands x := x.done = false
  respected := { facts := [(over .gpp, true), (sessionOn .gpp, true), (requestInactive, true)], deed := saysActive, done := false }
  broken := { facts := [(over .gpp, true), (sessionOn .gpp, true), (requestInactive, true)], deed := saysActive, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerStatusInactive.watch : Watch answerStatusInactive where read := fun es => onlyAbout [saysActive] (networkSteps answersService .session es)

/-- If the Uplink data status IE is included in SERVICE REQUEST, or in CONTROL PLANE SERVICE REQUEST in cases a, c, d and k, the AMF indicates to the SMF to re-establish the user-plane resources of the corresponding PDU sessions, unless the UE is in NB-N1 mode and asks for more than its maximum number of supported user-plane resources. -/
abbrev restoresUserPlanes : Rule (Step getsServiceRequest .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is requestedUp ∧ (x.isNot nbN1 ∨ x.isNot exceedsMaximum) ∧ (x.isNot asksControlPlane ∨ x.isFor [caseA, caseC, caseD, caseK]) ∧ ¬ x.is cannotAccept ∧ x.concerns [asksSmfUserPlane]
  demands x := x.done = true
  respected := { facts := [(requestedUp, true), (nbN1, false), (asksControlPlane, false)], deed := asksSmfUserPlane, done := true }
  broken := { facts := [(requestedUp, true), (nbN1, false), (asksControlPlane, false)], deed := asksSmfUserPlane, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restoresUserPlanes.watch : Watch restoresUserPlanes where read := fun es => onlyAbout [asksSmfUserPlane] (networkSteps getsServiceRequest .session es)

/-- In NB-N1 mode, when the UE asks for more than its maximum number of supported user-plane resources, the AMF does not indicate to the SMF to re-establish them. -/
abbrev tooManyUserPlanes : Rule (Step getsServiceRequest .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is requestedUp ∧ x.is nbN1 ∧ x.is exceedsMaximum ∧ x.concerns [asksSmfUserPlane]
  demands x := x.done = false
  respected := { facts := [(requestedUp, true), (nbN1, true), (exceedsMaximum, true)], deed := asksSmfUserPlane, done := false }
  broken := { facts := [(requestedUp, true), (nbN1, true), (exceedsMaximum, true)], deed := asksSmfUserPlane, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tooManyUserPlanes.watch : Watch tooManyUserPlanes where read := fun es => onlyAbout [asksSmfUserPlane] (networkSteps getsServiceRequest .session es)

/-- The AMF determines the UE presence in LADN service area, and forwards it to the SMF, when the PDU session whose user-plane resources are to be re-established for SERVICE REQUEST, or to which the CIoT user data of CONTROL PLANE SERVICE REQUEST in cases a, c and d belong, is a PDU session for LADN. -/
abbrev tellsLadnPresence : Rule (Step getsServiceRequest .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is ladnSession ∧ ¬ x.is cannotAccept ∧ (x.is requestedUp ∧ x.isNot asksControlPlane ∧ (x.isNot nbN1 ∨ x.isNot exceedsMaximum) ∨ x.is dataForIt ∧ x.isFor [caseA, caseC, caseD] ∧ x.is forwardsData) ∧ x.concerns [forwardsLadnPresence]
  demands x := x.done = true
  respected := { facts := [(ladnSession, true), (requestedUp, true), (asksControlPlane, false), (nbN1, false)], deed := forwardsLadnPresence, done := true }
  broken := { facts := [(ladnSession, true), (requestedUp, true), (asksControlPlane, false), (nbN1, false)], deed := forwardsLadnPresence, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsLadnPresence.watch : Watch tellsLadnPresence where read := fun es => onlyAbout [forwardsLadnPresence] (networkSteps getsServiceRequest .session es)

/-- The AMF includes the PDU session reactivation result IE in SERVICE ACCEPT if the Uplink data status IE is included in SERVICE REQUEST, or in CONTROL PLANE SERVICE REQUEST in cases a, c, d and k, except in NB-N1 mode beyond the maximum number of supported user-plane resources; and if the Allowed PDU session status IE is included and the user-plane resources of a PDU session indicated there can be re-established over 3GPP access. -/
abbrev givesReactivation : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩, ⟨"24.501", "8.2.17.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ (x.is (serviceCarries 0x40) ∧ (x.isNot nbN1 ∨ x.isNot exceedsMaximum) ∧ (x.isNot asksControlPlane ∨ x.isFor [caseA, caseC, caseD, caseK]) ∨ x.is (serviceCarries 0x25) ∧ x.is someRestorable) ∧ x.concerns [includes 0x26]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, false), (serviceCarries 0x25, true), (someRestorable, true)], deed := includes 0x26, done := true }
  broken := { facts := [(serviceRefused, false), (serviceCarries 0x25, true), (someRestorable, true)], deed := includes 0x26, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesReactivation.watch : Watch givesReactivation where read := fun es => onlyAbout [includes 0x26] (networkSteps answersService .whole es)

/-- If the user-plane resources of a PDU session that the UE requested or allowed cannot be established, the PDU session reactivation result IE of SERVICE ACCEPT indicates that they cannot be re-established. -/
abbrev tellsFailure : Rule (Step answersService .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ (x.is requestedUp ∨ x.is allowedUp) ∧ x.is userPlaneFailed ∧ x.concerns [saysFailed]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, false), (requestedUp, true), (userPlaneFailed, true)], deed := saysFailed, done := true }
  broken := { facts := [(serviceRefused, false), (requestedUp, true), (userPlaneFailed, true)], deed := saysFailed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsFailure.watch : Watch tellsFailure where read := fun es => onlyAbout [saysFailed] (networkSteps answersService .session es)

/-- It does not indicate this for a PDU session whose user-plane resources have been re-established. -/
abbrev tellsSuccess : Rule (Step answersService .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ (x.is requestedUp ∨ x.is allowedUp) ∧ x.is userPlaneRestored ∧ ¬ x.is userPlaneFailed ∧ x.concerns [saysFailed]
  demands x := x.done = false
  respected := { facts := [(serviceRefused, false), (requestedUp, true), (userPlaneRestored, true)], deed := saysFailed, done := false }
  broken := { facts := [(serviceRefused, false), (requestedUp, true), (userPlaneRestored, true)], deed := saysFailed, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsSuccess.watch : Watch tellsSuccess where read := fun es => onlyAbout [saysFailed] (networkSteps answersService .session es)

/-- With it goes the PDU session reactivation result error cause IE. It gives #43 if the SMF indicated that the UE is out of the LADN service area; #28 if it indicated that only prioritized services are allowed; #92 if it indicated that the resource is not available in the UPF; for SERVICE REQUEST, #69 if it indicated that the S-NSSAI is unavailable due to NSAC; for CONTROL PLANE SERVICE REQUEST, #92 in NB-N1 mode if the result would be user-plane resources for more than two PDU sessions. -/
abbrev tellsWhyFailed : Rule (Step answersService .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ x.is userPlaneFailed ∧ ((∃ w ∈ [(outOfLadnArea, 43), (onlyPrioritized, 28), (upfFull, 92)], x.is (failsBecause w.1) ∧ x.deed = setsErrorCause w.2) ∨ x.isNot asksControlPlane ∧ x.is (failsBecause nsacUnavailable) ∧ x.deed = setsErrorCause 69 ∨ x.is asksControlPlane ∧ x.is (failsBecause tooManyInNb) ∧ x.deed = setsErrorCause 92)
  demands x := x.done = true
  respected := { facts := [(serviceRefused, false), (userPlaneFailed, true), (failsBecause upfFull, true)], deed := setsErrorCause 92, done := true }
  broken := { facts := [(serviceRefused, false), (userPlaneFailed, true), (failsBecause upfFull, true)], deed := setsErrorCause 92, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsWhyFailed.watch : Watch tellsWhyFailed where read := fun es => onlyAbout ([43, 28, 92, 69].map setsErrorCause) (networkSteps answersService .session es)

/-- The AMF may include this IE with #69 when it determines that the UE is outside the NS-AoS of the S-NSSAI of the PDU session and the user-plane resources therefore cannot be established. -/
abbrev mayTellOutsideArea : Rule (Step answersService .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ x.is userPlaneFailed ∧ x.is (failsBecause outsideAos) ∧ x.concerns [setsErrorCause 69]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, false), (userPlaneFailed, true), (failsBecause outsideAos, true)], deed := setsErrorCause 69, done := true }
  broken := { facts := [(serviceRefused, false), (userPlaneFailed, true), (failsBecause outsideAos, true)], deed := setsErrorCause 69, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTellOutsideArea.watch : Watch mayTellOutsideArea where read := fun es => onlyAbout [setsErrorCause 69] (networkSteps answersService .session es)

/-- The PDU session reactivation result error cause IE may be included if the PDU session reactivation result IE is included and the user-plane resources of some PDU session cannot be re-established. -/
abbrev mayTellCause : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "8.2.17.4"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ x.is (carries 0x26) ∧ x.is someResourcesNotBack ∧ x.concerns [includes 0x72]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, false), (carries 0x26, true), (someResourcesNotBack, true)], deed := includes 0x72, done := true }
  broken := { facts := [(serviceRefused, false), (carries 0x26, true), (someResourcesNotBack, true)], deed := includes 0x72, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTellCause.watch : Watch mayTellCause where read := fun es => onlyAbout [includes 0x72] (networkSteps answersService .whole es)

/-- Without the PDU session reactivation result IE, this IE is not included. -/
abbrev noCauseWithoutResult : Rule (Step answersService) where
  sources := [⟨"24.501", "8.2.17.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ x.isNot (carries 0x26) ∧ x.concerns [includes 0x72]
  demands x := x.done = false
  respected := { facts := [(serviceRefused, false), (carries 0x26, false)], deed := includes 0x72, done := false }
  broken := { facts := [(serviceRefused, false), (carries 0x26, false)], deed := includes 0x72, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCauseWithoutResult.watch : Watch noCauseWithoutResult where read := fun es => onlyAbout [includes 0x72] (networkSteps answersService .whole es)

/-- If the Allowed PDU session status IE is included in the request, the AMF forwards via 3GPP access to the UE, after SERVICE ACCEPT is sent, the 5GSM message of each SMF that has indicated pending downlink signalling only. -/
abbrev forwardsSignalling : Rule (Step getsServiceRequest .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (serviceCarries 0x25) ∧ x.is (sessionOn .non) ∧ x.is downlinkSignalling ∧ x.isNot downlinkData ∧ x.concerns [forwards5gsm]
  demands x := x.done = true
  respected := { facts := [(serviceCarries 0x25, true), (sessionOn .non, true), (downlinkSignalling, true), (downlinkData, false)], deed := forwards5gsm, done := true }
  broken := { facts := [(serviceCarries 0x25, true), (sessionOn .non, true), (downlinkSignalling, true), (downlinkData, false)], deed := forwards5gsm, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardsSignalling.watch : Watch forwardsSignalling where read := fun es => onlyAbout [forwards5gsm] (networkSteps getsServiceRequest .session es)

/-- For each SMF that has indicated pending downlink data, with signalling or not, the AMF notifies it that the reactivation of the user-plane resources can be performed if the PDU session is indicated in the Allowed PDU session status IE and, in NB-N1 mode, the resulting number of PDU sessions with user-plane resources does not exceed the maximum of the UE. -/
abbrev reactivationPossible : Rule (Step getsServiceRequest .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (serviceCarries 0x25) ∧ x.is (sessionOn .non) ∧ x.is downlinkData ∧ x.is allowedUp ∧ (x.isNot nbN1 ∨ x.isNot exceedsMaximum) ∧ x.concerns [notifiesSmf possible]
  demands x := x.done = true
  respected := { facts := [(serviceCarries 0x25, true), (sessionOn .non, true), (downlinkData, true), (allowedUp, true), (nbN1, false)], deed := notifiesSmf possible, done := true }
  broken := { facts := [(serviceCarries 0x25, true), (sessionOn .non, true), (downlinkData, true), (allowedUp, true), (nbN1, false)], deed := notifiesSmf possible, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reactivationPossible.watch : Watch reactivationPossible where read := fun es => onlyAbout [notifiesSmf possible] (networkSteps getsServiceRequest .session es)

/-- It notifies the SMF that this reactivation cannot be performed if the PDU session is not indicated in this IE. -/
abbrev reactivationImpossible : Rule (Step getsServiceRequest .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (serviceCarries 0x25) ∧ x.is (sessionOn .non) ∧ x.is downlinkData ∧ x.isNot allowedUp ∧ x.concerns [notifiesSmf impossible]
  demands x := x.done = true
  respected := { facts := [(serviceCarries 0x25, true), (sessionOn .non, true), (downlinkData, true), (allowedUp, false)], deed := notifiesSmf impossible, done := true }
  broken := { facts := [(serviceCarries 0x25, true), (sessionOn .non, true), (downlinkData, true), (allowedUp, false)], deed := notifiesSmf impossible, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reactivationImpossible.watch : Watch reactivationImpossible where read := fun es => onlyAbout [notifiesSmf impossible] (networkSteps getsServiceRequest .session es)

/-- It does not notify the SMF that this reactivation can be performed if the PDU session is not indicated in this IE or, in NB-N1 mode, if the maximum would be exceeded. -/
abbrev reactivationNotPossible : Rule (Step getsServiceRequest .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (serviceCarries 0x25) ∧ x.is (sessionOn .non) ∧ x.is downlinkData ∧ (x.isNot allowedUp ∨ x.is nbN1 ∧ x.is exceedsMaximum) ∧ x.concerns [notifiesSmf possible]
  demands x := x.done = false
  respected := { facts := [(serviceCarries 0x25, true), (sessionOn .non, true), (downlinkData, true), (allowedUp, false)], deed := notifiesSmf possible, done := false }
  broken := { facts := [(serviceCarries 0x25, true), (sessionOn .non, true), (downlinkData, true), (allowedUp, false)], deed := notifiesSmf possible, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reactivationNotPossible.watch : Watch reactivationNotPossible where read := fun es => onlyAbout [notifiesSmf possible] (networkSteps getsServiceRequest .session es)

/-- For each SMF that has indicated pending downlink signalling and data, the AMF discards the received 5GSM message of the PDU sessions associated with non-3GPP access. -/
abbrev discardsSignalling : Rule (Step getsServiceRequest .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (serviceCarries 0x25) ∧ x.is (sessionOn .non) ∧ x.is downlinkData ∧ x.is downlinkSignalling ∧ x.concerns [discards5gsm]
  demands x := x.done = true
  respected := { facts := [(serviceCarries 0x25, true), (sessionOn .non, true), (downlinkData, true), (downlinkSignalling, true)], deed := discards5gsm, done := true }
  broken := { facts := [(serviceCarries 0x25, true), (sessionOn .non, true), (downlinkData, true), (downlinkSignalling, true)], deed := discards5gsm, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsSignalling.watch : Watch discardsSignalling where read := fun es => onlyAbout [discards5gsm] (networkSteps getsServiceRequest .session es)

/-- If the user-plane resources of a PDU session have been successfully reactivated over 3GPP access, the AMF and the SMF update the associated access type of the PDU session. -/
abbrev networkMovesSession : Rule (Step getsServiceRequest .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (over .gpp) ∧ x.is allowedUp ∧ x.is userPlaneRestored ∧ x.concerns [associates .gpp]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (allowedUp, true), (userPlaneRestored, true)], deed := associates .gpp, done := true }
  broken := { facts := [(over .gpp, true), (allowedUp, true), (userPlaneRestored, true)], deed := associates .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkMovesSession.watch : Watch networkMovesSession where read := fun es => onlyAbout [associates .gpp] (networkSteps getsServiceRequest .session es)

end FiveG.Nas
