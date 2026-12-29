import FiveG.Nas.Paging

/-! The notification procedure (24.501 5.6.3). That the UE stops T3346 is in `ConfigurationAccepted`; paging restrictions, control plane only indication and procedures ongoing in the UE are in `Paging`; the PDU sessions that a NOTIFICATION RESPONSE says to be inactive are in `ServiceSessions`; the expiries of T3565 are in `NetworkCompletion`. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## The network notifies -/

/-- If user data or 5GSM signalling associated with non-3GPP access is pending for a UE in 5GMM-IDLE mode over non-3GPP access and in 5GMM-CONNECTED mode over 3GPP access, the network sends the NOTIFICATION message over 3GPP access. Left out: a UE whose PDU sessions over 3GPP access are all associated with control plane only indication. -/
abbrev notifiesOver3gpp : Rule (Step toReach) where
  sources := [⟨"24.501", "5.6.3.2"⟩, ⟨"24.501", "5.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is forNon3gppAccess ∧ x.is (connected .gpp) ∧ x.isNot (connected .non) ∧ x.isNot onlyControlPlaneSessions ∧ (∃ p ∈ [pendingData, pendingVoice, pendingSm, pendingVoiceSm], x.is (pendingIs p)) ∧ x.concerns [(comesToSend notificationName).over .gpp]
  demands x := x.done = true
  respected := { facts := [(forNon3gppAccess, true), (connected .gpp, true), (pendingIs pendingData, true), (connected .non, false), (onlyControlPlaneSessions, false)], deed := (comesToSend notificationName).over .gpp, done := true }
  broken := { facts := [(forNon3gppAccess, true), (connected .gpp, true), (pendingIs pendingData, true), (connected .non, false), (onlyControlPlaneSessions, false)], deed := (comesToSend notificationName).over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiesOver3gpp.watch : Watch notifiesOver3gpp where read := fun es => onlyAbout [(comesToSend notificationName).over .gpp] (networkSteps toReach .whole es)

/-- If user data or signalling associated with 3GPP access is pending for a UE in 5GMM-CONNECTED mode over non-3GPP access and in 5GMM-IDLE mode over 3GPP access, with suspend indication or not, that is not in MICO mode or whose unavailability period is not activated, the network sends the NOTIFICATION message over non-3GPP access. Left out: what the paging restriction of the UE covers, and voice service when the MUSIM UE and the network support the paging indication for voice services. -/
abbrev notifiesOverNon3gpp : Rule (Step toReach) where
  sources := [⟨"24.501", "5.6.3.2"⟩, ⟨"24.501", "5.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (registered .gpp) ∧ x.is (connected .non) ∧ x.isNot forNon3gppAccess ∧ x.isNot (connected .gpp) ∧ (∃ a ∈ notSms, x.is a) ∧ (∃ r ∈ unrestricted, ∀ a ∈ r, x.is a) ∧ (x.isNot micoMode ∨ x.isNot unavailabilityActive) ∧ (x.isNot (pendingIs pendingVoice) ∨ x.isNot supportsVoiceIndication ∨ x.isNot voiceIndicationOffered) ∧ x.concerns [(comesToSend notificationName).over .non]
  demands x := x.done = true
  respected := { facts := [(registered .gpp, true), (connected .non, true), (pendingIs pendingData, true), (restrictionIs 0, true), (forNon3gppAccess, false), (connected .gpp, false), (pendingIs pendingVoice, false), (micoMode, false)], deed := (comesToSend notificationName).over .non, done := true }
  broken := { facts := [(registered .gpp, true), (connected .non, true), (pendingIs pendingData, true), (restrictionIs 0, true), (forNon3gppAccess, false), (connected .gpp, false), (pendingIs pendingVoice, false), (micoMode, false)], deed := (comesToSend notificationName).over .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiesOverNon3gpp.watch : Watch notifiesOverNon3gpp where read := fun es => onlyAbout [(comesToSend notificationName).over .non] (networkSteps toReach .whole es)

/-- The network does not use the NOTIFICATION message over non-3GPP access if the MUSIM UE supports the paging indication for voice services, the network has indicated its support to the UE, and the downlink data is related to voice service. -/
abbrev noVoiceNotification : Rule (Step toReach) where
  sources := [⟨"24.501", "5.6.3.1"⟩, ⟨"24.501", "5.6.3.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (pendingIs pendingVoice) ∧ x.is supportsVoiceIndication ∧ x.is voiceIndicationOffered ∧ x.concerns [(comesToSend notificationName).over .non]
  demands x := x.done = false
  respected := { facts := [(pendingIs pendingVoice, true), (supportsVoiceIndication, true), (voiceIndicationOffered, true)], deed := (comesToSend notificationName).over .non, done := false }
  broken := { facts := [(pendingIs pendingVoice, true), (supportsVoiceIndication, true), (voiceIndicationOffered, true)], deed := (comesToSend notificationName).over .non, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noVoiceNotification.watch : Watch noVoiceNotification where read := fun es => onlyAbout [(comesToSend notificationName).over .non] (networkSteps toReach .whole es)

/-- The NOTIFICATION goes over 3GPP access with access type non-3GPP access, or over non-3GPP access with access type 3GPP access; the UE is in 5GMM-CONNECTED mode over the former and in 5GMM-IDLE mode over the latter. Over non-3GPP access, the UE is not in MICO mode, or its unavailability period is not activated. -/
abbrev notifiesAboutOther : Rule (Step (sendsKind notificationName)) where
  sources := [⟨"24.501", "5.6.3.2"⟩, ⟨"24.501", "5.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (∃ a ∈ Access.all, x.is (over a)) ∧ x.concerns [sendsKind notificationName]
  demands x := ∃ a ∈ Access.all, x.is (over a) ∧ x.is (notifiedFor a.other) ∧ ¬ x.isNot (connected a) ∧ ¬ x.is (connected a.other) ∧ ¬ (a = .non ∧ x.is micoMode ∧ x.is unavailabilityActive)
  respected := { facts := [(over .gpp, true), (notifiedFor .non, true), (connected .gpp, true), (connected .non, false)], deed := sendsKind notificationName, done := true }
  broken := { facts := [(over .gpp, true), (notifiedFor .non, false), (notifiedFor .gpp, true), (connected .gpp, true), (connected .non, false)], deed := sendsKind notificationName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiesAboutOther.watch : Watch notifiesAboutOther where read := fun es => onlyAbout [sendsKind notificationName] (networkSteps (sendsKind notificationName) .whole es)

/-- With the NOTIFICATION, the network starts T3565. -/
abbrev startsT3565 : Rule (Step (sendsKind notificationName)) where
  sources := [⟨"24.501", "5.6.3.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [starts t3565]
  demands x := x.done = true
  respected := { facts := [], deed := starts t3565, done := true }
  broken := { facts := [], deed := starts t3565, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3565.watch : Watch startsT3565 where read := fun es => onlyAbout [starts t3565] (networkSteps (sendsKind notificationName) .whole es)

/-! ## The UE is notified -/

/-- The access type of the NOTIFICATION, the state of the UE over 3GPP access, and its answer over 3GPP access. A UE unable to answer, or whose unavailability period is activated or about to be, is apart. -/
def notifiedAnswers : List StepCase :=
  [([notifiedFor .non], [notifiedFor .gpp], [(comesToSend anyServiceRequest).over .gpp]),
   ([notifiedFor .gpp, inSubstate registeredNormal], [suspended, unableToAnswer, unavailabilityActive, unavailabilityNear], [(comesToSend anyServiceRequest).over .gpp]),
   ([notifiedFor .gpp, inSubstate registeredNonAllowed], [suspended, unableToAnswer, unavailabilityActive, unavailabilityNear], [(comesToSend anyServiceRequest).over .gpp]),
   ([notifiedFor .gpp, inSubstate attemptingUpdate], [suspended, unableToAnswer, unavailabilityActive, unavailabilityNear], [(updating (comesToSend registrationRequestName)).over .gpp])]

/-- Upon a NOTIFICATION with access type non-3GPP access, the UE initiates a service request procedure over 3GPP access. Upon one with access type 3GPP access, in 5GMM-IDLE mode without suspend indication, it does so in 5GMM-REGISTERED.NORMAL-SERVICE or 5GMM-REGISTERED.NON-ALLOWED-SERVICE, and it initiates a registration procedure for mobility and periodic registration update over 3GPP access in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE. -/
abbrev answersNotificationByService : Rule (Step isNotified) where
  sources := [⟨"24.501", "5.6.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase notifiedAnswers
  demands x := x.done = true
  respected := { facts := [(notifiedFor .non, true), (notifiedFor .gpp, false)], deed := (comesToSend anyServiceRequest).over .gpp, done := true }
  broken := { facts := [(notifiedFor .non, true), (notifiedFor .gpp, false)], deed := (comesToSend anyServiceRequest).over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersNotificationByService.watch : Watch answersNotificationByService where read := fun es => onlyAbout (notifiedAnswers.flatMap (·.2.2)) (ueSteps isNotified .whole es)

/-- Upon a NOTIFICATION with access type 3GPP access, a UE in 5GMM-IDLE mode with suspend indication proceeds as 5.3.1.5 says. -/
abbrev resumesWhenNotified : Rule (Step isNotified) where
  sources := [⟨"24.501", "5.6.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (notifiedFor .gpp) ∧ x.is suspended ∧ x.isNot unableToAnswer ∧ x.isNot unavailabilityActive ∧ x.isNot unavailabilityNear ∧ x.concerns [performs resumeHandling]
  demands x := x.done = true
  respected := { facts := [(notifiedFor .gpp, true), (suspended, true), (unableToAnswer, false), (unavailabilityActive, false), (unavailabilityNear, false)], deed := performs resumeHandling, done := true }
  broken := { facts := [(notifiedFor .gpp, true), (suspended, true), (unableToAnswer, false), (unavailabilityActive, false), (unavailabilityNear, false)], deed := performs resumeHandling, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumesWhenNotified.watch : Watch resumesWhenNotified where read := fun es => onlyAbout [performs resumeHandling] (ueSteps isNotified .whole es)

/-- What makes a UE unable to answer a NOTIFICATION with access type 3GPP access by a service request or a registration: its state over 3GPP access; for a MUSIM UE, its implementation, for example; the unavailability period, activated or about to be. -/
def notifiedInVain : List StepCase :=
  [([notifiedFor .gpp, inSubstate noCellAvailable], [], [(comesToSend notificationResponseName).over .non]),
   ([notifiedFor .gpp, inSubstate registeredPlmnSearch], [], [(comesToSend notificationResponseName).over .non]),
   ([notifiedFor .gpp, inSubstate registeredLimited], [], [(comesToSend notificationResponseName).over .non]),
   ([notifiedFor .gpp, inSubstate updateNeeded], [], [(comesToSend notificationResponseName).over .non]),
   ([notifiedFor .gpp, musimUe, unableToAnswer], [], [(comesToSend notificationResponseName).over .non]),
   ([notifiedFor .gpp, unavailabilityActive], [], [(comesToSend notificationResponseName).over .non]),
   ([notifiedFor .gpp, unavailabilityNear], [], [(comesToSend notificationResponseName).over .non])]

/-- Upon a NOTIFICATION with access type 3GPP access, the UE responds with a NOTIFICATION RESPONSE over non-3GPP access if it is over 3GPP access in 5GMM-REGISTERED.NO-CELL-AVAILABLE, PLMN-SEARCH, LIMITED-SERVICE or UPDATE-NEEDED, if it is a MUSIM UE that is not able to answer otherwise, or if its unavailability period is activated or it is about to activate it. -/
abbrev respondsWhenUnable : Rule (Step isNotified) where
  sources := [⟨"24.501", "5.6.3.2"⟩, ⟨"24.501", "5.6.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase notifiedInVain
  demands x := x.done = true
  respected := { facts := [(notifiedFor .gpp, true), (inSubstate noCellAvailable, true)], deed := (comesToSend notificationResponseName).over .non, done := true }
  broken := { facts := [(notifiedFor .gpp, true), (inSubstate noCellAvailable, true)], deed := (comesToSend notificationResponseName).over .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def respondsWhenUnable.watch : Watch respondsWhenUnable where read := fun es => onlyAbout (notifiedInVain.flatMap (·.2.2)) (ueSteps isNotified .whole es)

/-- What a UE does not do: a NOTIFICATION RESPONSE when it can answer otherwise, or over 3GPP access; a service request over 3GPP access in the other states. -/
def notifiedNotSo : List StepCase :=
  [([notifiedFor .non], [notifiedFor .gpp], [comesToSend notificationResponseName]),
   ([notifiedFor .gpp, inSubstate registeredNormal], [suspended, unableToAnswer, unavailabilityActive, unavailabilityNear, inSubstate noCellAvailable, inSubstate registeredPlmnSearch, inSubstate registeredLimited, inSubstate updateNeeded], [comesToSend notificationResponseName]),
   ([notifiedFor .gpp, inSubstate registeredNonAllowed], [suspended, unableToAnswer, unavailabilityActive, unavailabilityNear, inSubstate noCellAvailable, inSubstate registeredPlmnSearch, inSubstate registeredLimited, inSubstate updateNeeded], [comesToSend notificationResponseName]),
   ([notifiedFor .gpp, inSubstate attemptingUpdate], [suspended, unableToAnswer, unavailabilityActive, unavailabilityNear, inSubstate noCellAvailable, inSubstate registeredPlmnSearch, inSubstate registeredLimited, inSubstate updateNeeded], [comesToSend notificationResponseName]),
   ([], [], [(comesToSend notificationResponseName).over .gpp]),
   ([notifiedFor .gpp, inSubstate noCellAvailable], [notifiedFor .non, inSubstate registeredNormal, inSubstate registeredNonAllowed], [(comesToSend anyServiceRequest).over .gpp]),
   ([notifiedFor .gpp, inSubstate registeredPlmnSearch], [notifiedFor .non, inSubstate registeredNormal, inSubstate registeredNonAllowed], [(comesToSend anyServiceRequest).over .gpp]),
   ([notifiedFor .gpp, inSubstate registeredLimited], [notifiedFor .non, inSubstate registeredNormal, inSubstate registeredNonAllowed], [(comesToSend anyServiceRequest).over .gpp]),
   ([notifiedFor .gpp, inSubstate updateNeeded], [notifiedFor .non, inSubstate registeredNormal, inSubstate registeredNonAllowed], [(comesToSend anyServiceRequest).over .gpp]),
   ([notifiedFor .gpp, inSubstate attemptingUpdate], [notifiedFor .non, inSubstate registeredNormal, inSubstate registeredNonAllowed], [(comesToSend anyServiceRequest).over .gpp])]

/-- The UE does not send a NOTIFICATION RESPONSE when it is to initiate a service request or a registration procedure, nor over 3GPP access. Upon a NOTIFICATION with access type 3GPP access, it initiates no service request procedure over 3GPP access in another state than 5GMM-REGISTERED.NORMAL-SERVICE and 5GMM-REGISTERED.NON-ALLOWED-SERVICE. -/
abbrev answersOnlySo : Rule (Step isNotified) where
  sources := [⟨"24.501", "5.6.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase notifiedNotSo
  demands x := x.done = false
  respected := { facts := [(notifiedFor .non, true), (notifiedFor .gpp, false)], deed := comesToSend notificationResponseName, done := false }
  broken := { facts := [(notifiedFor .non, true), (notifiedFor .gpp, false)], deed := comesToSend notificationResponseName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersOnlySo.watch : Watch answersOnlySo where read := fun es => onlyAbout (notifiedNotSo.flatMap (·.2.2)) (ueSteps isNotified .whole es)

/-- When the NOTIFICATION RESPONSE has the PDU session status IE: PDU sessions or user plane resources over 3GPP access were locally released, and the UE has no cell or searches a PLMN; the UE needs to indicate its active PDU sessions. -/
def responseHasStatus : List StepCase :=
  [([releasedOver3gpp, inSubstate noCellAvailable], [], [includes 0x50]),
   ([releasedOver3gpp, inSubstate registeredPlmnSearch], [], [includes 0x50]),
   ([needsSessionStatus], [], [includes 0x50])]

/-- The NOTIFICATION RESPONSE includes the PDU session status IE when the UE needs to indicate the PDU sessions associated with 3GPP access that are active, and in 5GMM-REGISTERED.NO-CELL-AVAILABLE or 5GMM-REGISTERED.PLMN-SEARCH if a local release was performed for single access PDU sessions associated with 3GPP access or for user plane resources on 3GPP access of MA PDU sessions. -/
abbrev givesStatusInResponse : Rule (Step (sendsKind notificationResponseName)) where
  sources := [⟨"24.501", "5.6.3.2"⟩, ⟨"24.501", "8.2.24.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase responseHasStatus
  demands x := x.done = true
  respected := { facts := [(releasedOver3gpp, true), (inSubstate noCellAvailable, true)], deed := includes 0x50, done := true }
  broken := { facts := [(releasedOver3gpp, true), (inSubstate noCellAvailable, true)], deed := includes 0x50, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesStatusInResponse.watch : Watch givesStatusInResponse where read := fun es => onlyAbout (responseHasStatus.flatMap (·.2.2)) (ueSteps (sendsKind notificationResponseName) .whole es)

/-- Otherwise, the UE may include the PDU session status IE if its state or its implementation keeps it from answering otherwise. -/
abbrev mayGiveStatus : Rule (Step (sendsKind notificationResponseName)) where
  sources := [⟨"24.501", "5.6.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := ((∃ s ∈ [noCellAvailable, registeredPlmnSearch, registeredLimited, updateNeeded], x.is (inSubstate s)) ∨ x.is musimUe ∧ x.is unableToAnswer) ∧ x.concerns [includes 0x50]
  demands x := x.done = true
  respected := { facts := [(inSubstate registeredLimited, true)], deed := includes 0x50, done := true }
  broken := { facts := [(inSubstate registeredLimited, true)], deed := includes 0x50, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveStatus.watch : Watch mayGiveStatus where read := fun es => onlyAbout [includes 0x50] (ueSteps (sendsKind notificationResponseName) .whole es)

/-- In this IE, the UE indicates as active the single access PDU sessions associated with 3GPP access that are not in 5GSM state PDU SESSION INACTIVE, and the MA PDU sessions with user plane resources established on 3GPP access; and no other: so it tells the local releases performed. -/
abbrev tellsSessionsOf3gpp : Rule (Step (sendsKind notificationResponseName) .session) where
  sources := [⟨"24.501", "5.6.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (sessionOn .gpp) ∨ x.isNot (sessionOn .gpp)) ∧ x.concerns [saysActive]
  demands x := x.done = true ↔ x.is (sessionOn .gpp)
  respected := { facts := [(sessionOn .gpp, true)], deed := saysActive, done := true }
  broken := { facts := [(sessionOn .gpp, true)], deed := saysActive, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsSessionsOf3gpp.watch : Watch tellsSessionsOf3gpp where read := fun es => onlyAbout [saysActive] (ueSteps (sendsKind notificationResponseName) .session es)

/-! ## The answer -/

/-- What comes: SERVICE REQUEST, CONTROL PLANE SERVICE REQUEST, REGISTRATION REQUEST, DEREGISTRATION REQUEST, NOTIFICATION RESPONSE, and 0 for the NGAP UE context resume request or path switch request; what the AMF does. -/
def noticeEnds : List StepCase :=
  [([cameBy 0x4c], [], [stops t3565, continues serviceProcedure]),
   ([cameBy 0x4f], [], [stops t3565, continues serviceProcedure]),
   ([cameBy 0x41], [], [stops t3565, continues registrationProcedure]),
   ([cameBy 0x45], [], [stops t3565, continues ueDeregistration]),
   ([cameBy 0x66], [], [stops t3565]),
   ([cameBy 0], [], [stops t3565])]

/-- Upon reception of SERVICE REQUEST, CONTROL PLANE SERVICE REQUEST, REGISTRATION REQUEST, DEREGISTRATION REQUEST, NOTIFICATION RESPONSE, or the indication from lower layers that they received the NGAP UE context resume request or path switch request, the AMF stops T3565. It proceeds with the service request, registration or de-registration procedure of the message. -/
abbrev endsNotification : Rule (Step answersNotice) where
  sources := [⟨"24.501", "5.6.3.3"⟩, ⟨"24.501", "5.6.3.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase noticeEnds
  demands x := x.done = true
  respected := { facts := [(cameBy 0x4c, true)], deed := stops t3565, done := true }
  broken := { facts := [(cameBy 0x4c, true)], deed := stops t3565, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsNotification.watch : Watch endsNotification where read := fun es => onlyAbout (noticeEnds.flatMap (·.2.2)) (networkSteps answersNotice .whole es)

/-- What comes, and what the AMF should tell the SMF. -/
def smfIsTold : List StepCase :=
  [([cameBy 0x4c, noUserPlaneNeeded], [], [performs notAcceptedNotice]),
   ([cameBy 0x4f, noUserPlaneNeeded], [], [performs notAcceptedNotice]),
   ([cameBy 0x41, noUserPlaneNeeded], [], [performs notAcceptedNotice]),
   ([cameBy 0x66], [], [performs unreachableNotice])]

/-- If no user-plane resources of PDU sessions need to be re-established after a SERVICE REQUEST, CONTROL PLANE SERVICE REQUEST or REGISTRATION REQUEST, the AMF should notify the SMF that the UE was reachable but did not accept to re-establish them. After a NOTIFICATION RESPONSE, it should notify the SMF that the UE is unreachable. -/
abbrev shouldTellSmf : Rule (Step answersNotice) where
  sources := [⟨"24.501", "5.6.3.3"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.inCase smfIsTold
  demands x := x.done = true
  respected := { facts := [(cameBy 0x4c, true), (noUserPlaneNeeded, true)], deed := performs notAcceptedNotice, done := true }
  broken := { facts := [(cameBy 0x4c, true), (noUserPlaneNeeded, true)], deed := performs notAcceptedNotice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldTellSmf.watch : Watch shouldTellSmf where read := fun es => onlyAbout (smfIsTold.flatMap (·.2.2)) (networkSteps answersNotice .whole es)

/-- Upon the fifth expiry of T3565, for a NOTIFICATION sent over 3GPP access, the AMF should notify the SMF that the UE is unreachable. -/
abbrev shouldTellUnreachable : Rule (Step guardExpires) where
  sources := [⟨"24.501", "5.6.3.4"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.is (guards t3565) ∧ x.is fifthExpiry ∧ x.is (unanswered .gpp) ∧ x.concerns [performs unreachableNotice]
  demands x := x.done = true
  respected := { facts := [(guards t3565, true), (fifthExpiry, true), (unanswered .gpp, true)], deed := performs unreachableNotice, done := true }
  broken := { facts := [(guards t3565, true), (fifthExpiry, true), (unanswered .gpp, true)], deed := performs unreachableNotice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldTellUnreachable.watch : Watch shouldTellUnreachable where read := fun es => onlyAbout [performs unreachableNotice] (networkSteps guardExpires .whole es)

/-- After a NOTIFICATION over 3GPP access; over non-3GPP access. -/
def unansweredThen : List StepCase :=
  [([guards t3565, fifthExpiry, unanswered .gpp], [], [entersIdle.over .gpp]),
   ([guards t3565, fifthExpiry, unanswered .non], [], [pages, performs unreachableNotice])]

/-- It may then enter 5GMM-IDLE mode over 3GPP access. For a NOTIFICATION sent over non-3GPP access, it may either perform the paging procedure over 3GPP access or notify the SMF that the UE is unreachable. -/
abbrev mayGiveUp : Rule (Step guardExpires) where
  sources := [⟨"24.501", "5.6.3.4"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase unansweredThen
  demands x := x.done = true
  respected := { facts := [(guards t3565, true), (fifthExpiry, true), (unanswered .gpp, true)], deed := entersIdle.over .gpp, done := true }
  broken := { facts := [(guards t3565, true), (fifthExpiry, true), (unanswered .gpp, true)], deed := entersIdle.over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveUp.watch : Watch mayGiveUp where read := fun es => onlyAbout (unansweredThen.flatMap (·.2.2)) (networkSteps guardExpires .whole es)

end FiveG.Nas
