import FiveG.Nas.Reading

/-! The paging procedure (24.501 5.6.2), and what the paging restriction of the UE and its PDU sessions say for a NOTIFICATION too (5.6.3.1, 5.6.3.2). That the UE stops T3346 is in `ConfigurationAccepted`. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## The network has something for the UE -/

/-- The type of the paging restriction, and what is pending that it does not restrict: 5GMM signalling and what is related to voice service for 2 and 4; for 3, 5GMM signalling; for 3 and 4, what is pending for a PDU session that is not restricted. -/
def unrestricted : List (List Act) :=
  [restrictionIs 0] :: [(2, pendingVoice), (2, pendingMm), (2, pendingVoiceSm), (3, pendingMm), (4, pendingVoice), (4, pendingMm), (4, pendingVoiceSm)].map (fun (n, p) => [restrictionIs n, pendingIs p])
    ++ [3, 4].flatMap fun n => [pendingData, pendingVoice, pendingSm, pendingVoiceSm].map fun p => [restrictionIs n, pendingIs p, sessionNotRestricted]
/-- What it restricts. Mobile terminating SMS is in neither list: the text does not say to which it belongs. -/
def restricted : List StepCase :=
  let both := [pages, (comesToSend notificationName).over .non]
  [pendingData, pendingVoice, pendingMm, pendingSm, pendingVoiceSm].map (fun p => ([restrictionIs 1, pendingIs p], [], both)) ++ [pendingData, pendingSm].map (fun p => ([restrictionIs 2, pendingIs p], [], both))
    ++ [pendingData, pendingVoice, pendingSm, pendingVoiceSm].map (fun p => ([restrictionIs 3, pendingIs p], [sessionNotRestricted], both)) ++ [pendingData, pendingSm].map fun p => ([restrictionIs 4, pendingIs p], [sessionNotRestricted], both)
/-- Signalling or user data is pending, not only an SMS. -/
def notSms : List Act := [pendingData, pendingVoice, pendingMm, pendingSm, pendingVoiceSm].map pendingIs

/-- The network initiates the paging procedure when NAS signalling messages or user data is pending for a UE in 5GMM-IDLE mode over 3GPP access and no paging restriction applies to it; for a UE using eDRX, within the paging time window. Left out: a UE in 5GMM-CONNECTED mode over non-3GPP access, which 5.6.3 reaches with a NOTIFICATION; the cases where 5.6.2.2.1 does not let the network page for the user-plane resources of non-3GPP access; a UE in MICO mode. -/
abbrev pagesIdleUe : Rule (Step toReach) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩, ⟨"24.501", "5.6.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (registered .gpp) ∧ x.isNot (connected .gpp) ∧ x.isNot (connected .non) ∧ x.isNot micoMode ∧ x.isNot onlyControlPlaneSessions ∧ x.isNot slicesNotFor3gpp ∧ (∃ a ∈ notSms, x.is a) ∧ (∃ r ∈ unrestricted, ∀ a ∈ r, x.is a) ∧ (x.isNot usesEdrx ∨ x.is windowOpen) ∧ x.concerns [pages]
  demands x := x.done = true
  respected := { facts := [(registered .gpp, true), (pendingIs pendingData, true), (restrictionIs 0, true), (connected .gpp, false), (connected .non, false), (micoMode, false), (onlyControlPlaneSessions, false), (slicesNotFor3gpp, false), (usesEdrx, false)], deed := pages, done := true }
  broken := { facts := [(registered .gpp, true), (pendingIs pendingData, true), (restrictionIs 0, true), (connected .gpp, false), (connected .non, false), (micoMode, false), (onlyControlPlaneSessions, false), (slicesNotFor3gpp, false), (usesEdrx, false)], deed := pages, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagesIdleUe.watch : Watch pagesIdleUe where read := fun es => onlyAbout [pages] (networkSteps toReach .whole es)

/-- For a UE using eDRX, outside the paging time window, if the eDRX cycle is longer than 5.12 seconds in an E-UTRA cell or 10.24 seconds in an NR cell connected to 5GCN, the network initiates the paging procedure at T time ahead of the beginning of the next paging time window. -/
abbrev pagesAheadOfWindow : Rule (Step toReach) where
  sources := [⟨"24.501", "5.6.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (registered .gpp) ∧ x.is usesEdrx ∧ x.is longCycle ∧ x.isNot windowOpen ∧ x.isNot (connected .gpp) ∧ x.isNot (connected .non) ∧ x.isNot micoMode ∧ x.isNot onlyControlPlaneSessions ∧ x.isNot slicesNotFor3gpp ∧ (∃ a ∈ notSms, x.is a) ∧ (∃ r ∈ unrestricted, ∀ a ∈ r, x.is a) ∧ x.concerns [pagesWith aheadOfWindow]
  demands x := x.done = true
  respected := { facts := [(registered .gpp, true), (usesEdrx, true), (longCycle, true), (pendingIs pendingData, true), (restrictionIs 0, true), (windowOpen, false), (connected .gpp, false), (connected .non, false), (micoMode, false), (onlyControlPlaneSessions, false), (slicesNotFor3gpp, false)], deed := pagesWith aheadOfWindow, done := true }
  broken := { facts := [(registered .gpp, true), (usesEdrx, true), (longCycle, true), (pendingIs pendingData, true), (restrictionIs 0, true), (windowOpen, false), (connected .gpp, false), (connected .non, false), (micoMode, false), (onlyControlPlaneSessions, false), (slicesNotFor3gpp, false)], deed := pagesWith aheadOfWindow, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagesAheadOfWindow.watch : Watch pagesAheadOfWindow where read := fun es => onlyAbout [pagesWith aheadOfWindow] (networkSteps toReach .whole es)

/-- The network can use the paging procedure to initiate the mobile terminating SMS. -/
abbrev mayPageForSms : Rule (Step toReach) where
  sources := [⟨"24.501", "5.6.2.1"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is (pendingIs pendingSms) ∧ x.isNot (connected .gpp) ∧ x.isNot (pendingIs pendingData) ∧ x.isNot (pendingIs pendingVoice) ∧ x.isNot (pendingIs pendingMm) ∧ x.isNot (pendingIs pendingSm) ∧ x.isNot (pendingIs pendingVoiceSm) ∧ x.concerns [pages]
  demands x := x.done = true
  respected := { facts := [(pendingIs pendingSms, true), (connected .gpp, false), (pendingIs pendingData, false), (pendingIs pendingVoice, false), (pendingIs pendingMm, false), (pendingIs pendingSm, false), (pendingIs pendingVoiceSm, false)], deed := pages, done := true }
  broken := { facts := [(pendingIs pendingSms, true), (connected .gpp, false), (pendingIs pendingData, false), (pendingIs pendingVoice, false), (pendingIs pendingMm, false), (pendingIs pendingSm, false), (pendingIs pendingVoiceSm, false)], deed := pages, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayPageForSms.watch : Watch mayPageForSms where read := fun es => onlyAbout [pages] (networkSteps toReach .whole es)

/-- The paging procedure is performed only in 3GPP access. -/
abbrev pagesOver3gppOnly : Rule (Step whatever) where
  sources := [⟨"24.501", "5.6.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [pages.over .non]
  demands x := x.done = false
  respected := { facts := [], deed := pages.over .non, done := false }
  broken := { facts := [], deed := pages.over .non, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagesOver3gppOnly.watch : Watch pagesOver3gppOnly where read := fun es => onlyAbout [pages.over .non] (networkSteps whatever .whole es)

/-- If the AMF has stored a paging restriction of the UE, the network should not page the UE, nor send it a NOTIFICATION over non-3GPP access, for downlink user data or signalling that this restriction covers. "All paging is restricted" covers all; "except for voice service" leaves out the voice service, the 5GMM signalling and the 5GSM signalling of the PDU session of voice service; "except for specified PDU session(s)" leaves out what is for PDU sessions that are not restricted, and the 5GMM signalling; the last type leaves out all these. -/
abbrev shouldRespectRestriction : Rule (Step toReach) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩, ⟨"24.501", "5.6.3.2"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := ¬ (∃ r ∈ unrestricted, ∀ a ∈ r, x.is a) ∧ x.inCase restricted
  demands x := x.done = false
  respected := { facts := [(restrictionIs 1, true), (pendingIs pendingData, true)], deed := pages, done := false }
  broken := { facts := [(restrictionIs 1, true), (pendingIs pendingData, true)], deed := pages, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldRespectRestriction.watch : Watch shouldRespectRestriction where read := fun es => onlyAbout (restricted.flatMap (·.2.2)) (networkSteps toReach .whole es)

/-- User data for PDU sessions associated with non-3GPP access is pending. All the PDU sessions over 3GPP access are associated with control plane only indication: neither paging nor NOTIFICATION. The S-NSSAIs of the PDU sessions are not in the allowed nor the partially allowed NSSAI for 3GPP access: no paging. -/
def notReachedFor : List StepCase :=
  [([forNon3gppAccess, pendingIs pendingData, onlyControlPlaneSessions], [], [pages, (comesToSend notificationName).over .gpp]),
   ([forNon3gppAccess, pendingIs pendingVoice, onlyControlPlaneSessions], [], [pages, (comesToSend notificationName).over .gpp]),
   ([forNon3gppAccess, pendingIs pendingData, slicesNotFor3gpp], [], [pages]),
   ([forNon3gppAccess, pendingIs pendingVoice, slicesNotFor3gpp], [], [pages])]

/-- The network does not page the UE to re-establish over 3GPP access user-plane resources of PDU sessions associated with non-3GPP access if all the PDU sessions of the UE over 3GPP access are associated with control plane only indication, or if the S-NSSAIs associated with the PDU sessions are not in the allowed NSSAI and partially allowed NSSAI for 3GPP access. In the first case, it does not use the NOTIFICATION message for this either. -/
abbrev doesNotReachInVain : Rule (Step toReach) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩, ⟨"24.501", "5.6.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase notReachedFor
  demands x := x.done = false
  respected := { facts := [(forNon3gppAccess, true), (pendingIs pendingData, true), (onlyControlPlaneSessions, true)], deed := pages, done := false }
  broken := { facts := [(forNon3gppAccess, true), (pendingIs pendingData, true), (onlyControlPlaneSessions, true)], deed := pages, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotReachInVain.watch : Watch doesNotReachInVain where read := fun es => onlyAbout (notReachedFor.flatMap (·.2.2)) (networkSteps toReach .whole es)

/-! ## The paging itself -/

/-- With the request to the lower layer to start paging, the AMF starts T3513. -/
abbrev startsT3513 : Rule (Step pages) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [starts t3513]
  demands x := x.done = true
  respected := { facts := [], deed := starts t3513, done := true }
  broken := { facts := [], deed := starts t3513, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3513.watch : Watch startsT3513 where read := fun es => onlyAbout [starts t3513] (networkSteps pages .whole es)

/-- What the network asks from the lower layer, or tells it, with the paging: for downlink signalling or user data pending over non-3GPP access; with priority, allowed by local policy, when no paging is under way; the same when one without priority is, which is then stopped. -/
def pagedHow : List StepCase :=
  [([forNon3gppAccess], [connected .gpp], [pagesWith forNon3gpp]),
   ([hasPriority, priorityAllowed], [connected .gpp, pagingUnderWay], [pagesWith pagingPriority]),
   ([hasPriority, priorityAllowed, pagingUnderWay], [pagedWithPriority], [stops t3513, pagesWith pagingPriority])]

/-- If the downlink signalling or user data is pending for non-3GPP access, the AMF indicates to the lower layer that the paging is associated to non-3GPP access. If it comes with priority (downlink signalling or data associated with priority user-plane resources, or an MT SMS with priority for MPS for messaging) and local policy allows it, the network pages with paging priority; if it waits for a response to a paging sent without paging priority, it first stops T3513. -/
abbrev indicatesWithPaging : Rule (Step toReach) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase pagedHow
  demands x := x.done = true
  respected := { facts := [(forNon3gppAccess, true), (connected .gpp, false)], deed := pagesWith forNon3gpp, done := true }
  broken := { facts := [(forNon3gppAccess, true), (connected .gpp, false)], deed := pagesWith forNon3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesWithPaging.watch : Watch indicatesWithPaging where read := fun es => onlyAbout (pagedHow.flatMap (·.2.2)) (networkSteps toReach .whole es)

/-- The AMF does not indicate an association with non-3GPP access for what is pending over 3GPP access. -/
abbrev indicatesNon3gppOnlyThen : Rule (Step toReach) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot forNon3gppAccess ∧ x.concerns [pagesWith forNon3gpp]
  demands x := x.done = false
  respected := { facts := [(forNon3gppAccess, false)], deed := pagesWith forNon3gpp, done := false }
  broken := { facts := [(forNon3gppAccess, false)], deed := pagesWith forNon3gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesNon3gppOnlyThen.watch : Watch indicatesNon3gppOnlyThen where read := fun es => onlyAbout [pagesWith forNon3gpp] (networkSteps toReach .whole es)

/-- For a UE using eDRX, the network requests the lower layers to include the eDRX cycle length and paging time window length in the paging message. -/
abbrev asksEdrxParameters : Rule (Step pages) where
  sources := [⟨"24.501", "5.6.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is usesEdrx ∧ x.concerns [pagesWith edrxParameters]
  demands x := x.done = true
  respected := { facts := [(usesEdrx, true)], deed := pagesWith edrxParameters, done := true }
  broken := { facts := [(usesEdrx, true)], deed := pagesWith edrxParameters, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksEdrxParameters.watch : Watch asksEdrxParameters where read := fun es => onlyAbout [pagesWith edrxParameters] (networkSteps pages .whole es)

/-- If the pending user data is related to the voice service, and the UE and the network support the paging indication for voice services, the AMF should request the lower layer to include the Voice Service Indication. -/
abbrev shouldIndicateVoice : Rule (Step toReach) where
  sources := [⟨"24.501", "5.6.2.1"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.is (pendingIs pendingVoice) ∧ x.is supportsVoiceIndication ∧ x.is voiceIndicationOffered ∧ x.isNot (connected .gpp) ∧ x.concerns [pagesWith voiceIndication]
  demands x := x.done = true
  respected := { facts := [(pendingIs pendingVoice, true), (supportsVoiceIndication, true), (voiceIndicationOffered, true), (connected .gpp, false)], deed := pagesWith voiceIndication, done := true }
  broken := { facts := [(pendingIs pendingVoice, true), (supportsVoiceIndication, true), (voiceIndicationOffered, true), (connected .gpp, false)], deed := pagesWith voiceIndication, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldIndicateVoice.watch : Watch shouldIndicateVoice where read := fun es => onlyAbout [pagesWith voiceIndication] (networkSteps toReach .whole es)

/-- The AMF may provide the lower layer with the "allowed CAG list" and the "indication that the UE is only allowed to access 5GS via CAG cells", for the current PLMN and per equivalent PLMN. -/
abbrev mayPageWithCagList : Rule (Step pages) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.isNot hasEmergency ∧ x.concerns [pagesWith allowedCag]
  demands x := x.done = true
  respected := { facts := [(hasEmergency, false)], deed := pagesWith allowedCag, done := true }
  broken := { facts := [(hasEmergency, false)], deed := pagesWith allowedCag, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayPageWithCagList.watch : Watch mayPageWithCagList where read := fun es => onlyAbout [pagesWith allowedCag] (networkSteps pages .whole es)

/-- If there is an active emergency PDU session, the AMF does not provide them, even if available. -/
abbrev noCagListInEmergency : Rule (Step pages) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is hasEmergency ∧ x.concerns [pagesWith allowedCag]
  demands x := x.done = false
  respected := { facts := [(hasEmergency, true)], deed := pagesWith allowedCag, done := false }
  broken := { facts := [(hasEmergency, true)], deed := pagesWith allowedCag, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagListInEmergency.watch : Watch noCagListInEmergency where read := fun es => onlyAbout [pagesWith allowedCag] (networkSteps pages .whole es)

/-- Upon expiry of T3513, the network may reinitiate paging. -/
abbrev mayPageAgain : Rule (Step (expires t3513)) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.concerns [pages]
  demands x := x.done = true
  respected := { facts := [], deed := pages, done := true }
  broken := { facts := [], deed := pages, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayPageAgain.watch : Watch mayPageAgain where read := fun es => onlyAbout [pages] (networkSteps (expires t3513) .whole es)

/-- The network stops T3513 when it receives an integrity-protected response that it successfully checks, or when lower layers indicate that they received the NGAP UE context resume request or path switch request. -/
abbrev stopsT3513 : Rule (Step pagingAnswered) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.is byResume ∨ x.is integrityProtected) ∧ x.concerns [stops t3513]
  demands x := x.done = true
  respected := { facts := [(byResume, true)], deed := stops t3513, done := true }
  broken := { facts := [(byResume, true)], deed := stops t3513, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsT3513.watch : Watch stopsT3513 where read := fun es => onlyAbout [stops t3513] (networkSteps pagingAnswered .whole es)

/-- If the response is not integrity protected, or the check fails, T3513 is kept running, unless the UE is registered for emergency services, has an emergency PDU session, or the response is a REGISTRATION REQUEST for mobility and periodic registration update and a security mode control or authentication procedure performed during it has completed successfully. -/
abbrev keepsT3513 : Rule (Step pagingAnswered) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot byResume ∧ x.isNot integrityProtected ∧ x.isNot registeredForEmergency ∧ x.isNot hasEmergency ∧ ¬ ((x.is (registrationType 2) ∨ x.is (registrationType 3)) ∧ x.is securityCompleted) ∧ x.concerns [stops t3513]
  demands x := x.done = false
  respected := { facts := [(byResume, false), (integrityProtected, false), (registeredForEmergency, false), (hasEmergency, false)], deed := stops t3513, done := false }
  broken := { facts := [(byResume, false), (integrityProtected, false), (registeredForEmergency, false), (hasEmergency, false)], deed := stops t3513, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsT3513.watch : Watch keepsT3513 where read := fun es => onlyAbout [stops t3513] (networkSteps pagingAnswered .whole es)

/-! ## The UE is paged -/

/-- A paging without TMGI, for 3GPP access or, over non-3GPP access where the UE is not connected, for non-3GPP access; a paging with the TMGI of a multicast MBS session that the UE has joined. The MUSIM UE that declines the paging, and the UE with suspend indication, are apart. -/
def pagingIsAnswered : List StepCase :=
  [([], [byTmgi, declinesPaging, suspended, pagedForNon3gpp], [answersReach]),
   ([], [byTmgi, declinesPaging, suspended, connected .non], [answersReach]),
   ([byTmgi, joinedTmgi], [declinesPaging, suspended], [answersReach])]

/-- Upon reception of a paging indication, the UE initiates a service request procedure, or a registration procedure for mobility and periodic registration update. So it does if the paging identity is a TMGI that matches a multicast MBS session that it has joined. -/
abbrev answersPaging : Rule (Step isPaged) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase pagingIsAnswered
  demands x := x.done = true
  respected := { facts := [(byTmgi, false), (declinesPaging, false), (suspended, false), (pagedForNon3gpp, false)], deed := answersReach, done := true }
  broken := { facts := [(byTmgi, false), (declinesPaging, false), (suspended, false), (pagedForNon3gpp, false)], deed := answersReach, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersPaging.watch : Watch answersPaging where read := fun es => onlyAbout (pagingIsAnswered.flatMap (·.2.2)) (ueSteps isPaged .whole es)

/-- A UE in 5GMM-IDLE mode with suspend indication proceeds as 5.3.1.5 says. -/
abbrev resumesWhenPaged : Rule (Step isPaged) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is suspended ∧ x.isNot declinesPaging ∧ (x.isNot byTmgi ∨ x.is joinedTmgi) ∧ (x.isNot pagedForNon3gpp ∨ x.isNot (connected .non)) ∧ x.concerns [performs resumeHandling]
  demands x := x.done = true
  respected := { facts := [(suspended, true), (declinesPaging, false), (byTmgi, false), (pagedForNon3gpp, false)], deed := performs resumeHandling, done := true }
  broken := { facts := [(suspended, true), (declinesPaging, false), (byTmgi, false), (pagedForNon3gpp, false)], deed := performs resumeHandling, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumesWhenPaged.watch : Watch resumesWhenPaged where read := fun es => onlyAbout [performs resumeHandling] (ueSteps isPaged .whole es)

/-- The states over 3GPP access in which the UE does not answer a paging by a service request procedure over 3GPP access. A MUSIM UE that rejects the paging is apart. -/
def noServiceOver3gpp : List StepCase :=
  [([inSubstate attemptingUpdate], [usesControlPlane, declinesPaging], [(comesToSend anyServiceRequest).over .gpp]),
   ([inSubstate registeredLimited], [usesControlPlane, declinesPaging], [(comesToSend anyServiceRequest).over .gpp]),
   ([inSubstate registeredPlmnSearch], [usesControlPlane, declinesPaging], [(comesToSend anyServiceRequest).over .gpp]),
   ([inSubstate noCellAvailable], [usesControlPlane, declinesPaging], [(comesToSend anyServiceRequest).over .gpp]),
   ([inSubstate updateNeeded], [usesControlPlane, declinesPaging], [(comesToSend anyServiceRequest).over .gpp])]

/-- Without control plane CIoT 5GS optimization, the service request procedure over 3GPP access is initiated only in 5GMM-REGISTERED.NORMAL-SERVICE or 5GMM-REGISTERED.NON-ALLOWED-SERVICE. -/
abbrev answersByServiceIfNormal : Rule (Step isPaged) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noServiceOver3gpp
  demands x := x.done = false
  respected := { facts := [(inSubstate attemptingUpdate, true), (usesControlPlane, false), (declinesPaging, false)], deed := (comesToSend anyServiceRequest).over .gpp, done := false }
  broken := { facts := [(inSubstate attemptingUpdate, true), (usesControlPlane, false), (declinesPaging, false)], deed := (comesToSend anyServiceRequest).over .gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersByServiceIfNormal.watch : Watch answersByServiceIfNormal where read := fun es => onlyAbout (noServiceOver3gpp.flatMap (·.2.2)) (ueSteps isPaged .whole es)

/-- A paging with the TMGI of a session that the UE has not joined; a paging for non-3GPP access while the UE is in 5GMM-CONNECTED mode over it. -/
def pagingIsNotAnswered : List StepCase :=
  [([byTmgi], [joinedTmgi], [answersReach]),
   ([pagedForNon3gpp, connected .non], [byTmgi], [answersReach])]

/-- The UE does not respond to a paging with a TMGI that does not match a multicast MBS session that it has joined, nor to one for non-3GPP access while it is in 5GMM-CONNECTED mode over non-3GPP access. -/
abbrev doesNotAnswerPaging : Rule (Step isPaged) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩, ⟨"24.501", "5.6.2.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase pagingIsNotAnswered
  demands x := x.done = false
  respected := { facts := [(byTmgi, true), (joinedTmgi, false)], deed := answersReach, done := false }
  broken := { facts := [(byTmgi, true), (joinedTmgi, false)], deed := answersReach, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotAnswerPaging.watch : Watch doesNotAnswerPaging where read := fun es => onlyAbout (pagingIsNotAnswered.flatMap (·.2.2)) (ueSteps isPaged .whole es)

/-- A MUSIM UE may, based on its implementation, reject the paging or ignore the paging indication. -/
abbrev musimMayNotAnswer : Rule (Step isPaged) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is musimUe ∧ x.is declinesPaging ∧ x.concerns [answersReach]
  demands x := x.done = false
  respected := { facts := [(musimUe, true), (declinesPaging, true)], deed := answersReach, done := false }
  broken := { facts := [(musimUe, true), (declinesPaging, true)], deed := answersReach, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def musimMayNotAnswer.watch : Watch musimMayNotAnswer where read := fun es => onlyAbout [answersReach] (ueSteps isPaged .whole es)

/-- If the network supports the rejection of paging request and a MUSIM UE decides not to accept the paging, it may initiate a service request procedure to reject it. -/
abbrev musimMayReject : Rule (Step isPaged) where
  sources := [⟨"24.501", "5.6.2.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is musimUe ∧ x.is declinesPaging ∧ x.is pagingRejectionSupported ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = true
  respected := { facts := [(musimUe, true), (declinesPaging, true), (pagingRejectionSupported, true)], deed := comesToSend anyServiceRequest, done := true }
  broken := { facts := [(musimUe, true), (declinesPaging, true), (pagingRejectionSupported, true)], deed := comesToSend anyServiceRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def musimMayReject.watch : Watch musimMayReject where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps isPaged .whole es)

/-! ## The UE is reached while a procedure is ongoing -/

/-- The procedure ongoing over 3GPP access when the paging, or the NOTIFICATION over non-3GPP access, for 3GPP access comes. -/
def ongoingGoesOn : List StepCase :=
  [([servicePending], [], [continues serviceProcedure]),
   ([specificProcedure], [], [continues specificProcedureName])]

/-- If a paging for 3GPP access, or a NOTIFICATION over non-3GPP access with access type 3GPP access, comes while a UE-initiated 5GMM specific procedure or service request procedure is ongoing over 3GPP access, the UE proceeds with this procedure. -/
abbrev proceedsWhenReached : Rule (Step reachedMeanwhile) where
  sources := [⟨"24.501", "5.6.2.2.3"⟩, ⟨"24.501", "5.6.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ongoingGoesOn
  demands x := x.done = true
  respected := { facts := [(servicePending, true)], deed := continues serviceProcedure, done := true }
  broken := { facts := [(servicePending, true)], deed := continues serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proceedsWhenReached.watch : Watch proceedsWhenReached where read := fun es => onlyAbout (ongoingGoesOn.flatMap (·.2.2)) (ueSteps reachedMeanwhile .whole es)

/-- What had come: a paging, a NOTIFICATION. -/
def forgetsReach : List StepCase :=
  [([byPaging], [], [ignores thePaging]),
   ([], [byPaging], [ignores theNotification])]

/-- It ignores this paging, or this NOTIFICATION, once lower layers confirm the establishment of the signalling connection. If they indicate instead that the access attempt is barred, the paging or NOTIFICATION is handled as one that comes then: `answersPaging`, `answersNotificationByService` and the rules near them. -/
abbrev ignoresOnceConnected : Rule (Step establishedMeanwhile) where
  sources := [⟨"24.501", "5.6.2.2.3"⟩, ⟨"24.501", "5.6.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forgetsReach
  demands x := x.done = true
  respected := { facts := [(byPaging, true)], deed := ignores thePaging, done := true }
  broken := { facts := [(byPaging, true)], deed := ignores thePaging, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresOnceConnected.watch : Watch ignoresOnceConnected where read := fun es => onlyAbout (forgetsReach.flatMap (·.2.2)) (ueSteps establishedMeanwhile .whole es)

end FiveG.Nas
