import FiveG.Nas.ConfigurationSubjects
import FiveG.Nas.Notification

/-! The subjects of the paging and of the notification (24.501 5.6.2, 5.6.3, 8.2.23, 8.2.24): rules that hold together, and a course of events where all are at work. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-- UEs that the network pages: for voice with priority; with eDRX and an emergency PDU session; ahead of the window; for an SMS. -/
def networkPagesScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, registered .gpp, supportsVoiceIndication, voiceIndicationOffered, hasPriority, priorityAllowed]
    ++ lack [connected .gpp, connected .non, pagingUnderWay, integrityProtected, registeredForEmergency]
    ++ on (isToReach pendingVoice) [pages, starts t3513, pagesWith voiceIndication, pagesWith pagingPriority, pagesWith allowedCag] [pages.over .non, pagesWith forNon3gpp]
    ++ ends
    ++ on (receives .gpp (serviceRequest 2)) [] [stops t3513]
    ++ on (expires t3513) [pages, starts t3513]
    ++ on (resumeRequested) [stops t3513]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, registered .gpp, usesEdrx, windowOpen]
    ++ lack [connected .gpp, connected .non]
    ++ know ([emergencySession].map (·.of (session 5)))
    ++ on (isToReach pendingMm) [pages, starts t3513, pagesWith edrxParameters] [pagesWith allowedCag]
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork, registered .gpp, usesEdrx, longCycle]
    ++ lack [connected .gpp, connected .non, windowOpen]
    ++ on (isToReach pendingSm) [pagesWith aheadOfWindow]
    ++ ends)
  ++ story 4000 "NW4" (know [isNetwork]
    ++ lack [connected .gpp]
    ++ on (isToReach pendingSms) [pages, starts t3513]
    ++ ends)

def networkPagesSubject : Subject where
  title := "NAS: paging, the network"
  members := [⟨pagesIdleUe.watch⟩, ⟨pagesAheadOfWindow.watch⟩, ⟨mayPageForSms.watch⟩, ⟨pagesOver3gppOnly.watch⟩, ⟨startsT3513.watch⟩,
    ⟨indicatesWithPaging.watch⟩, ⟨indicatesNon3gppOnlyThen.watch⟩, ⟨asksEdrxParameters.watch⟩, ⟨shouldIndicateVoice.watch⟩, ⟨mayPageWithCagList.watch⟩,
    ⟨noCagListInEmergency.watch⟩, ⟨mayPageAgain.watch⟩, ⟨stopsT3513.watch⟩, ⟨keepsT3513.watch⟩, ⟨noVoiceNotification.watch⟩]
  scenario := networkPagesScenario
  together := Or.inr (by decide +kernel)

/-- UEs that restrict their paging, or have no use for it; voice service of a MUSIM UE. -/
def networkReachesNotScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, registered .gpp, restrictionIs 1]
    ++ lack [restrictionIs 0, connected .gpp, connected .non]
    ++ on (isToReach pendingData) [] [pages]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, registered .gpp, connected .non, restrictionIs 2]
    ++ lack [restrictionIs 0, connected .gpp]
    ++ on (isToReach pendingData) []
    ++ ends)
  ++ story 3000 "NW3" (know [isNetwork, onlyControlPlaneSessions, connected .gpp]
    ++ lack [connected .non]
    ++ on ((isToReach pendingData).over .non) []
    ++ ends)
  ++ story 4000 "NW4" (know [isNetwork]
    ++ lack [connected .gpp, connected .non]
    ++ on ((isToReach pendingData).over .non) [pages, starts t3513, pagesWith forNon3gpp]
    ++ ends)
  ++ story 5000 "NW5" (know [isNetwork, registered .gpp, connected .non, supportsVoiceIndication, voiceIndicationOffered]
    ++ lack [connected .gpp]
    ++ on (isToReach pendingVoice) []
    ++ ends)

def networkReachesNotSubject : Subject where
  title := "NAS: paging and notification, what the network does not do"
  members := [⟨shouldRespectRestriction.watch⟩, ⟨doesNotReachInVain.watch⟩]
  scenario := networkReachesNotScenario
  together := Or.inr (by decide +kernel)

/-- NOTIFICATIONs over 3GPP access, one that the UE answers, one that it does not. -/
def networkNotifiesScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, connected .gpp, noUserPlaneNeeded]
    ++ lack [connected .non]
    ++ on ((isToReach pendingData).over .non) [sends .gpp (notification .non), starts t3565]
    ++ ends
    ++ on (receives .gpp (serviceRequest 2)) [stops t3565, continues serviceProcedure, performs notAcceptedNotice]
    ++ ends)
  ++ story 2000 "NW2" (know [isNetwork, connected .gpp]
    ++ lack [connected .non]
    ++ on ((isToReach pendingSm).over .non) [sends .gpp (notification .non), starts t3565]
    ++ ends
    ++ on (expires t3565) [sends .gpp (notification .non), starts t3565]
    ++ ends
    ++ on (expires t3565) [sends .gpp (notification .non), starts t3565]
    ++ ends
    ++ on (expires t3565) [sends .gpp (notification .non), starts t3565]
    ++ ends
    ++ on (expires t3565) [sends .gpp (notification .non), starts t3565]
    ++ ends
    ++ on (expires t3565) [aborts notificationProcedure, performs unreachableNotice, entersIdle.over .gpp] [starts t3565]
    ++ ends)

def networkNotifiesSubject : Subject where
  title := "NAS: notification, the network"
  members := [⟨notifiesOver3gpp.watch⟩, ⟨notifiesAboutOther.watch⟩, ⟨startsT3565.watch⟩, ⟨endsNotification.watch⟩, ⟨shouldTellSmf.watch⟩,
    ⟨shouldTellUnreachable.watch⟩, ⟨mayGiveUp.watch⟩, ⟨notificationDirection.watch⟩, ⟨notificationContent.watch⟩]
  scenario := networkNotifiesScenario
  together := Or.inr (by decide +kernel)

/-- A NOTIFICATION over non-3GPP access, and a NOTIFICATION RESPONSE with inactive PDU sessions. -/
def networkIsAnsweredScenario : List Event :=
  story 1000 "NW1" (know [isNetwork, registered .gpp, connected .non]
    ++ lack [connected .gpp]
    ++ know ([sessionOn .gpp, inMulticast].map (·.of (session 5)))
    ++ lack ([maSession].map (·.of (session 5)))
    ++ know ([sessionOn .gpp, sessionOn .non, maSession].map (·.of (session 6)))
    ++ know ([sessionOn .gpp].map (·.of (session 7)))
    ++ on (isToReach pendingData) [sends .non (notification .gpp), starts t3565]
    ++ ends
    ++ on (receives .non (notificationResponse (tlv 0x50 [0x80, 0]))) [stops t3565, performs unreachableNotice, (releases).of (session 5), (asksSmfRelease).of (session 5), (leavesMulticast).of (session 5), (releasesUserPlane .gpp).of (session 6), (asksSmfUserPlaneRelease .gpp).of (session 6)] [(releases).of (session 7), (releases).of (session 6)]
    ++ ends)

def networkIsAnsweredSubject : Subject where
  title := "NAS: notification, the NOTIFICATION RESPONSE in the network"
  members := [⟨notifiesOverNon3gpp.watch⟩, ⟨requestReleasesSessions.watch⟩, ⟨requestFreesUserPlane.watch⟩, ⟨requestKeepsSessions.watch⟩, ⟨smfRemovesFromMulticast.watch⟩]
  scenario := networkIsAnsweredScenario
  together := Or.inr (by decide +kernel)

/-- UEs that are paged, in each state; those that need not answer. -/
def ueIsPagedScenario : List Event :=
  story 1000 "UE1" (know [isUe, inSubstate registeredNormal]
    ++ lack [connected .gpp]
    ++ on (isPagedFor .gpp) [sends .gpp (serviceRequest 2)]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, suspended]
    ++ on (isPagedFor .gpp) [performs resumeHandling]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, inSubstate attemptingUpdate]
    ++ lack [usesControlPlane, declinesPaging]
    ++ on (isPagedFor .gpp) [sends .gpp (registrationRequest 2 gutiExample)]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, connected .non]
    ++ on (isPagedFor .non) []
    ++ ends)
  ++ story 5000 "UE5" (know [isUe]
    ++ lack [joinedTmgi]
    ++ on (isPagedByTmgi) []
    ++ ends)
  ++ story 6000 "UE6" (know [isUe, musimUe, declinesPaging, pagingRejectionSupported]
    ++ on (isPagedFor .gpp) []
    ++ ends
    ++ on (isPagedFor .gpp) [sends .gpp (serviceRequest 0 (tlv 0x29 [2]))]
    ++ ends)
  ++ story 7000 "UE7" (know [isUe]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0)]
    ++ on (isPagedFor .gpp) [continues serviceProcedure]
    ++ on (connectionEstablished) [ignores thePaging]
    ++ ends)

def ueIsPagedSubject : Subject where
  title := "NAS: paging, the UE"
  members := [⟨answersPaging.watch⟩, ⟨resumesWhenPaged.watch⟩, ⟨answersByServiceIfNormal.watch⟩, ⟨doesNotAnswerPaging.watch⟩, ⟨musimMayNotAnswer.watch⟩,
    ⟨musimMayReject.watch⟩, ⟨proceedsWhenReached.watch⟩, ⟨ignoresOnceConnected.watch⟩]
  scenario := ueIsPagedScenario
  together := Or.inr (by decide +kernel)

/-- UEs that are notified, in each state; those that cannot answer otherwise. -/
def ueIsNotifiedScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ [(.deed, starts t3346)]
    ++ on (receives .gpp (notification .non)) [stops t3346, sends .gpp (serviceRequest 2)]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, inSubstate registeredNonAllowed]
    ++ on (receives .non (notification .gpp)) [sends .gpp (serviceRequest 2)]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, inSubstate attemptingUpdate]
    ++ on (receives .non (notification .gpp)) [sends .gpp (registrationRequest 2 gutiExample)]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, suspended]
    ++ on (receives .non (notification .gpp)) [performs resumeHandling]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe, inSubstate noCellAvailable, releasedOver3gpp]
    ++ know ([sessionOn .gpp].map (·.of (session 5)))
    ++ know ([sessionOn .non, maSession].map (·.of (session 6)))
    ++ lack ([sessionOn .gpp].map (·.of (session 6)))
    ++ on (receives .non (notification .gpp)) [sends .non (notificationResponse (tlv 0x50 [0x20, 0]))]
    ++ ends)
  ++ story 6000 "UE6" (know [isUe, unavailabilityActive]
    ++ on (receives .non (notification .gpp)) [sends .non (notificationResponse)]
    ++ ends)

def ueIsNotifiedSubject : Subject where
  title := "NAS: notification, the UE"
  members := [⟨answersNotificationByService.watch⟩, ⟨resumesWhenNotified.watch⟩, ⟨respondsWhenUnable.watch⟩, ⟨answersOnlySo.watch⟩, ⟨givesStatusInResponse.watch⟩,
    ⟨mayGiveStatus.watch⟩, ⟨tellsSessionsOf3gpp.watch⟩, ⟨stopsT3346WhenReached.watch⟩, ⟨notificationResponseDirection.watch⟩, ⟨notificationResponseMandatory.watch⟩,
    ⟨notificationResponseOptional.watch⟩]
  scenario := ueIsNotifiedScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
