import FiveG.Nas.Session.Authorization
import FiveG.Nas.Story

/-! The subjects of the PDU session authentication and authorization, the service-level authentication and authorization, and what the UE does at once with any 5GSM message of a network-requested procedure (24.501 6.3.1, 6.3.1A). -/
namespace FiveG.Nas

def au1Scenario : List Event :=
  story 1000 "Auar0x0" (know [isNetwork, emergencySession] ++ on wantsSessionAuth [] [initiates sessionAuthProc, initiates slaProc] ++ ends)
  ++   story 2000 "Auar1x0" (know [isNetwork, registeredForOnboarding] ++ lack [emergencySession] ++ on wantsSessionAuth [initiates sessionAuthProc] ++ ends)
  ++   story 3000 "Auar2x0" (know [isUe, registeredForOnboarding, smMessageIs authCommandName] ++ lack [releasingIt, sessionState stateInactive, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName] ++ on getsNetworkSm [uses secondaryCredentials] ++ ends)
  ++   story 4000 "Auar3x0" (know [isNetwork, duringEstablishment, authSucceeded] ++ on dnAuthEnds [carriesIn eapSuccess establishmentAcceptName] ++ ends)
  ++   story 4100 "Auar3x1" (know [isNetwork, duringEstablishment] ++ lack [authSucceeded] ++ on dnAuthEnds [carriesIn eapFailure establishmentRejectName] ++ ends)
  ++   story 4200 "Auar3x2" (know [isNetwork, authSucceeded] ++ lack [duringEstablishment] ++ on dnAuthEnds [initiates eapResultProc, carriesIn eapSuccess authResultName] ++ ends)
  ++   story 4300 "Auar3x3" (know [isNetwork] ++ lack [duringEstablishment, authSucceeded] ++ on dnAuthEnds [initiates nwReleaseProc, carriesIn eapFailure releaseCommandName] ++ ends)
  ++   story 5000 "Auar4x0" (know [isNetwork, duringEstablishment, authSucceeded] ++ on slaEnds [carriesIn serviceLevelResponse establishmentAcceptName] ++ ends)
  ++   story 5100 "Auar4x1" (know [isNetwork, duringEstablishment] ++ lack [authSucceeded] ++ on slaEnds [carriesIn serviceLevelResponse establishmentRejectName] ++ ends)
  ++   story 5200 "Auar4x2" (know [isNetwork, authSucceeded] ++ lack [duringEstablishment] ++ on slaEnds [initiates nwModificationProc, carriesIn serviceLevelResponse modificationCommandName] ++ ends)
  ++   story 5300 "Auar4x3" (know [isNetwork] ++ lack [duringEstablishment, authSucceeded] ++ on slaEnds [initiates nwReleaseProc, carriesIn serviceLevelResponse releaseCommandName] ++ ends)
  ++   story 6000 "Auar5x0" (know [isUe] ++ on getsSlaResponse [tellsUpper serviceLevelResponse] ++ ends)
  ++   story 7000 "Auar6x0" (know [isNetwork] ++ on hasEapRequest [setsSm authenticatorTimer "infinite"] ++ ends)
  ++   story 8000 "Auar7x0" (know [isNetwork] ++ on hasEapRequest [setsSm (fieldOf authCommandName "EAP message") eapRequest, sendsSmMessage authCommandName, starts t3590] ++ ends)

def au1Subject : Subject where
  title := "5GSM: authentication and authorization by the DN, part 1"
  members := [⟨noAuthOfEmergency.watch⟩, ⟨mayAuthenticateOnboarding.watch⟩, ⟨defaultCredentialsForOnboarding.watch⟩, ⟨carriesEapOutcome.watch⟩, ⟨carriesSlaOutcome.watch⟩, ⟨passesSlaResponseUp.watch⟩, ⟨infiniteEapRetransmission.watch⟩, ⟨sendsAuthCommand.watch⟩]
  scenario := au1Scenario
  together := Or.inr (by decide +kernel)

def au2Scenario : List Event :=
  story 1000 "Aubr0x0" (know [isUe, smMessageIs authCommandName] ++ lack [releasingIt, sessionState stateInactive, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName] ++ on getsNetworkSm [tellsUpper eapReceived] ++ ends)
  ++   story 1100 "Aubr0x1" (know [isUe, smMessageIs authResultName] ++ lack [releasingIt, sessionState stateInactive, smMessageIs authCommandName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName] ++ on getsNetworkSm [tellsUpper eapReceived] ++ ends)
  ++   story 1200 "Aubr0x2" (know [isUe, smMessageIs slaCommandName] ++ lack [releasingIt, sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName] ++ on getsNetworkSm [tellsUpper slaPayloadReceived] ++ ends)
  ++   story 2000 "Aubr1x0" (know [isUe] ++ on getsEapResponse [setsSm (fieldOf authCompleteName "EAP message") eapResponse, transportsSm authCompleteName] ++ ends)
  ++   story 3000 "Aubr2x0" (know [isNetwork, smMessageIs authCompleteName] ++ lack [smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [stops t3590, givesEapToDn] ++ ends)
  ++   story 3100 "Aubr2x1" (know [isNetwork, smMessageIs slaCompleteName] ++ lack [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName] ++ on getsUeSm [stops t3594, givesSlaToDn] ++ ends)
  ++   story 4000 "Aubr3x0" (know [isNetwork, smMessageIs releaseRequestName, authenticatingIt] ++ lack [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [aborts sessionAuthProc, continues ueReleaseProc] ++ ends)
  ++   story 4100 "Aubr3x1" (know [isNetwork, smMessageIs releaseRequestName, modifyingIt] ++ lack [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs remoteReportName, smMessageIs slaCompleteName] ++ on getsUeSm [aborts nwModificationProc, continues ueReleaseProc] ++ ends)
  ++   story 5000 "Aubr4x0" (know [isUe, smMessageIs authCommandName, sessionState stateInactive] ++ lack [smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName] ++ on getsNetworkSm [comesToAnswer smStatusName 43] ++ ends)
  ++   story 5100 "Aubr4x1" (know [isUe, smMessageIs authResultName, sessionState stateInactive] ++ lack [smMessageIs authCommandName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName] ++ on getsNetworkSm [comesToAnswer smStatusName 43] ++ ends)
  ++   story 5200 "Aubr4x2" (know [isUe, smMessageIs modificationCommandName, sessionState stateInactive] ++ lack [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName] ++ on getsNetworkSm [comesToAnswer smStatusName 43, givesReceivedSession] ++ ends)
  ++   story 5300 "Aubr4x3" (know [isUe, smMessageIs releaseCommandName, sessionState stateInactive] ++ lack [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName] ++ on getsNetworkSm [comesToAnswer smStatusName 43, givesReceivedSession] ++ ends)
  ++   story 6000 "Aubr5x0" (know [isUe, smMessageIs authCommandName, releasingIt] ++ lack [smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName] ++ on getsNetworkSm [ignores theMessage, continues ueReleaseProc] ++ ends)
  ++   story 6100 "Aubr5x1" (know [isUe, smMessageIs authResultName, releasingIt] ++ lack [smMessageIs authCommandName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName] ++ on getsNetworkSm [ignores theMessage, continues ueReleaseProc] ++ ends)
  ++   story 6200 "Aubr5x2" (know [isUe, smMessageIs slaCommandName, releasingIt] ++ lack [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName] ++ on getsNetworkSm [ignores theMessage, continues ueReleaseProc] ++ ends)
  ++   story 7000 "Aubr6x0" (know [isNetwork] ++ on hasEapSuccess [setsSm (fieldOf authResultName "EAP message") eapSuccess, sendsSmMessage authResultName] ++ ends)

def au2Subject : Subject where
  title := "5GSM: authentication and authorization by the DN, part 2"
  members := [⟨passesDnMessageUp.watch⟩, ⟨sendsAuthComplete.watch⟩, ⟨endsAuthRound.watch⟩, ⟨releaseRequestWins.watch⟩, ⟨answersInactiveSession.watch⟩, ⟨ignoresDuringOwnRelease.watch⟩, ⟨sendsAuthResult.watch⟩]
  scenario := au2Scenario
  together := Or.inr (by decide +kernel)

def au3Scenario : List Event :=
  story 1000 "Aucr0x0" (know [isNetwork] ++ on hasSlaPayload [setsSm (fieldOf slaCommandName slaaContainer) "payload of the DN", sendsSmMessage slaCommandName, starts t3594] ++ ends)
  ++   story 1100 "Aucr0x1" (know [isNetwork, withPayloadType] ++ on hasSlaPayload [setsSm payloadTypeGiven "the payload type of the DN"] ++ ends)
  ++   story 2000 "Aucr1x0" (know [isNetwork] ++ lack [withPayloadType] ++ on hasSlaPayload [] [setsSm payloadTypeGiven "the payload type of the DN"] ++ ends)
  ++   story 3000 "Aucr2x0" (know [isUe] ++ on getsSlaPayload [setsSm (fieldOf slaCompleteName slaaContainer) "payload of the upper layers", transportsSm slaCompleteName] ++ ends)
  ++   story 3100 "Aucr2x1" (know [isUe, withPayloadType] ++ on getsSlaPayload [setsSm payloadTypeGiven "the payload type received"] ++ ends)
  ++   story 4000 "Aucr3x0" (know [isUe] ++ lack [withPayloadType] ++ on getsSlaPayload [] [setsSm payloadTypeGiven "the payload type received"] ++ ends)

def au3Subject : Subject where
  title := "5GSM: authentication and authorization by the DN, part 3"
  members := [⟨sendsSlaCommand.watch⟩, ⟨noSlaPayloadTypeOtherwise.watch⟩, ⟨sendsSlaComplete.watch⟩, ⟨noSlaPayloadTypeBack.watch⟩]
  scenario := au3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
