import FiveG.Nas.Session.Vocabulary

/-! The PDU session authentication and authorization, the service-level authentication and authorization, and what the UE does at once with any 5GSM message of a network-requested procedure (24.501 6.3.1, 6.3.1A). -/
namespace FiveG.Nas

def noAuthOfEmergencyCases : List StepCase :=
  [([emergencySession], [], [initiates sessionAuthProc, initiates slaProc])]

/-- Neither the PDU session authentication and authorization nor the service-level-AA is run during or after the establishment of an emergency PDU session. -/
abbrev noAuthOfEmergency : Rule (Step wantsSessionAuth) where
  sources := [⟨"24.501", "6.3.1.1"⟩, ⟨"24.501", "6.3.1A.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noAuthOfEmergencyCases
  demands x := x.done = false
  respected := { facts := [(emergencySession, true)], deed := initiates sessionAuthProc, done := false }
  broken := { facts := [(emergencySession, true)], deed := initiates sessionAuthProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAuthOfEmergency.watch : Watch noAuthOfEmergency where read := fun es => onlyAbout (noAuthOfEmergencyCases.flatMap (·.2.2)) (networkSteps wantsSessionAuth .whole es)

def mayAuthenticateOnboardingCases : List StepCase :=
  [([registeredForOnboarding], [emergencySession], [initiates sessionAuthProc])]

/-- For a UE registered for onboarding services in SNPN, the SMF may by local policy start the PDU session authentication and authorization with a DCS or a DN-AAA server, as 33.501 I.9.2.4.1 and I.9.2.4.2 say. -/
abbrev mayAuthenticateOnboarding : Rule (Step wantsSessionAuth) where
  sources := [⟨"24.501", "6.3.1.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayAuthenticateOnboardingCases
  demands x := x.done = true
  respected := { facts := [(registeredForOnboarding, true), (emergencySession, false)], deed := initiates sessionAuthProc, done := true }
  broken := { facts := [(registeredForOnboarding, true), (emergencySession, false)], deed := initiates sessionAuthProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAuthenticateOnboarding.watch : Watch mayAuthenticateOnboarding where read := fun es => onlyAbout (mayAuthenticateOnboardingCases.flatMap (·.2.2)) (networkSteps wantsSessionAuth .whole es)

def defaultCredentialsForOnboardingCases : List StepCase :=
  [([registeredForOnboarding, smMessageIs authCommandName], [releasingIt, sessionState stateInactive, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [uses secondaryCredentials])]

/-- A UE registered for onboarding services in SNPN authenticates with its default UE credentials for secondary authentication when the network starts the procedure. -/
abbrev defaultCredentialsForOnboarding : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase defaultCredentialsForOnboardingCases
  demands x := x.done = true
  respected := { facts := [(registeredForOnboarding, true), (smMessageIs authCommandName, true), (releasingIt, false), (sessionState stateInactive, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := uses secondaryCredentials, done := true }
  broken := { facts := [(registeredForOnboarding, true), (smMessageIs authCommandName, true), (releasingIt, false), (sessionState stateInactive, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := uses secondaryCredentials, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultCredentialsForOnboarding.watch : Watch defaultCredentialsForOnboarding where read := fun es => onlyAbout (defaultCredentialsForOnboardingCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def carriesEapOutcomeCases : List StepCase :=
  [([duringEstablishment, authSucceeded], [], [carriesIn eapSuccess establishmentAcceptName]),
   ([duringEstablishment], [authSucceeded], [carriesIn eapFailure establishmentRejectName]),
   ([authSucceeded], [duringEstablishment], [initiates eapResultProc, carriesIn eapSuccess authResultName]),
   ([], [duringEstablishment, authSucceeded], [initiates nwReleaseProc, carriesIn eapFailure releaseCommandName])]

/-- The end of the DN authentication reaches the UE: during the establishment, the EAP-success in the PDU SESSION ESTABLISHMENT ACCEPT, the EAP-failure in the PDU SESSION ESTABLISHMENT REJECT; after it, the EAP-success in a PDU SESSION AUTHENTICATION RESULT of the PDU EAP result message transport procedure, the EAP-failure in the PDU SESSION RELEASE COMMAND of a network-requested release. -/
abbrev carriesEapOutcome : Rule (Step dnAuthEnds) where
  sources := [⟨"24.501", "6.3.1.1"⟩, ⟨"24.501", "6.3.1.3.1"⟩, ⟨"24.501", "6.4.1.3"⟩, ⟨"24.501", "6.4.1.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase carriesEapOutcomeCases
  demands x := x.done = true
  respected := { facts := [(duringEstablishment, true), (authSucceeded, true)], deed := carriesIn eapSuccess establishmentAcceptName, done := true }
  broken := { facts := [(duringEstablishment, true), (authSucceeded, true)], deed := carriesIn eapSuccess establishmentAcceptName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def carriesEapOutcome.watch : Watch carriesEapOutcome where read := fun es => onlyAbout (carriesEapOutcomeCases.flatMap (·.2.2)) (networkSteps dnAuthEnds .whole es)

def carriesSlaOutcomeCases : List StepCase :=
  [([duringEstablishment, authSucceeded], [], [carriesIn serviceLevelResponse establishmentAcceptName]),
   ([duringEstablishment], [authSucceeded], [carriesIn serviceLevelResponse establishmentRejectName]),
   ([authSucceeded], [duringEstablishment], [initiates nwModificationProc, carriesIn serviceLevelResponse modificationCommandName]),
   ([], [duringEstablishment, authSucceeded], [initiates nwReleaseProc, carriesIn serviceLevelResponse releaseCommandName])]

/-- The service-level-AA response reaches the UE: during the establishment, in the PDU SESSION ESTABLISHMENT ACCEPT on success, in the PDU SESSION ESTABLISHMENT REJECT otherwise; for a re-authentication of the established PDU session, in the PDU SESSION MODIFICATION COMMAND of a network-requested modification on success, in the PDU SESSION RELEASE COMMAND of a network-requested release otherwise. -/
abbrev carriesSlaOutcome : Rule (Step slaEnds) where
  sources := [⟨"24.501", "6.3.1A.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase carriesSlaOutcomeCases
  demands x := x.done = true
  respected := { facts := [(duringEstablishment, true), (authSucceeded, true)], deed := carriesIn serviceLevelResponse establishmentAcceptName, done := true }
  broken := { facts := [(duringEstablishment, true), (authSucceeded, true)], deed := carriesIn serviceLevelResponse establishmentAcceptName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def carriesSlaOutcome.watch : Watch carriesSlaOutcome where read := fun es => onlyAbout (carriesSlaOutcomeCases.flatMap (·.2.2)) (networkSteps slaEnds .whole es)

def passesSlaResponseUpCases : List StepCase :=
  [([], [], [tellsUpper serviceLevelResponse])]

/-- A service-level-AA response received in the PDU SESSION ESTABLISHMENT ACCEPT or REJECT goes to the upper layers. -/
abbrev passesSlaResponseUp : Rule (Step getsSlaResponse) where
  sources := [⟨"24.501", "6.3.1A.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesSlaResponseUpCases
  demands x := x.done = true
  respected := { facts := [], deed := tellsUpper serviceLevelResponse, done := true }
  broken := { facts := [], deed := tellsUpper serviceLevelResponse, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesSlaResponseUp.watch : Watch passesSlaResponseUp where read := fun es => onlyAbout (passesSlaResponseUpCases.flatMap (·.2.2)) (ueSteps getsSlaResponse .whole es)

def infiniteEapRetransmissionCases : List StepCase :=
  [([], [], [setsSm authenticatorTimer "infinite"])]

/-- The SMF gives its authenticator retransmission timer of RFC 3748 4.3 an infinite value: the transport of 6.3.1.2 is reliable, the EAP layer repeats nothing. -/
abbrev infiniteEapRetransmission : Rule (Step hasEapRequest) where
  sources := [⟨"24.501", "6.3.1.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase infiniteEapRetransmissionCases
  demands x := x.done = true
  respected := { facts := [], deed := setsSm authenticatorTimer "infinite", done := true }
  broken := { facts := [], deed := setsSm authenticatorTimer "infinite", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def infiniteEapRetransmission.watch : Watch infiniteEapRetransmission where read := fun es => onlyAbout (infiniteEapRetransmissionCases.flatMap (·.2.2)) (networkSteps hasEapRequest .whole es)

def sendsAuthCommandCases : List StepCase :=
  [([], [], [setsSm (fieldOf authCommandName "EAP message") eapRequest, sendsSmMessage authCommandName, starts t3590])]

/-- To carry an EAP-request, the SMF builds a PDU SESSION AUTHENTICATION COMMAND with the EAP-request in its EAP message IE, sends it and starts T3590. -/
abbrev sendsAuthCommand : Rule (Step hasEapRequest) where
  sources := [⟨"24.501", "6.3.1.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase sendsAuthCommandCases
  demands x := x.done = true
  respected := { facts := [], deed := setsSm (fieldOf authCommandName "EAP message") eapRequest, done := true }
  broken := { facts := [], deed := setsSm (fieldOf authCommandName "EAP message") eapRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsAuthCommand.watch : Watch sendsAuthCommand where read := fun es => onlyAbout (sendsAuthCommandCases.flatMap (·.2.2)) (networkSteps hasEapRequest .whole es)

def passesDnMessageUpCases : List StepCase :=
  [([smMessageIs authCommandName], [releasingIt, sessionState stateInactive, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [tellsUpper eapReceived]),
   ([smMessageIs authResultName], [releasingIt, sessionState stateInactive, smMessageIs authCommandName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [tellsUpper eapReceived]),
   ([smMessageIs slaCommandName], [releasingIt, sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName], [tellsUpper slaPayloadReceived])]

/-- The EAP message of a PDU SESSION AUTHENTICATION COMMAND or RESULT, the service-level-AA payload of a SERVICE-LEVEL AUTHENTICATION COMMAND, goes to the upper layers. Beside this and the stop of the back-off timers, the 5GSM layer of the UE takes no part in the procedure. -/
abbrev passesDnMessageUp : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.1.2.1"⟩, ⟨"24.501", "6.3.1.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesDnMessageUpCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs authCommandName, true), (releasingIt, false), (sessionState stateInactive, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := tellsUpper eapReceived, done := true }
  broken := { facts := [(smMessageIs authCommandName, true), (releasingIt, false), (sessionState stateInactive, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := tellsUpper eapReceived, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesDnMessageUp.watch : Watch passesDnMessageUp where read := fun es => onlyAbout (passesDnMessageUpCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def sendsAuthCompleteCases : List StepCase :=
  [([], [], [setsSm (fieldOf authCompleteName "EAP message") eapResponse, transportsSm authCompleteName])]

/-- To an EAP-response of the upper layers, the UE answers with a PDU SESSION AUTHENTICATION COMPLETE that carries it in its EAP message IE, transported with the PDU session ID by the NAS transport of 5.4.5. -/
abbrev sendsAuthComplete : Rule (Step getsEapResponse) where
  sources := [⟨"24.501", "6.3.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sendsAuthCompleteCases
  demands x := x.done = true
  respected := { facts := [], deed := setsSm (fieldOf authCompleteName "EAP message") eapResponse, done := true }
  broken := { facts := [], deed := setsSm (fieldOf authCompleteName "EAP message") eapResponse, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsAuthComplete.watch : Watch sendsAuthComplete where read := fun es => onlyAbout (sendsAuthCompleteCases.flatMap (·.2.2)) (ueSteps getsEapResponse .whole es)

def endsAuthRoundCases : List StepCase :=
  [([smMessageIs authCompleteName], [smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [stops t3590, givesEapToDn]),
   ([smMessageIs slaCompleteName], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName], [stops t3594, givesSlaToDn])]

/-- At a PDU SESSION AUTHENTICATION COMPLETE the SMF stops T3590 and gives the EAP message to the DN or handles it itself; at a SERVICE-LEVEL AUTHENTICATION COMPLETE it stops T3594 and gives the payload to the DN. -/
abbrev endsAuthRound : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.3.1.2.2"⟩, ⟨"24.501", "6.3.1A.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase endsAuthRoundCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs authCompleteName, true), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := stops t3590, done := true }
  broken := { facts := [(smMessageIs authCompleteName, true), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := stops t3590, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsAuthRound.watch : Watch endsAuthRound where read := fun es => onlyAbout (endsAuthRoundCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

def releaseRequestWinsCases : List StepCase :=
  [([smMessageIs releaseRequestName, authenticatingIt], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [aborts sessionAuthProc, continues ueReleaseProc]),
   ([smMessageIs releaseRequestName, modifyingIt], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [aborts nwModificationProc, continues ueReleaseProc])]

/-- A PDU SESSION RELEASE REQUEST for the PDU session that the SMF is having authenticated, or is modifying, aborts the PDU session authentication and authorization, or the network-requested modification; the UE-requested release goes on. -/
abbrev releaseRequestWins : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.3.1.2.3"⟩, ⟨"24.501", "6.3.2.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase releaseRequestWinsCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseRequestName, true), (authenticatingIt, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := aborts sessionAuthProc, done := true }
  broken := { facts := [(smMessageIs releaseRequestName, true), (authenticatingIt, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := aborts sessionAuthProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseRequestWins.watch : Watch releaseRequestWins where read := fun es => onlyAbout (releaseRequestWinsCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

def answersInactiveSessionCases : List StepCase :=
  [([smMessageIs authCommandName, sessionState stateInactive], [smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [comesToAnswer smStatusName 43]),
   ([smMessageIs authResultName, sessionState stateInactive], [smMessageIs authCommandName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [comesToAnswer smStatusName 43]),
   ([smMessageIs modificationCommandName, sessionState stateInactive], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [comesToAnswer smStatusName 43, givesReceivedSession]),
   ([smMessageIs releaseCommandName, sessionState stateInactive], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [comesToAnswer smStatusName 43, givesReceivedSession])]

/-- A PDU SESSION AUTHENTICATION COMMAND, a PDU SESSION AUTHENTICATION RESULT, a PDU SESSION MODIFICATION COMMAND or a PDU SESSION RELEASE COMMAND naming a PDU session in state PDU SESSION INACTIVE is answered with a 5GSM STATUS of cause #43; for the last two, in an UL NAS TRANSPORT that carries the PDU session ID received, as 5.4.5 says. -/
abbrev answersInactiveSession : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.1.2.4"⟩, ⟨"24.501", "6.3.1.3.2"⟩, ⟨"24.501", "6.3.2.6"⟩, ⟨"24.501", "6.3.3.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase answersInactiveSessionCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs authCommandName, true), (sessionState stateInactive, true), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := comesToAnswer smStatusName 43, done := true }
  broken := { facts := [(smMessageIs authCommandName, true), (sessionState stateInactive, true), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := comesToAnswer smStatusName 43, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersInactiveSession.watch : Watch answersInactiveSession where read := fun es => onlyAbout (answersInactiveSessionCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def ignoresDuringOwnReleaseCases : List StepCase :=
  [([smMessageIs authCommandName, releasingIt], [smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [ignores theMessage, continues ueReleaseProc]),
   ([smMessageIs authResultName, releasingIt], [smMessageIs authCommandName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [ignores theMessage, continues ueReleaseProc]),
   ([smMessageIs slaCommandName, releasingIt], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName], [ignores theMessage, continues ueReleaseProc])]

/-- A PDU SESSION AUTHENTICATION COMMAND, a PDU SESSION AUTHENTICATION RESULT or a SERVICE-LEVEL AUTHENTICATION COMMAND for the PDU session whose release the UE requested is ignored; the UE-requested release goes on. -/
abbrev ignoresDuringOwnRelease : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.1.2.4"⟩, ⟨"24.501", "6.3.1.3.2"⟩, ⟨"24.501", "6.3.1A.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ignoresDuringOwnReleaseCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs authCommandName, true), (releasingIt, true), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := ignores theMessage, done := true }
  broken := { facts := [(smMessageIs authCommandName, true), (releasingIt, true), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := ignores theMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresDuringOwnRelease.watch : Watch ignoresDuringOwnRelease where read := fun es => onlyAbout (ignoresDuringOwnReleaseCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def sendsAuthResultCases : List StepCase :=
  [([], [], [setsSm (fieldOf authResultName "EAP message") eapSuccess, sendsSmMessage authResultName])]

/-- The SMF sends a PDU SESSION AUTHENTICATION RESULT with the EAP-success of the DN in its EAP message IE. -/
abbrev sendsAuthResult : Rule (Step hasEapSuccess) where
  sources := [⟨"24.501", "6.3.1.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase sendsAuthResultCases
  demands x := x.done = true
  respected := { facts := [], deed := setsSm (fieldOf authResultName "EAP message") eapSuccess, done := true }
  broken := { facts := [], deed := setsSm (fieldOf authResultName "EAP message") eapSuccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsAuthResult.watch : Watch sendsAuthResult where read := fun es => onlyAbout (sendsAuthResultCases.flatMap (·.2.2)) (networkSteps hasEapSuccess .whole es)

def sendsSlaCommandCases : List StepCase :=
  [([], [], [setsSm (fieldOf slaCommandName slaaContainer) "payload of the DN", sendsSmMessage slaCommandName, starts t3594]),
   ([withPayloadType], [], [setsSm payloadTypeGiven "the payload type of the DN"])]

/-- The SMF sends a SERVICE-LEVEL AUTHENTICATION COMMAND with the payload of the DN in its Service-level-AA container IE, and starts T3594; with the payload type of the DN if the DN gave one. -/
abbrev sendsSlaCommand : Rule (Step hasSlaPayload) where
  sources := [⟨"24.501", "6.3.1A.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase sendsSlaCommandCases
  demands x := x.done = true
  respected := { facts := [], deed := setsSm (fieldOf slaCommandName slaaContainer) "payload of the DN", done := true }
  broken := { facts := [], deed := setsSm (fieldOf slaCommandName slaaContainer) "payload of the DN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsSlaCommand.watch : Watch sendsSlaCommand where read := fun es => onlyAbout (sendsSlaCommandCases.flatMap (·.2.2)) (networkSteps hasSlaPayload .whole es)

def noSlaPayloadTypeOtherwiseCases : List StepCase :=
  [([], [withPayloadType], [setsSm payloadTypeGiven "the payload type of the DN"])]

/-- Without a payload type of the DN, the command has none. -/
abbrev noSlaPayloadTypeOtherwise : Rule (Step hasSlaPayload) where
  sources := [⟨"24.501", "6.3.1A.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noSlaPayloadTypeOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(withPayloadType, false)], deed := setsSm payloadTypeGiven "the payload type of the DN", done := false }
  broken := { facts := [(withPayloadType, false)], deed := setsSm payloadTypeGiven "the payload type of the DN", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlaPayloadTypeOtherwise.watch : Watch noSlaPayloadTypeOtherwise where read := fun es => onlyAbout (noSlaPayloadTypeOtherwiseCases.flatMap (·.2.2)) (networkSteps hasSlaPayload .whole es)

def sendsSlaCompleteCases : List StepCase :=
  [([], [], [setsSm (fieldOf slaCompleteName slaaContainer) "payload of the upper layers", transportsSm slaCompleteName]),
   ([withPayloadType], [], [setsSm payloadTypeGiven "the payload type received"])]

/-- With a payload of the upper layers, the UE transports a SERVICE-LEVEL AUTHENTICATION COMPLETE that carries it, by the NAS transport of 5.4.5; with the payload type received in the command, if one was. -/
abbrev sendsSlaComplete : Rule (Step getsSlaPayload) where
  sources := [⟨"24.501", "6.3.1A.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sendsSlaCompleteCases
  demands x := x.done = true
  respected := { facts := [], deed := setsSm (fieldOf slaCompleteName slaaContainer) "payload of the upper layers", done := true }
  broken := { facts := [], deed := setsSm (fieldOf slaCompleteName slaaContainer) "payload of the upper layers", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsSlaComplete.watch : Watch sendsSlaComplete where read := fun es => onlyAbout (sendsSlaCompleteCases.flatMap (·.2.2)) (ueSteps getsSlaPayload .whole es)

def noSlaPayloadTypeBackCases : List StepCase :=
  [([], [withPayloadType], [setsSm payloadTypeGiven "the payload type received"])]

/-- Without a payload type in the command, the complete has none. -/
abbrev noSlaPayloadTypeBack : Rule (Step getsSlaPayload) where
  sources := [⟨"24.501", "6.3.1A.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noSlaPayloadTypeBackCases
  demands x := x.done = false
  respected := { facts := [(withPayloadType, false)], deed := setsSm payloadTypeGiven "the payload type received", done := false }
  broken := { facts := [(withPayloadType, false)], deed := setsSm payloadTypeGiven "the payload type received", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlaPayloadTypeBack.watch : Watch noSlaPayloadTypeBack where read := fun es => onlyAbout (noSlaPayloadTypeBackCases.flatMap (·.2.2)) (ueSteps getsSlaPayload .whole es)

end FiveG.Nas
