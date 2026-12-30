import FiveG.Nas.CommonReading

/-! What the primary authentication, the security mode control, the identification and the network slice-specific authentication and authorization have in common (24.501 5.4.1, 5.4.2, 5.4.3, 5.4.7): their start, their timers, what overtakes them, their failures. The expiry of T3560, T3570 and T3575 is in `NetworkCompletion`, with that of the other timers of the network. -/
namespace FiveG.Nas

/-! ## Start and end in the network -/

/-- The procedure and its first message. -/
def initiatesCommonCases : List StepCase :=
  [([toInitiate securityModeControl], [], [comesToSend securityCommandName]),
   ([toInitiate identificationProcedure], [], [comesToSend identityRequestName]),
   ([toInitiate primaryAuthentication], [], [comesToSend authenticationRequestName])]

/-- The AMF initiates the security mode control procedure by sending a SECURITY MODE COMMAND, the identification procedure by sending an IDENTITY REQUEST, the primary authentication and key agreement procedure, EAP based or 5G AKA based, by sending an AUTHENTICATION REQUEST. -/
abbrev initiatesCommon : Rule (Step initiation) where
  sources := [⟨"24.501", "5.4.2.2"⟩, ⟨"24.501", "5.4.3.2"⟩, ⟨"24.501", "5.4.1.2.4.1"⟩, ⟨"24.501", "5.4.1.3.1"⟩, ⟨"24.501", "5.4.1.3.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase initiatesCommonCases
  demands x := x.done = true
  respected := { facts := [(toInitiate securityModeControl, true)], deed := comesToSend securityCommandName, done := true }
  broken := { facts := [(toInitiate securityModeControl, true)], deed := comesToSend securityCommandName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initiatesCommon.watch : Watch initiatesCommon where read := commonAbout (initiatesCommonCases.flatMap (·.2.2)) isNetwork initiation

/-- The message sent and its timer. -/
def startsGuardTimerCases : List StepCase :=
  [([messageIs securityCommandName], [], [starts t3560]),
   ([messageIs identityRequestName], [], [starts t3570]),
   ([messageIs nssaaCommandName], [], [starts t3575]),
   ([messageIs authenticationRequestName], [], [starts t3560])]

/-- With the SECURITY MODE COMMAND and the AUTHENTICATION REQUEST the AMF starts T3560, with the IDENTITY REQUEST T3570, with the NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND T3575 for the S-NSSAI. -/
abbrev startsGuardTimer : Rule (Step sendsCommonRequest) where
  sources := [⟨"24.501", "5.4.2.2"⟩, ⟨"24.501", "5.4.3.2"⟩, ⟨"24.501", "5.4.7.2.1"⟩, ⟨"24.501", "5.4.1.2.4.2"⟩, ⟨"24.501", "5.4.1.3.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase startsGuardTimerCases
  demands x := x.done = true
  respected := { facts := [(messageIs securityCommandName, true)], deed := starts t3560, done := true }
  broken := { facts := [(messageIs securityCommandName, true)], deed := starts t3560, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsGuardTimer.watch : Watch startsGuardTimer where read := commonAbout (startsGuardTimerCases.flatMap (·.2.2)) isNetwork sendsCommonRequest

/-- The answer received and the timer. -/
def stopsGuardTimerCases : List StepCase :=
  [([messageIs securityCompleteName], [], [stops t3560]),
   ([messageIs securityRejectName], [], [stops t3560]),
   ([messageIs identityResponseName], [], [stops t3570]),
   ([messageIs nssaaCompleteName], [], [stops t3575]),
   ([messageIs authenticationResponseName], [], [stops t3560]),
   ([messageIs authenticationFailureName, byMethod fiveGAka], [], [stops t3560])]

/-- Upon receipt of the SECURITY MODE COMPLETE or SECURITY MODE REJECT, of the AUTHENTICATION RESPONSE and, in 5G AKA, of the AUTHENTICATION FAILURE, the AMF stops T3560, of the IDENTITY RESPONSE T3570, of the NETWORK SLICE-SPECIFIC AUTHENTICATION COMPLETE T3575. -/
abbrev stopsGuardTimer : Rule (Step getsCommonAnswer) where
  sources := [⟨"24.501", "5.4.2.4"⟩, ⟨"24.501", "5.4.2.5"⟩, ⟨"24.501", "5.4.3.4"⟩, ⟨"24.501", "5.4.7.2.2"⟩, ⟨"24.501", "5.4.1.2.4.3"⟩, ⟨"24.501", "5.4.1.3.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase stopsGuardTimerCases
  demands x := x.done = true
  respected := { facts := [(messageIs securityCompleteName, true)], deed := stops t3560, done := true }
  broken := { facts := [(messageIs securityCompleteName, true)], deed := stops t3560, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsGuardTimer.watch : Watch stopsGuardTimer where read := commonAbout (stopsGuardTimerCases.flatMap (·.2.2)) isNetwork getsCommonAnswer

/-! ## Failures -/

/-- The common procedure, and what is aborted. -/
def abortsAtFailureCases : List StepCase :=
  [([ongoing securityModeControl], [], [aborts securityModeControl]),
   ([ongoing identificationProcedure], [], [aborts anyProcedure]),
   ([ongoing primaryAuthentication, byMethod fiveGAka], [], [aborts primaryAuthentication])]

/-- Upon a lower layer failure before the answer comes, the network aborts the security mode control procedure or the 5G AKA based primary authentication and key agreement procedure; during an identification, it aborts any ongoing 5GMM procedure. -/
abbrev abortsAtFailure : Rule (Step losesCommon) where
  sources := [⟨"24.501", "5.4.2.7"⟩, ⟨"24.501", "5.4.3.6"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase abortsAtFailureCases
  demands x := x.done = true
  respected := { facts := [(ongoing securityModeControl, true)], deed := aborts securityModeControl, done := true }
  broken := { facts := [(ongoing securityModeControl, true)], deed := aborts securityModeControl, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsAtFailure.watch : Watch abortsAtFailure where read := commonAbout (abortsAtFailureCases.flatMap (·.2.2)) isNetwork losesCommon

/-- The message, and how the handover ended. -/
def retransmitsAfterHandoverCases : List StepCase :=
  [([ongoing securityModeControl, undelivered securityCommandName, handoverSucceeded, targetInTaiList], [], [comesToSend securityCommandName]),
   ([ongoing securityModeControl, undelivered securityCommandName, connectionExists], [handoverSucceeded], [comesToSend securityCommandName]),
   ([ongoing nssaaProcedure, undelivered nssaaCommandName, handoverSucceeded, targetInTaiList], [], [comesToSend nssaaCommandName]),
   ([ongoing nssaaProcedure, undelivered nssaaCommandName, connectionExists], [handoverSucceeded], [comesToSend nssaaCommandName]),
   ([ongoing primaryAuthentication, undelivered authenticationRequestName, handoverSucceeded, targetInTaiList], [], [comesToSend authenticationRequestName]),
   ([ongoing primaryAuthentication, undelivered authenticationRequestName, connectionExists], [handoverSucceeded], [comesToSend authenticationRequestName])]

/-- If a SECURITY MODE COMMAND, NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND or AUTHENTICATION REQUEST could not be delivered due to an intra AMF handover, the AMF retransmits it once the handover is successfully completed, if the target tracking area is in the TAI list, or once a failure of the handover is reported, if the N1 NAS signalling connection exists. -/
abbrev retransmitsAfterHandover : Rule (Step handoverEnds) where
  sources := [⟨"24.501", "5.4.2.7"⟩, ⟨"24.501", "5.4.7.2.3"⟩, ⟨"24.501", "5.4.1.2.4.4"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase retransmitsAfterHandoverCases
  demands x := x.done = true
  respected := { facts := [(ongoing securityModeControl, true), (undelivered securityCommandName, true), (handoverSucceeded, true), (targetInTaiList, true)], deed := comesToSend securityCommandName, done := true }
  broken := { facts := [(ongoing securityModeControl, true), (undelivered securityCommandName, true), (handoverSucceeded, true), (targetInTaiList, true)], deed := comesToSend securityCommandName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retransmitsAfterHandover.watch : Watch retransmitsAfterHandover where read := commonAbout (retransmitsAfterHandoverCases.flatMap (·.2.2)) isNetwork handoverEnds

/-- The common procedure, what triggered it, the current TAI, and what the UE does. -/
def recoversLostAnswerCases : List StepCase :=
  [([ongoing securityModeControl, triggeredBy aRegistration], [], [aborts securityModeControl, comesToSend registrationRequestName]),
   ([ongoing securityModeControl, triggeredBy aService, taiChanged], [inTaiList], [aborts securityModeControl, comesToSend registrationRequestName]),
   ([ongoing securityModeControl, triggeredBy aService, taiChanged, inTaiList], [], [aborts securityModeControl]),
   ([ongoing securityModeControl, triggeredBy aService], [taiChanged], [aborts securityModeControl]),
   ([ongoing identificationProcedure, triggeredBy aRegistration], [], [comesToSend registrationRequestName]),
   ([ongoing nssaaProcedure, taiChanged], [inTaiList], [aborts nssaaProcedure]),
   ([ongoing nssaaProcedure, taiChanged, stillRegistered], [inTaiList], [mobility (comesToSend registrationRequestName)]),
   ([ongoing nssaaProcedure, taiChanged], [inTaiList, stillRegistered], [initial (comesToSend registrationRequestName)]),
   ([ongoing primaryAuthentication, triggeredBy aRegistration], [], [comesToSend registrationRequestName]),
   ([ongoing primaryAuthentication, triggeredBy aRegistration, runs t3520], [], [stops t3520]),
   ([ongoing primaryAuthentication, triggeredBy aService, runs t3520], [], [stops t3520]),
   ([ongoing primaryAuthentication, triggeredBy aService, taiChanged], [inTaiList], [aborts primaryAuthentication, updating (comesToSend registrationRequestName)])]

/-- After a transmission failure of its answer to a security mode control, the UE aborts this procedure; it initiates a registration if a registration had triggered it or if, for a service request, the current TAI changed and is not in the TAI list. After that of the IDENTITY RESPONSE in a registration, it initiates the registration again. After that of the NETWORK SLICE-SPECIFIC AUTHENTICATION COMPLETE with a change to a TAI out of the list, it aborts the NSSAA and registers: for mobility registration updating in 5GMM-REGISTERED, otherwise for initial registration. After that of the AUTHENTICATION RESPONSE or AUTHENTICATION FAILURE, it stops T3520 if running; in a registration, it initiates the registration again; in a service request, with a change to a TAI out of the list, it aborts the primary authentication and initiates a registration for mobility and periodic registration update. -/
abbrev recoversLostAnswer : Rule (Step answerLost) where
  sources := [⟨"24.501", "5.4.2.6"⟩, ⟨"24.501", "5.4.3.5"⟩, ⟨"24.501", "5.4.7.2.4"⟩, ⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase recoversLostAnswerCases
  demands x := x.done = true
  respected := { facts := [(ongoing securityModeControl, true), (triggeredBy aRegistration, true)], deed := aborts securityModeControl, done := true }
  broken := { facts := [(ongoing securityModeControl, true), (triggeredBy aRegistration, true)], deed := aborts securityModeControl, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recoversLostAnswer.watch : Watch recoversLostAnswer where read := commonAbout (recoversLostAnswerCases.flatMap (·.2.2)) isUe answerLost

/-- The common procedure and the current TAI. -/
def mayRerunTriggerCases : List StepCase :=
  [([ongoing securityModeControl, triggeredBy aService, taiChanged, inTaiList], [], [rerunsTrigger]),
   ([ongoing securityModeControl, triggeredBy aService], [taiChanged], [rerunsTrigger]),
   ([ongoing nssaaProcedure], [taiChanged], [rerunsTrigger]),
   ([ongoing primaryAuthentication, triggeredBy aService, taiChanged, inTaiList], [], [rerunsTrigger]),
   ([ongoing primaryAuthentication, triggeredBy aService], [taiChanged], [rerunsTrigger])]

/-- In the other cases of a transmission failure, of the answer to a security mode control or primary authentication during a service request with the current TAI unchanged or still in the TAI list, or of the NETWORK SLICE-SPECIFIC AUTHENTICATION COMPLETE without a change in the current TAI, it is up to the UE how to run the triggering procedure again. -/
abbrev mayRerunTrigger : Rule (Step answerLost) where
  sources := [⟨"24.501", "5.4.2.6"⟩, ⟨"24.501", "5.4.7.2.4"⟩, ⟨"24.501", "5.4.1.2.4.5"⟩, ⟨"24.501", "5.4.1.3.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayRerunTriggerCases
  demands x := x.done = true
  respected := { facts := [(ongoing securityModeControl, true), (triggeredBy aService, true), (taiChanged, true), (inTaiList, true)], deed := rerunsTrigger, done := true }
  broken := { facts := [(ongoing securityModeControl, true), (triggeredBy aService, true), (taiChanged, true), (inTaiList, true)], deed := rerunsTrigger, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRerunTrigger.watch : Watch mayRerunTrigger where read := commonAbout (mayRerunTriggerCases.flatMap (·.2.2)) isUe answerLost

/-! ## A message of the UE before the procedure has been completed -/

/-- The common procedure, the message, the procedure aborted and the one that goes on. -/
def abandonsCommonCases : List StepCase :=
  [([ongoing securityModeControl, collidesWith anyRegistration], [], [aborts securityModeControl, continues registrationProcedure]),
   ([ongoing securityModeControl, collidesWith anyService], [], [aborts securityModeControl, continues serviceProcedure]),
   ([ongoing securityModeControl, collidesWith normalRequest], [], [aborts securityModeControl, continues ueDeregistration]),
   ([ongoing identificationProcedure, collidesWith switchOffRequest], [], [aborts identificationProcedure, continues ueDeregistration]),
   ([ongoing nssaaProcedure, collidesWith anyDeregistration, forSameAccess], [], [aborts nssaaProcedure, continues ueDeregistration]),
   ([ongoing nssaaProcedure, collidesWith anyService, wantsRelease], [], [aborts nssaaProcedure, continues serviceProcedure]),
   ([ongoing nssaaProcedure, collidesWith updateRegistration, givesUnavailability], [givesItsStart], [aborts nssaaProcedure, continues registrationProcedure]),
   ([ongoing nssaaProcedure, collidesWith updateRegistration, wantsRelease], [], [aborts nssaaProcedure, continues registrationProcedure])]

/-- The network aborts the security mode control when a REGISTRATION REQUEST, a service request or a DEREGISTRATION REQUEST without switch off comes, the identification when a DEREGISTRATION REQUEST with switch off comes; the NSSAA when a DEREGISTRATION REQUEST for its access comes, or a request with the request type "NAS signalling connection release", or a REGISTRATION REQUEST with the Unavailability information IE without the start of the unavailability period. It progresses the procedure of the UE. -/
abbrev abandonsCommon : Rule (Step collides) where
  sources := [⟨"24.501", "5.4.2.7"⟩, ⟨"24.501", "5.4.3.6"⟩, ⟨"24.501", "5.4.7.2.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase abandonsCommonCases
  demands x := x.done = true
  respected := { facts := [(ongoing securityModeControl, true), (collidesWith anyRegistration, true)], deed := aborts securityModeControl, done := true }
  broken := { facts := [(ongoing securityModeControl, true), (collidesWith anyRegistration, true)], deed := aborts securityModeControl, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abandonsCommon.watch : Watch abandonsCommon where read := commonAbout (abandonsCommonCases.flatMap (·.2.2)) isNetwork collides

/-- The common procedure, the message, and the two procedures that go on. -/
def progressesBothCases : List StepCase :=
  [([ongoing securityModeControl, collidesWith switchOffRequest], [], [continues securityModeControl, continues ueDeregistration]),
   ([ongoing securityModeControl, collidesWith otherMessageOfUe], [], [continues securityModeControl, continues otherProcedure]),
   ([ongoing identificationProcedure, collidesWith updateRegistration], [], [continues identificationProcedure, continues registrationProcedure]),
   ([ongoing identificationProcedure, collidesWith normalRequest], [], [continues identificationProcedure, continues ueDeregistration]),
   ([ongoing nssaaProcedure, collidesWith anyDeregistration], [forSameAccess], [continues nssaaProcedure, continues ueDeregistration]),
   ([ongoing nssaaProcedure, collidesWith anyService], [wantsRelease], [continues nssaaProcedure, continues serviceProcedure]),
   ([ongoing nssaaProcedure, collidesWith updateRegistration], [givesUnavailability, wantsRelease], [continues nssaaProcedure, continues registrationProcedure]),
   ([ongoing nssaaProcedure, collidesWith updateRegistration, givesUnavailability, givesItsStart], [], [continues nssaaProcedure, continues registrationProcedure])]

/-- In the other cases, the network progresses both procedures: the security mode control and a de-registration with switch off or any other 5GMM procedure; the identification and a registration update or a de-registration without switch off; the NSSAA and a de-registration for the other access, a service request or registration update without the request type "NAS signalling connection release" and without the Unavailability information IE, or a registration update that gives the start of the unavailability period. -/
abbrev progressesBoth : Rule (Step collides) where
  sources := [⟨"24.501", "5.4.2.7"⟩, ⟨"24.501", "5.4.3.6"⟩, ⟨"24.501", "5.4.7.2.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase progressesBothCases
  demands x := x.done = true
  respected := { facts := [(ongoing securityModeControl, true), (collidesWith switchOffRequest, true)], deed := continues securityModeControl, done := true }
  broken := { facts := [(ongoing securityModeControl, true), (collidesWith switchOffRequest, true)], deed := continues securityModeControl, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def progressesBoth.watch : Watch progressesBoth where read := commonAbout (progressesBothCases.flatMap (·.2.2)) isNetwork collides

/-- The same cases, and the procedure that is not aborted. -/
def doesNotAbandonCommonCases : List StepCase :=
  [([ongoing securityModeControl, collidesWith switchOffRequest], [], [aborts securityModeControl]),
   ([ongoing securityModeControl, collidesWith otherMessageOfUe], [], [aborts securityModeControl]),
   ([ongoing identificationProcedure, collidesWith updateRegistration], [], [aborts identificationProcedure]),
   ([ongoing identificationProcedure, collidesWith normalRequest], [], [aborts identificationProcedure]),
   ([ongoing nssaaProcedure, collidesWith anyDeregistration], [forSameAccess], [aborts nssaaProcedure]),
   ([ongoing nssaaProcedure, collidesWith anyService], [wantsRelease], [aborts nssaaProcedure]),
   ([ongoing nssaaProcedure, collidesWith updateRegistration], [givesUnavailability, wantsRelease], [aborts nssaaProcedure]),
   ([ongoing nssaaProcedure, collidesWith updateRegistration, givesUnavailability, givesItsStart], [], [aborts nssaaProcedure])]

/-- In these cases, the network does not abort the common procedure. -/
abbrev doesNotAbandonCommon : Rule (Step collides) where
  sources := [⟨"24.501", "5.4.2.7"⟩, ⟨"24.501", "5.4.3.6"⟩, ⟨"24.501", "5.4.7.2.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase doesNotAbandonCommonCases
  demands x := x.done = false
  respected := { facts := [(ongoing securityModeControl, true), (collidesWith switchOffRequest, true)], deed := aborts securityModeControl, done := false }
  broken := { facts := [(ongoing securityModeControl, true), (collidesWith switchOffRequest, true)], deed := aborts securityModeControl, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotAbandonCommon.watch : Watch doesNotAbandonCommon where read := commonAbout (doesNotAbandonCommonCases.flatMap (·.2.2)) isNetwork collides

/-- No registration is pending; one is, with other information elements. -/
def proceedsWithInitialCases : List StepCase :=
  [([ongoing identificationProcedure, collidesWith initialRegistration], [anyRegistrationPending], [continues newRegistration]),
   ([ongoing identificationProcedure, collidesWith initialRegistration, registrationPending, differsFromPrevious], [], [continues newRegistration])]

/-- If a REGISTRATION REQUEST for initial or emergency registration comes before the identification has been completed, the network proceeds with this registration when no registration is pending, and also when one for initial registration is pending and an information element differs from those of the previous message. -/
abbrev proceedsWithInitial : Rule (Step collides) where
  sources := [⟨"24.501", "5.4.3.6"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase proceedsWithInitialCases
  demands x := x.done = true
  respected := { facts := [(ongoing identificationProcedure, true), (collidesWith initialRegistration, true), (anyRegistrationPending, false)], deed := continues newRegistration, done := true }
  broken := { facts := [(ongoing identificationProcedure, true), (collidesWith initialRegistration, true), (anyRegistrationPending, false)], deed := continues newRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proceedsWithInitial.watch : Watch proceedsWithInitial where read := commonAbout (proceedsWithInitialCases.flatMap (·.2.2)) isNetwork collides

/-- If the information elements do not differ, the network does not treat this new REGISTRATION REQUEST any further. -/
abbrev leavesSameRequest : Rule (Step collides) where
  sources := [⟨"24.501", "5.4.3.6"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (ongoing identificationProcedure) ∧ x.is (collidesWith initialRegistration) ∧ x.is anyRegistrationPending ∧ x.is registrationPending ∧ x.isNot differsFromPrevious ∧ x.concerns [continues newRegistration]
  demands x := x.done = false
  respected := { facts := [(ongoing identificationProcedure, true), (collidesWith initialRegistration, true), (anyRegistrationPending, true), (registrationPending, true), (differsFromPrevious, false)], deed := continues newRegistration, done := false }
  broken := { facts := [(ongoing identificationProcedure, true), (collidesWith initialRegistration, true), (anyRegistrationPending, true), (registrationPending, true), (differsFromPrevious, false)], deed := continues newRegistration, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesSameRequest.watch : Watch leavesSameRequest where read := commonAbout [continues newRegistration] isNetwork collides

/-- After the abortion for a de-registration, the AMF may initiate the NSSAA again for the S-NSSAI for which it is completed as a failure, if available. -/
abbrev mayAuthenticateAgain : Rule (Step collides) where
  sources := [⟨"24.501", "5.4.7.2.3"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is (ongoing nssaaProcedure) ∧ x.is (collidesWith anyDeregistration) ∧ x.is forSameAccess ∧ x.concerns [laterInitiates nssaaProcedure]
  demands x := x.done = true
  respected := { facts := [(ongoing nssaaProcedure, true), (collidesWith anyDeregistration, true), (forSameAccess, true)], deed := laterInitiates nssaaProcedure, done := true }
  broken := { facts := [(ongoing nssaaProcedure, true), (collidesWith anyDeregistration, true), (forSameAccess, true)], deed := laterInitiates nssaaProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAuthenticateAgain.watch : Watch mayAuthenticateAgain where read := commonAbout [laterInitiates nssaaProcedure] isNetwork collides

end FiveG.Nas
