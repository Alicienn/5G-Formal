import FiveG.Nas.Session.Vocabulary

/-! How the network-initiated procedure ends in the network, and its abnormal cases there (24.501 5.5.2.3.3, 5.5.2.3.5). The expiry of the timer that guards a message is there for all the procedures of the network (24.501 5.4.1.2.4.4, 5.4.1.3.7, 5.4.2.7, 5.4.3.6, 5.4.4.6, 5.4.7.2.3, 5.6.3.4). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## Completion -/

/-- Upon receipt of the DEREGISTRATION ACCEPT, the network stops T3522. -/
abbrev stopsT3522 : Rule (Step (gets ueAcceptName)) where
  sources := [⟨"24.501", "5.5.2.3.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [stops t3522]
  demands x := x.done = true
  respected := { facts := [], deed := stops t3522, done := true }
  broken := { facts := [], deed := stops t3522, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsT3522.watch : Watch stopsT3522 where read := networkSteps (gets ueAcceptName)

/-- Upon receipt of the DEREGISTRATION ACCEPT, the network enters 5GMM-DEREGISTERED for each access that its request is for. -/
abbrev networkDeregisteredAtAccept : Rule (Step (gets ueAcceptName)) where
  sources := [⟨"24.501", "5.5.2.3.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ x.concerns [enters deregistered]
  demands x := x.done = true
  respected := { facts := [(underWay, true)], deed := enters deregistered, done := true }
  broken := { facts := [(underWay, true)], deed := enters deregistered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkDeregisteredAtAccept.watch : Watch networkDeregisteredAtAccept where read := networkSteps (gets ueAcceptName)

/-! ## T3522 expires, or lower layers fail -/

/-- The timers of the network that guard a message, this message, and the procedure: network-initiated de-registration, generic UE configuration update, notification, security mode control, identification, network slice-specific authentication and authorization (NSSAA), primary authentication; and those of 5GSM, `smGuardedMessages`. -/
def guardedMessages : List (String × String × String) := [(t3522, networkRequestName, networkDeregistration), (t3555, configurationCommandName, configurationUpdate), (t3565, notificationName, notificationProcedure),
  (t3560, securityCommandName, securityModeControl), (t3570, identityRequestName, identificationProcedure), (t3575, nssaaCommandName, nssaaProcedure), (t3560, authenticationRequestName, primaryAuthentication)] ++ smGuardedMessages
/-- T3560 guards two messages: the ongoing procedure says which one. -/
def guardOf (timer procedure : String) : List Act := guards timer :: if timer == t3560 then [ongoing procedure] else []
/-- At an expiry: the message comes again and the timer starts; the procedure is aborted; what ends with it, which for the de-registration is also the change of state, for the identification any ongoing 5GMM procedure, for the primary authentication any ongoing 5GMM specific procedure and the N1 NAS signalling connection, and for the NSSAA its completion as a failure, for the network-requested modification the state PDU SESSION ACTIVE, for the network-requested release the local release of the PDU session, for the service-level-AA a PDU SESSION ESTABLISHMENT REJECT of cause #29 as 6.4.1.4.1 says; what is not done any more. -/
def guardedRepeats : List StepCase := guardedMessages.map fun (t, m, p) => (guardOf t p, [], [comesToSend m, sendsAgain m, starts t])
def guardedAborts : List StepCase := guardedMessages.map fun (t, _, p) => (guardOf t p, [], [aborts p])
def guardedEnds : List StepCase := ([guards t3522], [], [enters deregistered]) :: ([guards t3591], [], [setsSessionState stateActive]) :: ([guards t3592], [], [releasesLocally]) :: ([guards t3594], [], [comesToAnswer establishmentRejectName 29]) :: ([guards t3570], [], [aborts anyProcedure]) :: ([guards t3575], [], [completesAsFailure]) :: (guardOf t3560 primaryAuthentication, [], [aborts ongoingSpecific, performs connectionRelease]) :: guardedAborts
def guardedStops : List StepCase := guardedMessages.map fun (t, m, p) => (guardOf t p, [], [sendsAgain m, starts t])

/-- On each of the first four expiries of T3522, T3555, T3565, T3560, T3570 or T3575, the network retransmits the DEREGISTRATION REQUEST, the CONFIGURATION UPDATE COMMAND, the NOTIFICATION, the SECURITY MODE COMMAND, the IDENTITY REQUEST, the NETWORK SLICE-SPECIFIC AUTHENTICATION COMMAND or the AUTHENTICATION REQUEST, and starts the timer again; so does the SMF at an expiry of T3590, T3591, T3592 or T3594 with the PDU SESSION AUTHENTICATION COMMAND, MODIFICATION COMMAND, RELEASE COMMAND or SERVICE-LEVEL AUTHENTICATION COMMAND. Left out: a CONFIGURATION UPDATE COMMAND after a lower layer failure, for which see `abortsOrSendsAgain`. -/
abbrev networkRepeats : Rule (Step guardExpires) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩, ⟨"24.501", "5.4.4.6"⟩, ⟨"24.501", "5.6.3.4"⟩, ⟨"24.501", "5.4.2.7"⟩, ⟨"24.501", "5.4.3.6"⟩, ⟨"24.501", "5.4.7.2.3"⟩, ⟨"24.501", "5.4.1.2.4.4"⟩, ⟨"24.501", "5.4.1.3.7"⟩, ⟨"24.501", "6.3.1.2.3"⟩, ⟨"24.501", "6.3.1A.4"⟩, ⟨"24.501", "6.3.2.5"⟩, ⟨"24.501", "6.3.3.5"⟩]
  strength := .must
  actors := ["AMF", "SMF", "network"]
  applies x := x.isNot fifthExpiry ∧ ¬ x.is failedBefore ∧ x.inCase guardedRepeats
  demands x := x.done = true
  respected := { facts := [(guards t3522, true), (fifthExpiry, false)], deed := comesToSend networkRequestName, done := true }
  broken := { facts := [(guards t3522, true), (fifthExpiry, false)], deed := comesToSend networkRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkRepeats.watch : Watch networkRepeats where read := fun es => onlyAbout (guardedRepeats.flatMap (·.2.2)) (networkSteps guardExpires .whole es ++ commonSteps isNetwork guardExpires es ++ smGuardSteps es)

/-- The network-initiated de-registration, generic UE configuration update, notification, security mode control, identification, NSSAA or primary authentication procedure, the PDU session authentication and authorization, the network-requested PDU session modification or release, the service-level-AA, is aborted on the fifth expiry of its timer, not on the first four. -/
abbrev networkDoesNotAbortYet : Rule (Step guardExpires) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩, ⟨"24.501", "5.4.4.6"⟩, ⟨"24.501", "5.6.3.4"⟩, ⟨"24.501", "5.4.2.7"⟩, ⟨"24.501", "5.4.3.6"⟩, ⟨"24.501", "5.4.7.2.3"⟩, ⟨"24.501", "5.4.1.2.4.4"⟩, ⟨"24.501", "5.4.1.3.7"⟩, ⟨"24.501", "6.3.1.2.3"⟩, ⟨"24.501", "6.3.1A.4"⟩, ⟨"24.501", "6.3.2.5"⟩, ⟨"24.501", "6.3.3.5"⟩]
  strength := .must
  actors := ["AMF", "SMF", "network"]
  applies x := x.isNot fifthExpiry ∧ ¬ x.is failedBefore ∧ x.inCase guardedAborts
  demands x := x.done = false
  respected := { facts := [(guards t3522, true), (fifthExpiry, false)], deed := aborts networkDeregistration, done := false }
  broken := { facts := [(guards t3522, true), (fifthExpiry, false)], deed := aborts networkDeregistration, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkDoesNotAbortYet.watch : Watch networkDoesNotAbortYet where read := fun es => onlyAbout (guardedAborts.flatMap (·.2.2)) (networkSteps guardExpires .whole es ++ commonSteps isNetwork guardExpires es ++ smGuardSteps es)

/-- On the fifth expiry of T3522, T3555, T3565, T3560, T3570, T3575, T3590, T3591, T3592 or T3594, the procedure is aborted. After a modification the SMF enters PDU SESSION ACTIVE; after a release it releases the PDU session locally; after a service-level-AA it rejects the establishment with #29 as 6.4.1.4.1 says. For the de-registration, the network changes to 5GMM-DEREGISTERED for each access that the procedure is intended for; with the identification, it aborts any ongoing 5GMM procedure; it considers the NSSAA for the S-NSSAI completed as a failure; with the primary authentication, it aborts any ongoing 5GMM specific procedure and releases the N1 NAS signalling connection. -/
abbrev networkAbortsAtFifth : Rule (Step guardExpires) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩, ⟨"24.501", "5.4.4.6"⟩, ⟨"24.501", "5.6.3.4"⟩, ⟨"24.501", "5.4.2.7"⟩, ⟨"24.501", "5.4.3.6"⟩, ⟨"24.501", "5.4.7.2.3"⟩, ⟨"24.501", "5.4.1.2.4.4"⟩, ⟨"24.501", "5.4.1.3.7"⟩, ⟨"24.501", "6.3.1.2.3"⟩, ⟨"24.501", "6.3.1A.4"⟩, ⟨"24.501", "6.3.2.5"⟩, ⟨"24.501", "6.3.3.5"⟩]
  strength := .must
  actors := ["AMF", "SMF", "network"]
  applies x := x.is fifthExpiry ∧ x.inCase guardedEnds
  demands x := x.done = true
  respected := { facts := [(guards t3522, true), (fifthExpiry, true)], deed := aborts networkDeregistration, done := true }
  broken := { facts := [(guards t3522, true), (fifthExpiry, true)], deed := aborts networkDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkAbortsAtFifth.watch : Watch networkAbortsAtFifth where read := fun es => onlyAbout (guardedEnds.flatMap (·.2.2)) (networkSteps guardExpires .whole es ++ commonSteps isNetwork guardExpires es ++ smGuardSteps es)

/-- On the fifth expiry of T3522, T3555, T3565, T3560, T3570, T3575, T3590, T3591, T3592 or T3594, the message is not retransmitted and the timer is not started. -/
abbrev networkStopsRepeating : Rule (Step guardExpires) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩, ⟨"24.501", "5.4.4.6"⟩, ⟨"24.501", "5.6.3.4"⟩, ⟨"24.501", "5.4.2.7"⟩, ⟨"24.501", "5.4.3.6"⟩, ⟨"24.501", "5.4.7.2.3"⟩, ⟨"24.501", "5.4.1.2.4.4"⟩, ⟨"24.501", "5.4.1.3.7"⟩, ⟨"24.501", "6.3.1.2.3"⟩, ⟨"24.501", "6.3.1A.4"⟩, ⟨"24.501", "6.3.2.5"⟩, ⟨"24.501", "6.3.3.5"⟩]
  strength := .must
  actors := ["AMF", "SMF", "network"]
  applies x := x.is fifthExpiry ∧ x.inCase guardedStops
  demands x := x.done = false
  respected := { facts := [(guards t3522, true), (fifthExpiry, true)], deed := sendsAgain networkRequestName, done := false }
  broken := { facts := [(guards t3522, true), (fifthExpiry, true)], deed := sendsAgain networkRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkStopsRepeating.watch : Watch networkStopsRepeating where read := fun es => onlyAbout (guardedStops.flatMap (·.2.2)) (networkSteps guardExpires .whole es ++ commonSteps isNetwork guardExpires es ++ smGuardSteps es)

/-- Lower layer failure: the procedure is aborted and the network changes to 5GMM-DEREGISTERED for each access that the procedure is intended for. -/
abbrev networkLosesLowerLayer : Rule (Step lowerLayerFailure) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ x.concerns [aborts networkDeregistration, enters deregistered]
  demands x := x.done = true
  respected := { facts := [(underWay, true)], deed := aborts networkDeregistration, done := true }
  broken := { facts := [(underWay, true)], deed := aborts networkDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkLosesLowerLayer.watch : Watch networkLosesLowerLayer where read := networkSteps lowerLayerFailure

/-! ## Other messages come -/

/-- If the UE sends a DEREGISTRATION REQUEST with "switch off" before the network-initiated procedure is completed, with the access type that the network sent, both procedures are considered completed. -/
abbrev bothCompleted : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ x.is asksSwitchOff ∧ (∀ a ∈ Access.all, x.is (requestFor a) ↔ x.is (ownFor a)) ∧ x.concerns [completes ueDeregistration, completes networkDeregistration]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (asksSwitchOff, true), (requestFor .gpp, true), (ownFor .gpp, true)], deed := completes ueDeregistration, done := true }
  broken := { facts := [(underWay, true), (asksSwitchOff, true), (requestFor .gpp, true), (ownFor .gpp, true)], deed := completes ueDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothCompleted.watch : Watch bothCompleted where read := networkSteps (gets ueRequestName)

/-- If the access type of this DEREGISTRATION REQUEST with "switch off" is not the one that the network sent, the network considers the UE-initiated de-registration completed. -/
abbrev ueOneCompleted : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ x.is asksSwitchOff ∧ ¬ (∀ a ∈ Access.all, x.is (requestFor a) ↔ x.is (ownFor a)) ∧ x.concerns [completes ueDeregistration]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (asksSwitchOff, true), (requestFor .gpp, true), (ownFor .non, true)], deed := completes ueDeregistration, done := true }
  broken := { facts := [(underWay, true), (asksSwitchOff, true), (requestFor .gpp, true), (ownFor .non, true)], deed := completes ueDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueOneCompleted.watch : Watch ueOneCompleted where read := networkSteps (gets ueRequestName)

/-- In this case, the network re-initiates the procedure, if required, for the access type not indicated by the UE. -/
abbrev initiatesForTheRest : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ x.is asksSwitchOff ∧ x.is stillNeeded ∧ ∃ a ∈ Access.all, x.is (ownFor a) ∧ x.isNot (requestFor a) ∧ x.deed = (comesToSend networkRequestName).over a
  demands x := x.done = true
  respected := { facts := [(underWay, true), (asksSwitchOff, true), (stillNeeded, true), (ownFor .non, true), (requestFor .non, false)], deed := (comesToSend networkRequestName).over .non, done := true }
  broken := { facts := [(underWay, true), (asksSwitchOff, true), (stillNeeded, true), (ownFor .non, true), (requestFor .non, false)], deed := (comesToSend networkRequestName).over .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def initiatesForTheRest.watch : Watch initiatesForTheRest where read := networkSteps (gets ueRequestName)

/-- If the UE sends a DEREGISTRATION REQUEST without "switch off" before the network-initiated procedure is completed, the network sends a DEREGISTRATION ACCEPT. -/
abbrev acceptsInCollision : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ x.isNot asksSwitchOff ∧ x.concerns [comesToSend networkAcceptName]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (asksSwitchOff, false)], deed := comesToSend networkAcceptName, done := true }
  broken := { facts := [(underWay, true), (asksSwitchOff, false)], deed := comesToSend networkAcceptName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptsInCollision.watch : Watch acceptsInCollision where read := networkSteps (gets ueRequestName)

/-- If a REGISTRATION REQUEST for "initial registration" or "emergency registration" comes before the network-initiated procedure is completed, over an access that this one is for, the network aborts the de-registration and progresses the registration after the PDU sessions associated with this access have been deleted. -/
abbrev registrationOvertakesNetwork : Rule (Step (gets registrationRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ (x.is (registrationType 1) ∨ x.is (registrationType 4)) ∧ (∃ a ∈ Access.all, x.is (over a) ∧ x.is (requestFor a)) ∧ x.concerns [aborts networkDeregistration, continues registrationAfterSessions]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (registrationType 1, true), (over .gpp, true), (requestFor .gpp, true)], deed := aborts networkDeregistration, done := true }
  broken := { facts := [(underWay, true), (registrationType 1, true), (over .gpp, true), (requestFor .gpp, true)], deed := aborts networkDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationOvertakesNetwork.watch : Watch registrationOvertakesNetwork where read := networkSteps (gets registrationRequestName)

/-- If a REGISTRATION REQUEST comes before the network-initiated procedure is completed, over an access that this one is not for, both procedures are progressed. -/
abbrev registrationElsewhere : Rule (Step (gets registrationRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ (∃ a ∈ Access.all, x.is (over a) ∧ x.isNot (requestFor a)) ∧ x.concerns [continues networkDeregistration, continues registrationProcedure]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (over .non, true), (requestFor .non, false)], deed := continues networkDeregistration, done := true }
  broken := { facts := [(underWay, true), (over .non, true), (requestFor .non, false)], deed := continues networkDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationElsewhere.watch : Watch registrationElsewhere where read := networkSteps (gets registrationRequestName)

/-- If the DEREGISTRATION REQUEST was sent without 5GMM cause #11, #12, #13, #15, #62, #74, #75 or #78, and a REGISTRATION REQUEST for "mobility registration updating" or "periodic registration updating" comes over an access that it is for before the procedure is completed, the de-registration is progressed and the REGISTRATION REQUEST ignored. -/
abbrev ignoresMobility : Rule (Step (gets registrationRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ (x.is (registrationType 2) ∨ x.is (registrationType 3)) ∧ (∃ a ∈ Access.all, x.is (over a) ∧ x.is (requestFor a)) ∧ ¬ (∃ n ∈ causesThatYield, x.is (causeIs n)) ∧ x.concerns [continues networkDeregistration, ignores theMessage]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (registrationType 2, true), (over .gpp, true), (requestFor .gpp, true)], deed := continues networkDeregistration, done := true }
  broken := { facts := [(underWay, true), (registrationType 2, true), (over .gpp, true), (requestFor .gpp, true)], deed := continues networkDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresMobility.watch : Watch ignoresMobility where read := networkSteps (gets registrationRequestName)

/-- If the DEREGISTRATION REQUEST was sent with one of these causes, the de-registration is aborted and the registration progressed. -/
abbrev yieldsToMobility : Rule (Step (gets registrationRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ (x.is (registrationType 2) ∨ x.is (registrationType 3)) ∧ (∃ a ∈ Access.all, x.is (over a) ∧ x.is (requestFor a)) ∧ (∃ n ∈ causesThatYield, x.is (causeIs n)) ∧ x.concerns [aborts networkDeregistration, continues registrationProcedure]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (registrationType 2, true), (over .gpp, true), (requestFor .gpp, true), (causeIs 11, true)], deed := aborts networkDeregistration, done := true }
  broken := { facts := [(underWay, true), (registrationType 2, true), (over .gpp, true), (requestFor .gpp, true), (causeIs 11, true)], deed := aborts networkDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def yieldsToMobility.watch : Watch yieldsToMobility where read := networkSteps (gets registrationRequestName)

/-- If a SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST comes before the network-initiated procedure is completed, the network progresses the de-registration. -/
abbrev goesOnDespiteService : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ x.concerns [continues networkDeregistration]
  demands x := x.done = true
  respected := { facts := [(underWay, true)], deed := continues networkDeregistration, done := true }
  broken := { facts := [(underWay, true)], deed := continues networkDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def goesOnDespiteService.watch : Watch goesOnDespiteService where read := networkSteps getsServiceRequest

/-- If the SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST comes over an access that the DEREGISTRATION REQUEST is not for, the service request procedure is progressed too. -/
abbrev serviceElsewhere : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ (∃ a ∈ Access.all, x.is (over a) ∧ x.isNot (requestFor a)) ∧ x.concerns [continues serviceProcedure]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (over .non, true), (requestFor .non, false)], deed := continues serviceProcedure, done := true }
  broken := { facts := [(underWay, true), (over .non, true), (requestFor .non, false)], deed := continues serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceElsewhere.watch : Watch serviceElsewhere where read := networkSteps getsServiceRequest

end FiveG.Nas
