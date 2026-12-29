import FiveG.Nas.Reading

/-! How the network-initiated procedure ends in the network, and its abnormal cases there (24.501 5.5.2.3.3, 5.5.2.3.5). -/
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

/-- On each of the first four expiries of T3522, the network retransmits the DEREGISTRATION REQUEST and starts T3522. -/
abbrev networkRepeats : Rule (Step (expires t3522)) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ x.isNot fifthExpiry ∧ x.concerns [comesToSend networkRequestName, sendsAgain networkRequestName, starts t3522]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (fifthExpiry, false)], deed := comesToSend networkRequestName, done := true }
  broken := { facts := [(underWay, true), (fifthExpiry, false)], deed := comesToSend networkRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkRepeats.watch : Watch networkRepeats where read := networkSteps (expires t3522)

/-- The procedure is aborted on the fifth expiry of T3522, not on the first four. -/
abbrev networkDoesNotAbortYet : Rule (Step (expires t3522)) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ x.isNot fifthExpiry ∧ x.concerns [aborts networkDeregistration]
  demands x := x.done = false
  respected := { facts := [(underWay, true), (fifthExpiry, false)], deed := aborts networkDeregistration, done := false }
  broken := { facts := [(underWay, true), (fifthExpiry, false)], deed := aborts networkDeregistration, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkDoesNotAbortYet.watch : Watch networkDoesNotAbortYet where read := networkSteps (expires t3522)

/-- On the fifth expiry of T3522, the procedure is aborted and the network changes to 5GMM-DEREGISTERED for each access that the procedure is intended for. -/
abbrev networkAbortsAtFifth : Rule (Step (expires t3522)) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ x.is fifthExpiry ∧ x.concerns [aborts networkDeregistration, enters deregistered]
  demands x := x.done = true
  respected := { facts := [(underWay, true), (fifthExpiry, true)], deed := aborts networkDeregistration, done := true }
  broken := { facts := [(underWay, true), (fifthExpiry, true)], deed := aborts networkDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkAbortsAtFifth.watch : Watch networkAbortsAtFifth where read := networkSteps (expires t3522)

/-- On the fifth expiry of T3522, the DEREGISTRATION REQUEST is not retransmitted and T3522 is not started. -/
abbrev networkStopsRepeating : Rule (Step (expires t3522)) where
  sources := [⟨"24.501", "5.5.2.3.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is underWay ∧ x.is fifthExpiry ∧ x.concerns [sendsAgain networkRequestName, starts t3522]
  demands x := x.done = false
  respected := { facts := [(underWay, true), (fifthExpiry, true)], deed := sendsAgain networkRequestName, done := false }
  broken := { facts := [(underWay, true), (fifthExpiry, true)], deed := sendsAgain networkRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkStopsRepeating.watch : Watch networkStopsRepeating where read := networkSteps (expires t3522)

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
