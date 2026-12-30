import FiveG.Nas.Registration.Rejection
import FiveG.Nas.Reading

/-! What the UE does with a DEREGISTRATION REQUEST from the network, whatever its 5GMM cause (24.501 5.5.2.3.2, 5.5.2.3.4 a). The PDU sessions that it releases are in `Completion`. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## Acceptance -/

/-- Upon receiving the DEREGISTRATION REQUEST, the UE sends a DEREGISTRATION ACCEPT to the network. -/
abbrev ueAccepts : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [comesToSend ueAcceptName]
  demands x := x.done = true
  respected := { facts := [], deed := comesToSend ueAcceptName, done := true }
  broken := { facts := [], deed := comesToSend ueAcceptName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAccepts.watch : Watch ueAccepts where read := fun es => onlyAbout [comesToSend ueAcceptName] (ueSteps (gets networkRequestName) .whole es)

/-- Upon receiving the DEREGISTRATION REQUEST, the UE enters 5GMM-DEREGISTERED for each access that the request is for. -/
abbrev ueDeregistered : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [enters deregistered]
  demands x := x.done = true
  respected := { facts := [(requestFor .gpp, true)], deed := enters deregistered, done := true }
  broken := { facts := [(requestFor .gpp, true)], deed := enters deregistered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueDeregistered.watch : Watch ueDeregistered where read := fun es => onlyAbout [enters deregistered] (ueSteps (gets networkRequestName) .whole es)

/-- If lower layers indicate a transmission failure of the DEREGISTRATION ACCEPT, the de-registration procedure is progressed and the UE sends the DEREGISTRATION ACCEPT. -/
abbrev sendsAcceptAgain : Rule (Step acceptNotTransmitted) where
  sources := [⟨"24.501", "5.5.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [continues networkDeregistration, comesToSend ueAcceptName]
  demands x := x.done = true
  respected := { facts := [], deed := continues networkDeregistration, done := true }
  broken := { facts := [], deed := continues networkDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsAcceptAgain.watch : Watch sendsAcceptAgain where read := fun es => onlyAbout [continues networkDeregistration, comesToSend ueAcceptName] (ueSteps acceptNotTransmitted .whole es)

/-- Upon sending the DEREGISTRATION ACCEPT, the UE deletes the rejected NSSAI as 4.6.2.2 says. -/
abbrev deletesRejectedNssai : Rule (Step (sendsKind ueAcceptName)) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [deletes rejectedNssai]
  demands x := x.done = true
  respected := { facts := [], deed := deletes rejectedNssai, done := true }
  broken := { facts := [], deed := deletes rejectedNssai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletesRejectedNssai.watch : Watch deletesRejectedNssai where read := fun es => onlyAbout [deletes rejectedNssai] (ueSteps (sendsKind ueAcceptName) .whole es)

/-- Upon receiving a DEREGISTRATION REQUEST for the 5G-RG, the 5G-RG deletes the contexts of the AUN3 devices behind it, if any. -/
abbrev forgetsAun3 : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE", "5G-RG"]
  applies x := x.is is5gRg ∧ x.concerns [deletes aun3Contexts]
  demands x := x.done = true
  respected := { facts := [(is5gRg, true)], deed := deletes aun3Contexts, done := true }
  broken := { facts := [(is5gRg, true)], deed := deletes aun3Contexts, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgetsAun3.watch : Watch forgetsAun3 where read := fun es => onlyAbout [deletes aun3Contexts] (ueSteps (gets networkRequestName) .whole es)

/-! ## Re-registration required -/

/-- If the request indicates "re-registration required", the UE ignores the 5GMM cause IE if received. -/
abbrev ignoresCause : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is asksReregistration ∧ x.is (carries 0x58) ∧ x.concerns [ignores theCause]
  demands x := x.done = true
  respected := { facts := [(asksReregistration, true), (carries 0x58, true)], deed := ignores theCause, done := true }
  broken := { facts := [(asksReregistration, true), (carries 0x58, true)], deed := ignores theCause, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresCause.watch : Watch ignoresCause where read := fun es => onlyAbout [ignores theCause] (ueSteps (gets networkRequestName) .whole es)

/-- If the request indicates "re-registration required", for 3GPP access, non-3GPP access or both, the UE stops T3346, T3396, T3584 and T3585 if running. -/
abbrev stopsBackOffTimers : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is asksReregistration ∧ ∃ t ∈ [t3346, t3396, t3584, t3585], x.is (runs t) ∧ x.deed = stops t
  demands x := x.done = true
  respected := { facts := [(asksReregistration, true), (runs t3346, true)], deed := stops t3346, done := true }
  broken := { facts := [(asksReregistration, true), (runs t3346, true)], deed := stops t3346, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsBackOffTimers.watch : Watch stopsBackOffTimers where read := ueSteps (gets networkRequestName)

/-- If the request indicates "re-registration required" and is for 3GPP access, the UE stops the 5GSM back-off timers not related to congestion control, if running. -/
abbrev stops5gsmBackOff : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is asksReregistration ∧ x.is (requestFor .gpp) ∧ x.isNot (requestFor .non) ∧ x.is (runs backOff5gsm) ∧ x.concerns [stops backOff5gsm]
  demands x := x.done = true
  respected := { facts := [(asksReregistration, true), (requestFor .gpp, true), (requestFor .non, false), (runs backOff5gsm, true)], deed := stops backOff5gsm, done := true }
  broken := { facts := [(asksReregistration, true), (requestFor .gpp, true), (requestFor .non, false), (runs backOff5gsm, true)], deed := stops backOff5gsm, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stops5gsmBackOff.watch : Watch stops5gsmBackOff where read := fun es => onlyAbout [stops backOff5gsm] (ueSteps (gets networkRequestName) .whole es)

/-- If the request indicates "re-registration required" and is for 3GPP access, a UE in single-registration mode also stops the ESM back-off timers not related to congestion control, if running. -/
abbrev stopsEsmBackOff : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is asksReregistration ∧ x.is (requestFor .gpp) ∧ x.isNot (requestFor .non) ∧ x.is singleRegistration ∧ x.is (runs backOffEsm) ∧ x.concerns [stops backOffEsm]
  demands x := x.done = true
  respected := { facts := [(asksReregistration, true), (requestFor .gpp, true), (requestFor .non, false), (singleRegistration, true), (runs backOffEsm, true)], deed := stops backOffEsm, done := true }
  broken := { facts := [(asksReregistration, true), (requestFor .gpp, true), (requestFor .non, false), (singleRegistration, true), (runs backOffEsm, true)], deed := stops backOffEsm, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsEsmBackOff.watch : Watch stopsEsmBackOff where read := fun es => onlyAbout [stops backOffEsm] (ueSteps (gets networkRequestName) .whole es)

/-- The initial registration comes after the completion of the de-registration and the release of the existing NAS signalling connection: the UE does not send its REGISTRATION REQUEST before. -/
abbrev waitsForRelease : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is asksReregistration ∧ x.concerns [initial (sendsKind registrationRequestName)]
  demands x := x.done = false
  respected := { facts := [(asksReregistration, true)], deed := initial (sendsKind registrationRequestName), done := false }
  broken := { facts := [(asksReregistration, true)], deed := initial (sendsKind registrationRequestName), done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitsForRelease.watch : Watch waitsForRelease where read := fun es => onlyAbout [initial (sendsKind registrationRequestName)] (ueSteps (gets networkRequestName) .whole es)

/-- After the de-registration with "re-registration required" for 3GPP access or both, and the release of the NAS signalling connection, if any Tsor-cm timer was running and has stopped, the UE attempts to obtain service on a higher priority PLMN on 3GPP access. -/
abbrev seeksHigherPriority : Rule (Step n1Released) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (reregistrationDue .gpp) ∧ x.is tsorTimersStopped ∧ x.concerns [performs higherPriorityPlmn]
  demands x := x.done = true
  respected := { facts := [(reregistrationDue .gpp, true), (tsorTimersStopped, true)], deed := performs higherPriorityPlmn, done := true }
  broken := { facts := [(reregistrationDue .gpp, true), (tsorTimersStopped, true)], deed := performs higherPriorityPlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seeksHigherPriority.watch : Watch seeksHigherPriority where read := fun es => onlyAbout [performs higherPriorityPlmn] (ueSteps n1Released .whole es)

/-- After the de-registration with "re-registration required" and the release of the NAS signalling connection, the UE initiates an initial registration over each access that the request was for, unless a Tsor-cm timer was running and has stopped, for a request that was not for non-3GPP access only. -/
abbrev reregisters : Rule (Step n1Released) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (∃ a ∈ Access.all, x.is (reregistrationDue a) ∧ x.deed = (initial (comesToSend registrationRequestName)).over a) ∧ (¬ x.is tsorTimersStopped ∨ x.isNot (reregistrationDue .gpp))
  demands x := x.done = true
  respected := { facts := [(reregistrationDue .gpp, true), (tsorTimersStopped, false)], deed := (initial (comesToSend registrationRequestName)).over .gpp, done := true }
  broken := { facts := [(reregistrationDue .gpp, true), (tsorTimersStopped, false)], deed := (initial (comesToSend registrationRequestName)).over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reregisters.watch : Watch reregisters where read := ueSteps n1Released

/-- After a re-registration that the network required over 3GPP access, the UE should re-establish the PDU sessions previously established over this access. -/
abbrev reestablishesSessions3gpp : Rule (Step registrationDone .session) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is (reregistrationDue .gpp) ∧ x.isNot maSession ∧ x.is (sessionOn .gpp) ∧ x.concerns [reestablishes]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (reregistrationDue .gpp, true), (maSession, false), (sessionOn .gpp, true)], deed := reestablishes, done := true }
  broken := { facts := [(over .gpp, true), (reregistrationDue .gpp, true), (maSession, false), (sessionOn .gpp, true)], deed := reestablishes, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishesSessions3gpp.watch : Watch reestablishesSessions3gpp where read := fun es => onlyAbout [reestablishes] (ueSteps registrationDone .session es)

/-- After a re-registration that the network required over 3GPP access, the UE should re-establish the MA PDU sessions that had user plane resources on this access only. -/
abbrev reestablishesMa3gpp : Rule (Step registrationDone .session) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is (reregistrationDue .gpp) ∧ x.is maSession ∧ x.is (sessionOn .gpp) ∧ x.isNot (sessionOn .non) ∧ x.concerns [reestablishes]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (reregistrationDue .gpp, true), (maSession, true), (sessionOn .gpp, true), (sessionOn .non, false)], deed := reestablishes, done := true }
  broken := { facts := [(over .gpp, true), (reregistrationDue .gpp, true), (maSession, true), (sessionOn .gpp, true), (sessionOn .non, false)], deed := reestablishes, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishesMa3gpp.watch : Watch reestablishesMa3gpp where read := fun es => onlyAbout [reestablishes] (ueSteps registrationDone .session es)

/-- After a re-registration that the network required over 3GPP access, the UE should re-establish the user plane resources on this access of the MA PDU sessions that had them on both accesses. -/
abbrev restoresUserPlane3gpp : Rule (Step registrationDone .session) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is (reregistrationDue .gpp) ∧ x.is maSession ∧ x.is (sessionOn .gpp) ∧ x.is (sessionOn .non) ∧ x.concerns [reestablishesUserPlane .gpp]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (reregistrationDue .gpp, true), (maSession, true), (sessionOn .gpp, true), (sessionOn .non, true)], deed := reestablishesUserPlane .gpp, done := true }
  broken := { facts := [(over .gpp, true), (reregistrationDue .gpp, true), (maSession, true), (sessionOn .gpp, true), (sessionOn .non, true)], deed := reestablishesUserPlane .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restoresUserPlane3gpp.watch : Watch restoresUserPlane3gpp where read := fun es => onlyAbout [reestablishesUserPlane .gpp] (ueSteps registrationDone .session es)

/-- After a re-registration that the network required over non-3GPP access, the UE should re-establish the PDU sessions previously established over this access. -/
abbrev reestablishesSessionsNon3gpp : Rule (Step registrationDone .session) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.is (over .non) ∧ x.is (reregistrationDue .non) ∧ x.isNot maSession ∧ x.is (sessionOn .non) ∧ x.concerns [reestablishes]
  demands x := x.done = true
  respected := { facts := [(over .non, true), (reregistrationDue .non, true), (maSession, false), (sessionOn .non, true)], deed := reestablishes, done := true }
  broken := { facts := [(over .non, true), (reregistrationDue .non, true), (maSession, false), (sessionOn .non, true)], deed := reestablishes, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishesSessionsNon3gpp.watch : Watch reestablishesSessionsNon3gpp where read := fun es => onlyAbout [reestablishes] (ueSteps registrationDone .session es)

/-- After a re-registration that the network required over non-3GPP access, the UE should re-establish the MA PDU sessions that had user plane resources on this access only. -/
abbrev reestablishesMaNon3gpp : Rule (Step registrationDone .session) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.is (over .non) ∧ x.is (reregistrationDue .non) ∧ x.is maSession ∧ x.is (sessionOn .non) ∧ x.isNot (sessionOn .gpp) ∧ ¬ x.is pdnLeg ∧ x.concerns [reestablishes]
  demands x := x.done = true
  respected := { facts := [(over .non, true), (reregistrationDue .non, true), (maSession, true), (sessionOn .non, true), (sessionOn .gpp, false)], deed := reestablishes, done := true }
  broken := { facts := [(over .non, true), (reregistrationDue .non, true), (maSession, true), (sessionOn .non, true), (sessionOn .gpp, false)], deed := reestablishes, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishesMaNon3gpp.watch : Watch reestablishesMaNon3gpp where read := fun es => onlyAbout [reestablishes] (ueSteps registrationDone .session es)

/-- After a re-registration that the network required over non-3GPP access, the UE should re-establish the user plane resources on this access of the MA PDU sessions that had them on both accesses. -/
abbrev restoresUserPlaneNon3gpp : Rule (Step registrationDone .session) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.is (over .non) ∧ x.is (reregistrationDue .non) ∧ x.is maSession ∧ x.is (sessionOn .gpp) ∧ x.is (sessionOn .non) ∧ x.concerns [reestablishesUserPlane .non]
  demands x := x.done = true
  respected := { facts := [(over .non, true), (reregistrationDue .non, true), (maSession, true), (sessionOn .gpp, true), (sessionOn .non, true)], deed := reestablishesUserPlane .non, done := true }
  broken := { facts := [(over .non, true), (reregistrationDue .non, true), (maSession, true), (sessionOn .gpp, true), (sessionOn .non, true)], deed := reestablishesUserPlane .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restoresUserPlaneNon3gpp.watch : Watch restoresUserPlaneNon3gpp where read := fun es => onlyAbout [reestablishesUserPlane .non] (ueSteps registrationDone .session es)

/-- After a re-registration that the network required over non-3GPP access, the UE should re-establish the user plane resources on this access of the MA PDU sessions that had them there beside a PDN connection. -/
abbrev restoresUserPlaneBesidePdn : Rule (Step registrationDone .session) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.is (over .non) ∧ x.is (reregistrationDue .non) ∧ x.is maSession ∧ x.is pdnLeg ∧ x.is (sessionOn .non) ∧ x.concerns [reestablishesUserPlane .non]
  demands x := x.done = true
  respected := { facts := [(over .non, true), (reregistrationDue .non, true), (maSession, true), (pdnLeg, true), (sessionOn .non, true)], deed := reestablishesUserPlane .non, done := true }
  broken := { facts := [(over .non, true), (reregistrationDue .non, true), (maSession, true), (pdnLeg, true), (sessionOn .non, true)], deed := reestablishesUserPlane .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restoresUserPlaneBesidePdn.watch : Watch restoresUserPlaneBesidePdn where read := fun es => onlyAbout [reestablishesUserPlane .non] (ueSteps registrationDone .session es)

/-- After a de-registration with "re-registration required" for both accesses, the UE should re-establish the MA PDU sessions previously established. -/
abbrev reestablishesMaOfBoth : Rule (Step registrationDone .session) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.is (reregistrationDue .gpp) ∧ x.is (reregistrationDue .non) ∧ x.is maSession ∧ x.concerns [reestablishes]
  demands x := x.done = true
  respected := { facts := [(reregistrationDue .gpp, true), (reregistrationDue .non, true), (maSession, true)], deed := reestablishes, done := true }
  broken := { facts := [(reregistrationDue .gpp, true), (reregistrationDue .non, true), (maSession, true)], deed := reestablishes, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reestablishesMaOfBoth.watch : Watch reestablishesMaOfBoth where read := fun es => onlyAbout [reestablishes] (ueSteps registrationDone .session es)

/-! ## Rejected S-NSSAIs -/

/-- An S-NSSAI rejected with "S-NSSAI not available in the current PLMN or SNPN" (0) is stored in the rejected NSSAI for the current PLMN or SNPN, as 4.6.2.2 says. The same after a REGISTRATION ACCEPT or a REGISTRATION REJECT. -/
abbrev storesRejectedForPlmn : Rule (Step getsRejection .slice) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (rejectedWhy 0) ∧ x.concerns [storesRejected forPlmn]
  demands x := x.done = true
  respected := { facts := [(rejectedWhy 0, true)], deed := storesRejected forPlmn, done := true }
  broken := { facts := [(rejectedWhy 0, true)], deed := storesRejected forPlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesRejectedForPlmn.watch : Watch storesRejectedForPlmn where read := fun es => onlyAbout [storesRejected forPlmn] (ueSteps getsRejection .slice es ++ sameAfter registrationRejectsSlice getsRejection .slice es)

/-- An S-NSSAI rejected with "S-NSSAI not available in the current registration area" (1) is stored in the rejected NSSAI for the current registration area, as 4.6.2.2 says. The same after a REGISTRATION ACCEPT or a REGISTRATION REJECT. -/
abbrev storesRejectedForArea : Rule (Step getsRejection .slice) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (rejectedWhy 1) ∧ x.concerns [storesRejected forArea]
  demands x := x.done = true
  respected := { facts := [(rejectedWhy 1, true)], deed := storesRejected forArea, done := true }
  broken := { facts := [(rejectedWhy 1, true)], deed := storesRejected forArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesRejectedForArea.watch : Watch storesRejectedForArea where read := fun es => onlyAbout [storesRejected forArea] (ueSteps getsRejection .slice es ++ sameAfter registrationRejectsSlice getsRejection .slice es)

/-- An S-NSSAI rejected with "S-NSSAI not available due to the failed or revoked NSSAA" (2) is stored in the rejected NSSAI for the failed or revoked NSSAA, as 4.6.2.2 says. The same after a REGISTRATION ACCEPT or a REGISTRATION REJECT. -/
abbrev storesRejectedForNssaa : Rule (Step getsRejection .slice) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (rejectedWhy 2) ∧ x.concerns [storesRejected forNssaa]
  demands x := x.done = true
  respected := { facts := [(rejectedWhy 2, true)], deed := storesRejected forNssaa, done := true }
  broken := { facts := [(rejectedWhy 2, true)], deed := storesRejected forNssaa, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesRejectedForNssaa.watch : Watch storesRejectedForNssaa where read := fun es => onlyAbout [storesRejected forNssaa] (ueSteps getsRejection .slice es ++ sameAfter registrationRejectsSlice getsRejection .slice es)

/-- An S-NSSAI rejected with "S-NSSAI not available due to maximum number of UEs reached" (3) is stored in the rejected NSSAI for the maximum number of UEs reached, as 4.6.2.2 says unless its back-off timer value is zero. The same after a REGISTRATION ACCEPT or a REGISTRATION REJECT. -/
abbrev storesRejectedForMaximum : Rule (Step getsRejection .slice) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (rejectedWhy 3) ∧ x.isNot backOffZero ∧ x.concerns [storesRejected forMaximum]
  demands x := x.done = true
  respected := { facts := [(rejectedWhy 3, true), (backOffZero, false)], deed := storesRejected forMaximum, done := true }
  broken := { facts := [(rejectedWhy 3, true), (backOffZero, false)], deed := storesRejected forMaximum, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesRejectedForMaximum.watch : Watch storesRejectedForMaximum where read := fun es => onlyAbout [storesRejected forMaximum] (ueSteps getsRejection .slice es ++ sameAfter registrationRejectsSlice getsRejection .slice es)

/-- An S-NSSAI rejected with "maximum number of UEs reached" (3) and a back-off timer value of zero is not added to the rejected NSSAI for the maximum number of UEs reached. The same after a REGISTRATION ACCEPT or a REGISTRATION REJECT. -/
abbrev zeroBackOffNotRejected : Rule (Step getsRejection .slice) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (rejectedWhy 3) ∧ x.is backOffZero ∧ x.concerns [storesRejected forMaximum]
  demands x := x.done = false
  respected := { facts := [(rejectedWhy 3, true), (backOffZero, true)], deed := storesRejected forMaximum, done := false }
  broken := { facts := [(rejectedWhy 3, true), (backOffZero, true)], deed := storesRejected forMaximum, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zeroBackOffNotRejected.watch : Watch zeroBackOffNotRejected where read := fun es => onlyAbout [storesRejected forMaximum] (ueSteps getsRejection .slice es ++ sameAfter registrationRejectsSlice getsRejection .slice es)

/-- For each S-NSSAI rejected with "maximum number of UEs reached" (3), the UE stops the T3526 associated with it, if running. The same after a REGISTRATION ACCEPT or a REGISTRATION REJECT. -/
abbrev stopsT3526 : Rule (Step getsRejection .slice) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (rejectedWhy 3) ∧ x.is (runs t3526) ∧ x.concerns [stops t3526]
  demands x := x.done = true
  respected := { facts := [(rejectedWhy 3, true), (runs t3526, true)], deed := stops t3526, done := true }
  broken := { facts := [(rejectedWhy 3, true), (runs t3526, true)], deed := stops t3526, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsT3526.watch : Watch stopsT3526 where read := fun es => onlyAbout [stops t3526] (ueSteps getsRejection .slice es ++ sameAfter registrationRejectsSlice getsRejection .slice es)

/-- For each S-NSSAI rejected with "maximum number of UEs reached" (3) and a back-off timer value that is neither zero nor deactivated, the UE starts T3526 with this value. The same after a REGISTRATION ACCEPT or a REGISTRATION REJECT. -/
abbrev startsT3526AsReceived : Rule (Step getsRejection .slice) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (rejectedWhy 3) ∧ x.is backOffGiven ∧ x.isNot backOffZero ∧ x.isNot backOffDeactivated ∧ x.concerns [startsAsReceived t3526]
  demands x := x.done = true
  respected := { facts := [(rejectedWhy 3, true), (backOffGiven, true), (backOffZero, false), (backOffDeactivated, false)], deed := startsAsReceived t3526, done := true }
  broken := { facts := [(rejectedWhy 3, true), (backOffGiven, true), (backOffZero, false), (backOffDeactivated, false)], deed := startsAsReceived t3526, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3526AsReceived.watch : Watch startsT3526AsReceived where read := fun es => onlyAbout [startsAsReceived t3526] (ueSteps getsRejection .slice es ++ sameAfter registrationRejectsSlice getsRejection .slice es)

/-- For each S-NSSAI rejected with "maximum number of UEs reached" (3) without a back-off timer value, the UE starts T3526 with an implementation specific value. The same after a REGISTRATION ACCEPT or a REGISTRATION REJECT. -/
abbrev startsT3526WithOwnValue : Rule (Step getsRejection .slice) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (rejectedWhy 3) ∧ x.isNot backOffGiven ∧ x.concerns [startsOwnValue t3526]
  demands x := x.done = true
  respected := { facts := [(rejectedWhy 3, true), (backOffGiven, false)], deed := startsOwnValue t3526, done := true }
  broken := { facts := [(rejectedWhy 3, true), (backOffGiven, false)], deed := startsOwnValue t3526, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsT3526WithOwnValue.watch : Watch startsT3526WithOwnValue where read := fun es => onlyAbout [startsOwnValue t3526] (ueSteps getsRejection .slice es ++ sameAfter registrationRejectsSlice getsRejection .slice es)

/-- If the back-off timer value received is zero or deactivated, T3526 is not started. The same after a REGISTRATION ACCEPT or a REGISTRATION REJECT. -/
abbrev noT3526Otherwise : Rule (Step getsRejection .slice) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (rejectedWhy 3) ∧ x.is backOffGiven ∧ (x.is backOffZero ∨ x.is backOffDeactivated) ∧ x.concerns [starts t3526, startsAsReceived t3526, startsOwnValue t3526]
  demands x := x.done = false
  respected := { facts := [(rejectedWhy 3, true), (backOffGiven, true), (backOffZero, true)], deed := starts t3526, done := false }
  broken := { facts := [(rejectedWhy 3, true), (backOffGiven, true), (backOffZero, true)], deed := starts t3526, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noT3526Otherwise.watch : Watch noT3526Otherwise where read := fun es => onlyAbout [starts t3526, startsAsReceived t3526, startsOwnValue t3526] (ueSteps getsRejection .slice es ++ sameAfter registrationRejectsSlice getsRejection .slice es)

/-- When the T3526 associated with an S-NSSAI expires, the UE removes it from the rejected NSSAI for the maximum number of UEs reached. The same when a REGISTRATION ACCEPT or a REGISTRATION REJECT rejected it. -/
abbrev removesAfterT3526 : Rule (Step (expires t3526) .slice) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [removesRejected forMaximum]
  demands x := x.done = true
  respected := { facts := [], deed := removesRejected forMaximum, done := true }
  broken := { facts := [], deed := removesRejected forMaximum, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removesAfterT3526.watch : Watch removesAfterT3526 where read := fun es => onlyAbout [removesRejected forMaximum] (ueSteps (expires t3526) .slice es)

/-- The UE does not attempt to use an S-NSSAI rejected with "S-NSSAI not available in the current PLMN or SNPN" (0) in the current PLMN or SNPN, over any access, until the UE is switched off, an entry of the "list of subscriber data" is updated, the UICC containing the USIM is removed, or the S-NSSAI is removed as 4.6.1 and 4.6.2.2 say. The same when a REGISTRATION ACCEPT or a REGISTRATION REJECT rejected it. -/
abbrev doesNotUseRejectedForPlmn : Rule RejectedSliceUse where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.why = 0
  demands x := ∃ e ∈ [isOff, uiccRemoved, subscriberDataUpdated, removesRejected ""], e ∈ x.since
  respected := ⟨0, true, [isOff]⟩
  broken := ⟨0, true, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotUseRejectedForPlmn.watch : Watch doesNotUseRejectedForPlmn where read := rejectedUses

/-- The UE does not attempt to use an S-NSSAI rejected with "S-NSSAI not available in the current registration area" (1) in the current registration area, over the current access, until the UE is switched off, the UICC containing the USIM is removed, the UE moves out of the current registration area, an entry of the "list of subscriber data" is updated, or the S-NSSAI is removed as 4.6.1 and 4.6.2.2 say. The same when a REGISTRATION ACCEPT or a REGISTRATION REJECT rejected it. -/
abbrev doesNotUseRejectedForArea : Rule RejectedSliceUse where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.why = 1 ∧ x.sameAccess = true
  demands x := ∃ e ∈ [isOff, uiccRemoved, subscriberDataUpdated, removesRejected "", leavesRegistrationArea], e ∈ x.since
  respected := ⟨1, true, [isOff]⟩
  broken := ⟨1, true, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotUseRejectedForArea.watch : Watch doesNotUseRejectedForArea where read := rejectedUses

/-- The UE does not attempt to use an S-NSSAI rejected with "S-NSSAI not available due to the failed or revoked NSSAA" (2) in the current PLMN or SNPN, over any access, until the UE is switched off, an entry of the "list of subscriber data" is updated, the UICC containing the USIM is removed, or the S-NSSAI is removed as 4.6.1 and 4.6.2.2 say. The same when a REGISTRATION ACCEPT or a REGISTRATION REJECT rejected it. -/
abbrev doesNotUseRejectedForNssaa : Rule RejectedSliceUse where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.why = 2
  demands x := ∃ e ∈ [isOff, uiccRemoved, subscriberDataUpdated, removesRejected ""], e ∈ x.since
  respected := ⟨2, true, [isOff]⟩
  broken := ⟨2, true, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotUseRejectedForNssaa.watch : Watch doesNotUseRejectedForNssaa where read := rejectedUses

/-- The UE does not attempt to use an S-NSSAI rejected with "S-NSSAI not available due to maximum number of UEs reached" (3) in the current PLMN or SNPN, over the current access, until the UE is switched off, an entry of the "list of subscriber data" is updated, the UICC containing the USIM is removed, or the S-NSSAI is removed as 4.6.1 and 4.6.2.2 say. The same when a REGISTRATION ACCEPT or a REGISTRATION REJECT rejected it. -/
abbrev doesNotUseRejectedForMaximum : Rule RejectedSliceUse where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.4.4.3"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.why = 3 ∧ x.sameAccess = true
  demands x := ∃ e ∈ [isOff, uiccRemoved, subscriberDataUpdated, removesRejected ""], e ∈ x.since
  respected := ⟨3, true, [isOff]⟩
  broken := ⟨3, true, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotUseRejectedForMaximum.watch : Watch doesNotUseRejectedForMaximum where read := rejectedUses

/-! ## Forbidden TAIs received via satellite NG-RAN -/

/-- Via satellite NG-RAN, whatever the 5GMM cause: the UE stores the TAIs received in the IE for the list of "5GS forbidden tracking areas for roaming" that belong to the serving PLMN or an equivalent PLMN into this list, if not already stored, if the Access technology utilization control IE is not included. The same after a SERVICE REJECT and, whatever the access, after a SERVICE ACCEPT. The same after a REGISTRATION REJECT and, whatever the access, after a REGISTRATION ACCEPT. -/
abbrev storesRoaming : Rule (Step getsForbiddenTais .trackingArea) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteAccess ∨ x.isNot serviceRefused) ∧ x.is listedForRoaming ∧ x.isNot (carries 0x63) ∧ x.is ofOwnPlmns ∧ ¬ x.is alreadyForRoaming ∧ x.concerns [stores taiForRoaming]
  demands x := x.done = true
  respected := { facts := [(satelliteAccess, true), (listedForRoaming, true), (carries 0x63, false), (ofOwnPlmns, true)], deed := stores taiForRoaming, done := true }
  broken := { facts := [(satelliteAccess, true), (listedForRoaming, true), (carries 0x63, false), (ofOwnPlmns, true)], deed := stores taiForRoaming, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesRoaming.watch : Watch storesRoaming where read := fun es => onlyAbout [stores taiForRoaming] (ueSteps getsForbiddenTais .trackingArea es ++ sameAfter rejectForbidsTai getsForbiddenTais .trackingArea es ++ taisOfAccept es)

/-- Via satellite NG-RAN: the UE does not store the TAIs received in the IE for the list of "5GS forbidden tracking areas for roaming" that belong neither to the serving PLMN nor to an equivalent PLMN. The same after a SERVICE REJECT and, whatever the access, after a SERVICE ACCEPT. The same after a REGISTRATION REJECT and, whatever the access, after a REGISTRATION ACCEPT. -/
abbrev ignoresOtherRoaming : Rule (Step getsForbiddenTais .trackingArea) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteAccess ∨ x.isNot serviceRefused) ∧ x.is listedForRoaming ∧ x.isNot ofOwnPlmns ∧ x.concerns [stores taiForRoaming]
  demands x := x.done = false
  respected := { facts := [(satelliteAccess, true), (listedForRoaming, true), (ofOwnPlmns, false)], deed := stores taiForRoaming, done := false }
  broken := { facts := [(satelliteAccess, true), (listedForRoaming, true), (ofOwnPlmns, false)], deed := stores taiForRoaming, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresOtherRoaming.watch : Watch ignoresOtherRoaming where read := fun es => onlyAbout [stores taiForRoaming] (ueSteps getsForbiddenTais .trackingArea es ++ sameAfter rejectForbidsTai getsForbiddenTais .trackingArea es ++ taisOfAccept es)

/-- Via satellite NG-RAN, whatever the 5GMM cause: the UE stores the TAIs received in the IE for the list of "5GS forbidden tracking areas for regional provision of service" that belong to the serving PLMN or an equivalent PLMN into this list, if not already stored. The same after a SERVICE REJECT and, whatever the access, after a SERVICE ACCEPT. The same after a REGISTRATION REJECT and, whatever the access, after a REGISTRATION ACCEPT. -/
abbrev storesRegional : Rule (Step getsForbiddenTais .trackingArea) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteAccess ∨ x.isNot serviceRefused) ∧ x.is listedForRegional ∧ x.is ofOwnPlmns ∧ ¬ x.is alreadyForRegional ∧ x.concerns [stores taiForRegional]
  demands x := x.done = true
  respected := { facts := [(satelliteAccess, true), (listedForRegional, true), (ofOwnPlmns, true)], deed := stores taiForRegional, done := true }
  broken := { facts := [(satelliteAccess, true), (listedForRegional, true), (ofOwnPlmns, true)], deed := stores taiForRegional, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesRegional.watch : Watch storesRegional where read := fun es => onlyAbout [stores taiForRegional] (ueSteps getsForbiddenTais .trackingArea es ++ sameAfter rejectForbidsTai getsForbiddenTais .trackingArea es ++ taisOfAccept es)

/-- Via satellite NG-RAN: the UE does not store the TAIs received in the IE for the list of "5GS forbidden tracking areas for regional provision of service" that belong neither to the serving PLMN nor to an equivalent PLMN. The same after a SERVICE REJECT and, whatever the access, after a SERVICE ACCEPT. The same after a REGISTRATION REJECT and, whatever the access, after a REGISTRATION ACCEPT. -/
abbrev ignoresOtherRegional : Rule (Step getsForbiddenTais .trackingArea) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteAccess ∨ x.isNot serviceRefused) ∧ x.is listedForRegional ∧ x.isNot ofOwnPlmns ∧ x.concerns [stores taiForRegional]
  demands x := x.done = false
  respected := { facts := [(satelliteAccess, true), (listedForRegional, true), (ofOwnPlmns, false)], deed := stores taiForRegional, done := false }
  broken := { facts := [(satelliteAccess, true), (listedForRegional, true), (ofOwnPlmns, false)], deed := stores taiForRegional, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresOtherRegional.watch : Watch ignoresOtherRegional where read := fun es => onlyAbout [stores taiForRegional] (ueSteps getsForbiddenTais .trackingArea es ++ sameAfter rejectForbidsTai getsForbiddenTais .trackingArea es ++ taisOfAccept es)

/-- Via satellite NG-RAN, the UE ignores the TAIs received that belong neither to the serving PLMN nor to an equivalent PLMN. The same after a SERVICE REJECT and, whatever the access, after a SERVICE ACCEPT. The same after a REGISTRATION REJECT and, whatever the access, after a REGISTRATION ACCEPT. -/
abbrev ignoresForeignTais : Rule (Step getsForbiddenTais .trackingArea) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteAccess ∨ x.isNot serviceRefused) ∧ (x.isNot (carries 0x63) ∨ x.is listedForRegional) ∧ x.isNot ofOwnPlmns ∧ x.concerns [ignores theTai]
  demands x := x.done = true
  respected := { facts := [(satelliteAccess, true), (carries 0x63, false), (ofOwnPlmns, false)], deed := ignores theTai, done := true }
  broken := { facts := [(satelliteAccess, true), (carries 0x63, false), (ofOwnPlmns, false)], deed := ignores theTai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresForeignTais.watch : Watch ignoresForeignTais where read := fun es => onlyAbout [ignores theTai] (ueSteps getsForbiddenTais .trackingArea es ++ sameAfter rejectForbidsTai getsForbiddenTais .trackingArea es ++ taisOfAccept es)

/-- If the Access technology utilization control IE is included, the TAIs received in the IE for the list for roaming are not stored into it. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev utilizationInstead : Rule (Step getsForbiddenTais .trackingArea) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteAccess ∨ x.isNot serviceRefused) ∧ x.is listedForRoaming ∧ x.is (carries 0x63) ∧ x.concerns [stores taiForRoaming]
  demands x := x.done = false
  respected := { facts := [(satelliteAccess, true), (listedForRoaming, true), (carries 0x63, true)], deed := stores taiForRoaming, done := false }
  broken := { facts := [(satelliteAccess, true), (listedForRoaming, true), (carries 0x63, true)], deed := stores taiForRoaming, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def utilizationInstead.watch : Watch utilizationInstead where read := fun es => onlyAbout [stores taiForRoaming] (ueSteps getsForbiddenTais .trackingArea es ++ sameAfter rejectForbidsTai getsForbiddenTais .trackingArea es)

end FiveG.Nas
