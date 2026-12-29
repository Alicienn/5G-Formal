import FiveG.Nas.Reading

/-! What the UE does when the network accepts the service request (24.501 5.6.1.4), and with the PDU sessions that SERVICE ACCEPT or SERVICE REJECT is about (24.501 5.6.1.5). -/
namespace FiveG.Nas

/-- For cases other than h, the UE treats SERVICE ACCEPT as successful completion of the procedure: it resets the service request attempt counter, stops T3517 and enters the state 5GMM-REGISTERED. -/
abbrev acceptCompletesService : Rule (Step (gets serviceAcceptName)) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot (serviceFor caseH) ∧ x.concerns [resets serviceCounter, stops t3517, enters registeredState, completes serviceProcedure]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseH, false)], deed := resets serviceCounter, done := true }
  broken := { facts := [(serviceFor caseH, false)], deed := resets serviceCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptCompletesService.watch : Watch acceptCompletesService where read := fun es => onlyAbout [resets serviceCounter, stops t3517, enters registeredState, completes serviceProcedure] (ueSteps (gets serviceAcceptName) .whole es)

/-- For case d of a UE using control plane CIoT 5GS optimization, the UE also treats the indication from lower layers that the RRC connection has been released as successful completion: it resets the service request attempt counter, stops T3517 and enters the state 5GMM-REGISTERED. -/
abbrev releaseCompletesService : Rule (Step rrcReleased) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is asksControlPlane ∧ x.is (serviceFor caseD) ∧ x.concerns [resets serviceCounter, stops t3517, enters registeredState, completes serviceProcedure]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, true), (serviceFor caseD, true)], deed := resets serviceCounter, done := true }
  broken := { facts := [(asksControlPlane, true), (serviceFor caseD, true)], deed := resets serviceCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseCompletesService.watch : Watch releaseCompletesService where read := fun es => onlyAbout [resets serviceCounter, stops t3517, enters registeredState, completes serviceProcedure] (ueSteps rrcReleased .whole es)

/-- For case h, the UE treats the indication from lower layers that it has changed to S1 mode, or, after a SERVICE REQUEST, to E-UTRA connected to 5GCN, as successful completion of the procedure, and stops T3517. -/
abbrev changeCompletesFallback : Rule (Step changesToEutra) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (serviceFor caseH) ∧ x.is servicePending ∧ (x.is toS1 ∨ x.isNot asksControlPlane) ∧ x.concerns [stops t3517, completes serviceProcedure]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseH, true), (servicePending, true), (toS1, true)], deed := stops t3517, done := true }
  broken := { facts := [(serviceFor caseH, true), (servicePending, true), (toS1, true)], deed := stops t3517, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changeCompletesFallback.watch : Watch changeCompletesFallback where read := fun es => onlyAbout [stops t3517, completes serviceProcedure] (ueSteps changesToEutra .whole es)

/-- A UE operating in single-registration mode that has changed to S1 mode after a service request for emergency services fallback, accepted or not, disables the N1 mode capability for 3GPP access. -/
abbrev changeDisablesN1 : Rule (Step changesToEutra) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.6.1.6A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (serviceFor caseH) ∧ x.is toS1 ∧ x.is singleRegistration ∧ x.concerns [disablesN1 .gpp]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseH, true), (toS1, true), (singleRegistration, true)], deed := disablesN1 .gpp, done := true }
  broken := { facts := [(serviceFor caseH, true), (toS1, true), (singleRegistration, true)], deed := disablesN1 .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changeDisablesN1.watch : Watch changeDisablesN1 where read := fun es => onlyAbout [disablesN1 .gpp] (ueSteps changesToEutra .whole es)

/-- For cases a, b and e, or a, b and d of a UE using control plane CIoT 5GS optimization, if T3540 is not started and the UE did not receive a CONFIGURATION UPDATE COMMAND during the procedure, it may initiate a registration procedure for mobility or periodic registration update. -/
abbrev acceptMayRegister : Rule (Step (gets serviceAcceptName)) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := (x.isFor [caseA, caseB] ∨ x.is (serviceFor caseE) ∧ x.isNot asksControlPlane ∨ x.is (serviceFor caseD) ∧ x.is asksControlPlane) ∧ x.isNot (runs t3540) ∧ x.isNot gotConfigurationUpdate ∧ x.concerns [mobility (comesToSend registrationRequestName)]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseA, true), (runs t3540, false), (gotConfigurationUpdate, false)], deed := mobility (comesToSend registrationRequestName), done := true }
  broken := { facts := [(serviceFor caseA, true), (runs t3540, false), (gotConfigurationUpdate, false)], deed := mobility (comesToSend registrationRequestName), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptMayRegister.watch : Watch acceptMayRegister where read := fun es => onlyAbout [mobility (comesToSend registrationRequestName)] (ueSteps (gets serviceAcceptName) .whole es)

/-- In the same cases, if T3540 is started and the UE receives no CONFIGURATION UPDATE COMMAND before the network releases the N1 NAS signalling connection, or T3540 expires or is stopped, the UE may initiate this registration procedure upon release of the connection. Whether the request was a SERVICE REQUEST is then no longer known: cases d and e both count. -/
abbrev releaseMayRegister : Rule (Step n1Released) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.isFor [caseA, caseB, caseD, caseE] ∧ x.isNot servicePending ∧ x.isNot gotConfigurationUpdate ∧ x.concerns [mobility (comesToSend registrationRequestName)]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseA, true), (servicePending, false), (gotConfigurationUpdate, false)], deed := mobility (comesToSend registrationRequestName), done := true }
  broken := { facts := [(serviceFor caseA, true), (servicePending, false), (gotConfigurationUpdate, false)], deed := mobility (comesToSend registrationRequestName), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseMayRegister.watch : Watch releaseMayRegister where read := fun es => onlyAbout [mobility (comesToSend registrationRequestName)] (ueSteps n1Released .whole es)

/-- If the T3448 value IE of SERVICE ACCEPT indicates neither zero nor deactivated, the UE stops T3448 if it is running, considers the transport of user data via the control plane as successful, and starts T3448 with the value provided. -/
abbrev acceptStartsT3448 : Rule (Step (gets serviceAcceptName)) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is t3448Usable ∧ (x.otherThan (stops t3448) ∨ x.is (runs t3448)) ∧ x.concerns [stops t3448, considersTransport successful, starts t3448, startsAsReceived t3448]
  demands x := x.done = true
  respected := { facts := [(t3448Usable, true)], deed := starts t3448, done := true }
  broken := { facts := [(t3448Usable, true)], deed := starts t3448, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptStartsT3448.watch : Watch acceptStartsT3448 where read := fun es => onlyAbout [stops t3448, considersTransport successful, starts t3448, startsAsReceived t3448] (ueSteps (gets serviceAcceptName) .whole es)

/-- If a UE using 5GS services with control plane CIoT 5GS optimization gets a T3448 value that is zero or deactivated, it ignores the IE and proceeds as if it was not present. -/
abbrev acceptIgnoresT3448 : Rule (Step (gets serviceAcceptName)) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is usesControlPlane ∧ x.is (carries 0x6b) ∧ x.isNot t3448Usable ∧ x.concerns [ignores t3448Ie]
  demands x := x.done = true
  respected := { facts := [(usesControlPlane, true), (carries 0x6b, true), (t3448Usable, false)], deed := ignores t3448Ie, done := true }
  broken := { facts := [(usesControlPlane, true), (carries 0x6b, true), (t3448Usable, false)], deed := ignores t3448Ie, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptIgnoresT3448.watch : Watch acceptIgnoresT3448 where read := fun es => onlyAbout [ignores t3448Ie] (ueSteps (gets serviceAcceptName) .whole es)

/-- Without a T3448 value, or with one to be ignored, the UE does not start T3448. -/
abbrev acceptStartsNoT3448 : Rule (Step (gets serviceAcceptName)) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is usesControlPlane ∧ x.isNot t3448Usable ∧ x.concerns [starts t3448]
  demands x := x.done = false
  respected := { facts := [(usesControlPlane, true), (t3448Usable, false)], deed := starts t3448, done := false }
  broken := { facts := [(usesControlPlane, true), (t3448Usable, false)], deed := starts t3448, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptStartsNoT3448.watch : Watch acceptStartsNoT3448 where read := fun es => onlyAbout [starts t3448] (ueSteps (gets serviceAcceptName) .whole es)

/-- If the UE in 5GMM-IDLE mode sent CONTROL PLANE SERVICE REQUEST and SERVICE ACCEPT gives no T3448 value, or one to be ignored, the UE stops T3448 if it is running. -/
abbrev acceptStopsT3448 : Rule (Step (gets serviceAcceptName)) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is asksControlPlane ∧ x.is fromIdle ∧ x.isNot t3448Usable ∧ x.is (runs t3448) ∧ x.concerns [stops t3448]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, true), (fromIdle, true), (t3448Usable, false), (runs t3448, true)], deed := stops t3448, done := true }
  broken := { facts := [(asksControlPlane, true), (fromIdle, true), (t3448Usable, false), (runs t3448, true)], deed := stops t3448, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptStopsT3448.watch : Watch acceptStopsT3448 where read := fun es => onlyAbout [stops t3448] (ueSteps (gets serviceAcceptName) .whole es)

/-- For each TAI that the UE stores in one of the two lists of 5GS forbidden tracking areas because of SERVICE ACCEPT, it removes this TAI from the stored TAI list if present. -/
abbrev storedTaiLeavesList : Rule (Step (gets serviceAcceptName) .trackingArea) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is ofOwnPlmns ∧ (x.is listedForRoaming ∧ ¬ x.is alreadyForRoaming ∨ x.is listedForRegional ∧ ¬ x.is alreadyForRegional) ∧ x.concerns [deletes taiInTaiList]
  demands x := x.done = true
  respected := { facts := [(ofOwnPlmns, true), (listedForRoaming, true)], deed := deletes taiInTaiList, done := true }
  broken := { facts := [(ofOwnPlmns, true), (listedForRoaming, true)], deed := deletes taiInTaiList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedTaiLeavesList.watch : Watch storedTaiLeavesList where read := fun es => onlyAbout [deletes taiInTaiList] (ueSteps (gets serviceAcceptName) .trackingArea es)

/-- If the PDU session status IE of SERVICE ACCEPT, or of an integrity protected SERVICE REJECT, indicates a PDU session of the access of the message as inactive, while it is neither in PDU SESSION INACTIVE nor in PDU SESSION ACTIVE PENDING in the UE, the UE performs a local release of it, if it is a single access PDU session or an MA PDU session with user plane resources on this access only. -/
abbrev answerReleasesSessions : Rule (Step getsServiceAnswer .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.here ∧ x.is answerInactive ∧ (x.isNot serviceRefused ∨ x.is integrityProtected) ∧ x.isNot activePending ∧ (x.isNot maSession ∨ x.notElsewhere) ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (sessionOn .gpp, true), (answerInactive, true), (serviceRefused, false), (activePending, false), (maSession, false)], deed := releases, done := true }
  broken := { facts := [(over .gpp, true), (sessionOn .gpp, true), (answerInactive, true), (serviceRefused, false), (activePending, false), (maSession, false)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerReleasesSessions.watch : Watch answerReleasesSessions where read := fun es => onlyAbout [releases] (ueSteps getsServiceAnswer .session es)

/-- For an MA PDU session with user plane resources on both accesses, the UE then performs a local release of the user plane resources on the access of the message. -/
abbrev answerFreesUserPlane : Rule (Step getsServiceAnswer .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is maSession ∧ x.here ∧ x.elsewhere ∧ x.is answerInactive ∧ (x.isNot serviceRefused ∨ x.is integrityProtected) ∧ x.isNot activePending ∧ (∃ a ∈ Access.all, x.is (over a) ∧ x.deed.access = some a) ∧ x.concerns [releasesUserPlane .gpp, releasesUserPlane .non]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (maSession, true), (sessionOn .gpp, true), (sessionOn .non, true), (answerInactive, true), (serviceRefused, false), (activePending, false)], deed := releasesUserPlane .gpp, done := true }
  broken := { facts := [(over .gpp, true), (maSession, true), (sessionOn .gpp, true), (sessionOn .non, true), (answerInactive, true), (serviceRefused, false), (activePending, false)], deed := releasesUserPlane .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerFreesUserPlane.watch : Watch answerFreesUserPlane where read := fun es => onlyAbout [releasesUserPlane .gpp, releasesUserPlane .non] (ueSteps getsServiceAnswer .session es)

/-- With SERVICE ACCEPT, the UE does not release a PDU session that is not indicated as inactive, or that is in PDU SESSION ACTIVE PENDING, nor an MA PDU session that keeps user plane resources on the other access. -/
abbrev answerKeepsSessions : Rule (Step getsServiceAnswer .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot serviceRefused ∧ x.here ∧ (x.isNot answerInactive ∨ x.is activePending ∨ x.is maSession ∧ x.elsewhere) ∧ x.concerns [releases]
  demands x := x.done = false
  respected := { facts := [(serviceRefused, false), (over .gpp, true), (sessionOn .gpp, true), (answerInactive, false)], deed := releases, done := false }
  broken := { facts := [(serviceRefused, false), (over .gpp, true), (sessionOn .gpp, true), (answerInactive, false)], deed := releases, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerKeepsSessions.watch : Watch answerKeepsSessions where read := fun es => onlyAbout [releases] (ueSteps getsServiceAnswer .session es)

/-- If the PDU session released this way is associated with multicast MBS sessions, the UE locally leaves them. For an MA PDU session with user plane resources on both accesses, this is so after SERVICE ACCEPT if those over 3GPP access are released. -/
abbrev answerLeavesMulticast : Rule (Step getsServiceAnswer .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is inMulticast ∧ x.here ∧ x.is answerInactive ∧ (x.isNot serviceRefused ∨ x.is integrityProtected) ∧ x.isNot activePending ∧ (x.isNot maSession ∨ x.notElsewhere ∨ x.is (over .gpp) ∨ x.is serviceRefused) ∧ x.concerns [leavesMulticast]
  demands x := x.done = true
  respected := { facts := [(inMulticast, true), (over .gpp, true), (sessionOn .gpp, true), (answerInactive, true), (serviceRefused, false), (activePending, false), (maSession, false)], deed := leavesMulticast, done := true }
  broken := { facts := [(inMulticast, true), (over .gpp, true), (sessionOn .gpp, true), (answerInactive, true), (serviceRefused, false), (activePending, false), (maSession, false)], deed := leavesMulticast, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answerLeavesMulticast.watch : Watch answerLeavesMulticast where read := fun es => onlyAbout [leavesMulticast] (ueSteps getsServiceAnswer .session es)

/-- If the PDU session released this way has the identity used in a CONTROL PLANE SERVICE REQUEST with CIoT user data, the UE determines that these data were not successfully sent. -/
abbrev acceptTellsUnsent : Rule (Step getsServiceAnswer .session) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot serviceRefused ∧ x.is dataForIt ∧ x.here ∧ x.is answerInactive ∧ x.isNot activePending ∧ x.concerns [considersUnsent]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, false), (dataForIt, true), (over .gpp, true), (sessionOn .gpp, true), (answerInactive, true), (activePending, false)], deed := considersUnsent, done := true }
  broken := { facts := [(serviceRefused, false), (dataForIt, true), (over .gpp, true), (sessionOn .gpp, true), (answerInactive, true), (activePending, false)], deed := considersUnsent, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptTellsUnsent.watch : Watch acceptTellsUnsent where read := fun es => onlyAbout [considersUnsent] (ueSteps getsServiceAnswer .session es)

/-- If the PDU session reactivation result IE of SERVICE ACCEPT indicates that the user-plane resources have been reactivated for a PDU session that the Allowed PDU session status IE of the request allowed, the UE considers it to be associated with 3GPP access. -/
abbrev acceptMovesSession : Rule (Step getsServiceAnswer .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot serviceRefused ∧ x.is (carries 0x26) ∧ x.is allowedUp ∧ x.isNot answerFailed ∧ x.concerns [associates .gpp]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, false), (carries 0x26, true), (allowedUp, true), (answerFailed, false)], deed := associates .gpp, done := true }
  broken := { facts := [(serviceRefused, false), (carries 0x26, true), (allowedUp, true), (answerFailed, false)], deed := associates .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptMovesSession.watch : Watch acceptMovesSession where read := fun es => onlyAbout [associates .gpp] (ueSteps getsServiceAnswer .session es)

/-- If this IE indicates that the user-plane resources cannot be established for such a PDU session, the UE considers it to be associated with non-3GPP access. -/
abbrev acceptLeavesSession : Rule (Step getsServiceAnswer .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot serviceRefused ∧ x.is (carries 0x26) ∧ x.is allowedUp ∧ x.is answerFailed ∧ x.concerns [associates .non]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, false), (carries 0x26, true), (allowedUp, true), (answerFailed, true)], deed := associates .non, done := true }
  broken := { facts := [(serviceRefused, false), (carries 0x26, true), (allowedUp, true), (answerFailed, true)], deed := associates .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptLeavesSession.watch : Watch acceptLeavesSession where read := fun es => onlyAbout [associates .non] (ueSteps getsServiceAnswer .session es)

end FiveG.Nas
