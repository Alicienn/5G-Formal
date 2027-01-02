import FiveG.Nas.Reading

/-! When a UE starts the service request procedure, and when it does not (24.501 5.6.1.1, 5.6.1.2.1, 5.6.1.2.2, 5.6.1.5 for #28, 5.6.1.7). -/
namespace FiveG.Nas

/-! What keeps the UE from starting the procedure, and what lets it start nevertheless: a paging or a notification (cases a, b, g, p), high priority access, emergency services or their fallback (case h), and more for each timer. -/

/-- T3525 (24.501 5.6.1.7 a). -/
def Step.freeOfT3525 {c : Act} {p : Part} (x : Step c p) : Prop :=
  x.isNot (runs t3525) ∨ x.exempt [highPriority, forEmergency, hasEmergency, onNewPlmn] [caseA, caseB, caseG, caseP, caseH, caseQ] ∨ x.exceptional
instance {c : Act} {p : Part} (x : Step c p) : Decidable x.freeOfT3525 := by unfold Step.freeOfT3525; infer_instance
abbrev Step.heldByT3525 {c : Act} {p : Part} (x : Step c p) : Prop :=
  x.is (runs t3525) ∧ x.notExempt [highPriority, forEmergency, hasEmergency, onNewPlmn] [caseA, caseB, caseG, caseP, caseH, caseQ] ∧ x.notExceptional
/-- T3346 (24.501 5.6.1.7 c). -/
def Step.freeOfT3346 {c : Act} {p : Part} (x : Step c p) : Prop :=
  x.isNot (runs t3346) ∨ x.exempt [highPriority, forEmergency, hasEmergency] [caseA, caseB, caseG, caseP, caseH, caseO] ∨ x.elevated ∨ (x.exceptional ∧ x.is noExceptionBackOff)
instance {c : Act} {p : Part} (x : Step c p) : Decidable x.freeOfT3346 := by unfold Step.freeOfT3346; infer_instance
abbrev Step.heldByT3346 {c : Act} {p : Part} (x : Step c p) : Prop :=
  x.is (runs t3346) ∧ x.notExempt [highPriority, forEmergency, hasEmergency] [caseA, caseB, caseG, caseP, caseH, caseO] ∧ x.notElevated ∧ (x.notExceptional ∨ x.isNot noExceptionBackOff)
/-- T3447 (24.501 5.6.1.7 k). -/
def Step.freeOfT3447 {c : Act} {p : Part} (x : Step c p) : Prop :=
  x.isNot (runs t3447) ∨ x.exempt [highPriority, forEmergency, hasEmergency, reachedWhileConnected] [caseA, caseP, caseH, caseO] ∨ x.elevated ∨ x.exceptional
instance {c : Act} {p : Part} (x : Step c p) : Decidable x.freeOfT3447 := by unfold Step.freeOfT3447; infer_instance
abbrev Step.heldByT3447 {c : Act} {p : Part} (x : Step c p) : Prop :=
  x.is (runs t3447) ∧ x.notExempt [highPriority, forEmergency, hasEmergency, reachedWhileConnected] [caseA, caseP, caseH, caseO] ∧ x.notElevated ∧ x.notExceptional
/-- T3448, for transport of user data via the control plane from 5GMM-IDLE mode (24.501 5.6.1.7 m). -/
def Step.freeOfT3448 {c : Act} {p : Part} (x : Step c p) : Prop :=
  x.isNot (runs t3448) ∨ x.isNot viaControlPlane ∨ x.is (connected .gpp) ∨ x.exempt [highPriority, forEmergency] [caseH] ∨ (x.is usesControlPlane ∧ x.isFor [caseA, caseP]) ∨ x.exceptional
instance {c : Act} {p : Part} (x : Step c p) : Decidable x.freeOfT3448 := by unfold Step.freeOfT3448; infer_instance
abbrev Step.heldByT3448 {c : Act} {p : Part} (x : Step c p) : Prop :=
  x.is (runs t3448) ∧ x.is viaControlPlane ∧ x.isNot (connected .gpp) ∧ x.notExempt [highPriority, forEmergency] [caseA, caseP, caseH] ∧ x.notExceptional
/-- A non-allowed area, with what is refused there (24.501 5.6.1.2.1, 5.6.1.5 #28). -/
def Step.freeOfArea {c : Act} {p : Part} (x : Step c p) : Prop :=
  (x.isNot nonAllowedArea ∨ x.exempt [highPriority, forEmergency] [caseA, caseB, caseG, caseP, caseH] ∨ x.elevated) ∧
  (x.isNot refusedElevated ∨ x.exempt [highPriority, forEmergency] [caseA, caseB, caseG, caseP, caseH]) ∧ x.isNot refusedHighPriority
instance {c : Act} {p : Part} (x : Step c p) : Decidable x.freeOfArea := by unfold Step.freeOfArea; infer_instance
abbrev Step.heldByArea {c : Act} {p : Part} (x : Step c p) : Prop :=
  x.is nonAllowedArea ∧ x.notExempt [highPriority, forEmergency] [caseA, caseB, caseG, caseP, caseH] ∧ x.notElevated
/-- What 5.6.1.1 and 5.6.1.2 ask of the request itself: no request of release while emergency services last, no answer to paging that a MUSIM UE may refuse, nothing for a PDU session for LADN out of its area, no second emergency session beside that of the other access; and case h only where 5.6.1.2.2 names the message. -/
def Step.askable {c : Act} {p : Part} (x : Step c p) : Prop :=
  ((x.isNot (serviceFor caseO) ∧ x.isNot (serviceFor caseP)) ∨ (x.isNot registeredForEmergency ∧ x.isNot hasEmergency ∧ x.isNot recentEmergency)) ∧
  (x.isNot (serviceFor caseA) ∨ x.isNot musimUe) ∧ x.isNot signallingForDistantLadn ∧ x.isNot dataForDistantLadn ∧
  (x.isNot (serviceFor caseH) ∨ x.isNot usesControlPlane ∨ (x.is wbN1 ∧ x.isNot hasControlPlaneOnly)) ∧ (x.isNot forEmergency ∨ x.isNot emergencyOnOther ∨ x.is emergencyHandover)
instance {c : Act} {p : Part} (x : Step c p) : Decidable x.askable := by unfold Step.askable; infer_instance

/-- When a criterion of 5.6.1.1 is met, cases a) to q), the UE invokes the service request procedure: it sends SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST, if its 5GS update status is 5U1 UPDATED, the current TAI is in its TAI list, no 5GMM specific procedure is ongoing, no service request is under way, and nothing else that 5.6.1 names prevents it. Left out: a MUSIM UE that is paged, which NOTE 4 allows not to answer, and case h of a UE using control plane CIoT 5GS optimization outside WB-N1 mode or with a PDU session for control plane only, for which 5.6.1.2.2 names no message. -/
abbrev invokesService : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.1"⟩, ⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩, ⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is updated ∧ x.is inTaiList ∧ x.isNot specificProcedure ∧ x.isNot servicePending ∧ x.freeOfT3525 ∧ x.freeOfT3346 ∧ x.freeOfT3447 ∧ x.freeOfT3448 ∧ x.freeOfArea ∧ x.askable ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = true
  respected := { facts := [(updated, true), (inTaiList, true), (specificProcedure, false), (servicePending, false), (runs t3525, false), (runs t3346, false), (runs t3447, false), (runs t3448, false), (nonAllowedArea, false), (refusedElevated, false), (refusedHighPriority, false), (registeredForEmergency, false), (hasEmergency, false), (recentEmergency, false), (musimUe, false), (signallingForDistantLadn, false), (dataForDistantLadn, false), (usesControlPlane, false), (forEmergency, false), (emergencyOnOther, false), (serviceFor caseO, false), (serviceFor caseP, false), (serviceFor caseA, false), (serviceFor caseH, false)], deed := comesToSend anyServiceRequest, done := true }
  broken := { facts := [(updated, true), (inTaiList, true), (specificProcedure, false), (servicePending, false), (runs t3525, false), (runs t3346, false), (runs t3447, false), (runs t3448, false), (nonAllowedArea, false), (refusedElevated, false), (refusedHighPriority, false), (registeredForEmergency, false), (hasEmergency, false), (recentEmergency, false), (musimUe, false), (signallingForDistantLadn, false), (dataForDistantLadn, false), (usesControlPlane, false), (forEmergency, false), (emergencyOnOther, false), (serviceFor caseO, false), (serviceFor caseP, false), (serviceFor caseA, false), (serviceFor caseH, false)], deed := comesToSend anyServiceRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invokesService.watch : Watch invokesService where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps (toRequestService []) .whole es)

/-- The UE does not initiate the service request procedure when its 5GS update status is not 5U1 UPDATED, when the current TAI is not in its TAI list, or while a 5GMM specific procedure is ongoing. -/
abbrev invokesOnlyIfUpdated : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isNot updated ∨ x.isNot inTaiList ∨ x.is specificProcedure) ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = false
  respected := { facts := [(updated, false)], deed := comesToSend anyServiceRequest, done := false }
  broken := { facts := [(updated, false)], deed := comesToSend anyServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invokesOnlyIfUpdated.watch : Watch invokesOnlyIfUpdated where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps (toRequestService []) .whole es)

/-- In the state 5GMM-SERVICE-REQUEST-INITIATED, the UE does not invoke the service request procedure. Left out: the one case that 5.6.1.1 sets apart, a request of upper layers for emergency services or their fallback while the pending request, sent in 5GMM-IDLE mode, has another service type: the UE may then abort this one and start again. -/
abbrev invokesOnce : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ (x.isNot (serviceFor caseH) ∧ x.isNot forEmergency ∨ x.isNot fromIdle ∨ x.is urgent) ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = false
  respected := { facts := [(servicePending, true), (serviceFor caseH, false), (forEmergency, false)], deed := comesToSend anyServiceRequest, done := false }
  broken := { facts := [(servicePending, true), (serviceFor caseH, false), (forEmergency, false)], deed := comesToSend anyServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invokesOnce.watch : Watch invokesOnce where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps (toRequestService []) .whole es)

/-- While a service request triggered in 5GMM-IDLE mode is pending with another service type than "emergency services" and "emergency services fallback", the UE may abort it, stop T3517 and initiate a new one upon an upper layer request for emergency services or emergency services fallback. Left out: a UE that another sentence keeps from initiating any service request. -/
abbrev restartsForEmergency : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is servicePending ∧ x.is fromIdle ∧ x.isNot urgent ∧ (x.is (serviceFor caseH) ∨ x.is forEmergency) ∧ ¬ x.isNot updated ∧ ¬ x.isNot inTaiList ∧ (∀ f ∈ [specificProcedure, refusedHighPriority, dataForDistantLadn, signallingForDistantLadn], ¬ x.is f) ∧ x.concerns [aborts serviceProcedure, stops t3517, comesToSend anyServiceRequest]
  demands x := x.done = true
  respected := { facts := [(servicePending, true), (fromIdle, true), (urgent, false), (serviceFor caseH, true)], deed := aborts serviceProcedure, done := true }
  broken := { facts := [(servicePending, true), (fromIdle, true), (urgent, false), (serviceFor caseH, true)], deed := aborts serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartsForEmergency.watch : Watch restartsForEmergency where read := fun es => onlyAbout [aborts serviceProcedure, stops t3517, comesToSend anyServiceRequest] (ueSteps (toRequestService []) .whole es)

/-- A MUSIM UE that is registered for emergency services, has an emergency PDU session, or has completed emergency services less than an implementation-specific time ago, does not initiate the service request procedure to request the release of the NAS signalling connection. -/
abbrev noReleaseInEmergency : Rule (Step (toRequestService [caseO, caseP])) where
  sources := [⟨"24.501", "5.6.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is registeredForEmergency ∨ x.is hasEmergency ∨ x.is recentEmergency) ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = false
  respected := { facts := [(registeredForEmergency, true)], deed := comesToSend anyServiceRequest, done := false }
  broken := { facts := [(registeredForEmergency, true)], deed := comesToSend anyServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noReleaseInEmergency.watch : Watch noReleaseInEmergency where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps (toRequestService [caseO, caseP]) .whole es)

/-- When the UE is outside the LADN service area, it does not use the procedure to initiate transfer of user data, or of CIoT user data via the control plane, for a PDU session for LADN, nor for PDU session management signalling related to it, other than its release or the indication of a change of 3GPP PS data off UE status. -/
abbrev noServiceForDistantLadn : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is dataForDistantLadn ∨ x.is signallingForDistantLadn ∧ x.isNot ladnReleaseOrDataOff) ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = false
  respected := { facts := [(dataForDistantLadn, true)], deed := comesToSend anyServiceRequest, done := false }
  broken := { facts := [(dataForDistantLadn, true)], deed := comesToSend anyServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServiceForDistantLadn.watch : Watch noServiceForDistantLadn where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps (toRequestService []) .whole es)

/-- A UE that uses 5GS services with control plane CIoT 5GS optimization starts the procedure with CONTROL PLANE SERVICE REQUEST, not with SERVICE REQUEST; any other UE with SERVICE REQUEST, not with CONTROL PLANE SERVICE REQUEST. -/
abbrev controlPlaneMessage : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is usesControlPlane ∧ x.deed = comesToSend serviceRequestName ∨ x.isNot usesControlPlane ∧ x.deed = comesToSend controlPlaneRequestName) ∧ x.concerns [comesToSend serviceRequestName, comesToSend controlPlaneRequestName]
  demands x := x.done = false
  respected := { facts := [(usesControlPlane, true)], deed := comesToSend serviceRequestName, done := false }
  broken := { facts := [(usesControlPlane, true)], deed := comesToSend serviceRequestName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlPlaneMessage.watch : Watch controlPlaneMessage where read := fun es => onlyAbout [comesToSend serviceRequestName, comesToSend controlPlaneRequestName] (ueSteps (toRequestService []) .whole es)

/-- In a non-allowed area, or outside the allowed area, the UE does not initiate the service request procedure except for emergency services, high priority access, responding to paging or notification, or indicating a change of 3GPP PS data off UE status. Emergency services fallback counts as emergency services. -/
abbrev heldInNonAllowedArea : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.heldByArea ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = false
  respected := { facts := [(nonAllowedArea, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseC, false)], deed := comesToSend anyServiceRequest, done := false }
  broken := { facts := [(nonAllowedArea, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseC, false)], deed := comesToSend anyServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heldInNonAllowedArea.watch : Watch heldInNonAllowedArea where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps (toRequestService []) .whole es)

/-- After a SERVICE REJECT with #28 to a request with "elevated signalling", until the UE enters an allowed area or leaves a non-allowed area, it does not re-initiate the procedure except for emergency services, high priority access or responding to paging or notification. -/
abbrev heldAfterElevated : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is refusedElevated ∧ x.notExempt [highPriority, forEmergency] [caseA, caseB, caseG, caseP, caseH] ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = false
  respected := { facts := [(refusedElevated, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false)], deed := comesToSend anyServiceRequest, done := false }
  broken := { facts := [(refusedElevated, true), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false)], deed := comesToSend anyServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heldAfterElevated.watch : Watch heldAfterElevated where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps (toRequestService []) .whole es)

/-- After a SERVICE REJECT with #28 to a request with "high priority access", when the network indicates that high priority access UEs are not exempt from service area restrictions, the UE performs neither the service request procedure nor the registration procedure for mobility and periodic registration update until it enters an allowed area or leaves a non-allowed area. -/
abbrev heldAfterHighPriority : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is refusedHighPriority ∧ x.concerns [comesToSend anyServiceRequest, mobility (comesToSend registrationRequestName)]
  demands x := x.done = false
  respected := { facts := [(refusedHighPriority, true)], deed := comesToSend anyServiceRequest, done := false }
  broken := { facts := [(refusedHighPriority, true)], deed := comesToSend anyServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heldAfterHighPriority.watch : Watch heldAfterHighPriority where read := fun es => onlyAbout [comesToSend anyServiceRequest, mobility (comesToSend registrationRequestName)] (ueSteps (toRequestService []) .whole es)

/-- After a SERVICE REJECT with #28 to a request with "high priority access", the UE may perform the service request procedure or the registration procedure for mobility and periodic registration update, unless the network indicates that high priority access UEs are not exempt from service area restrictions. -/
abbrev mayTryAgainWithHighPriority : Rule (Step (rejectedService [28])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is (serviceTypeIs 5) ∧ x.isNot highPriorityNotExempt ∧ x.concerns [comesToSend anyServiceRequest, mobility (comesToSend registrationRequestName)]
  demands x := x.done = true
  respected := { facts := [(serviceTypeIs 5, true), (highPriorityNotExempt, false)], deed := comesToSend anyServiceRequest, done := true }
  broken := { facts := [(serviceTypeIs 5, true), (highPriorityNotExempt, false)], deed := comesToSend anyServiceRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTryAgainWithHighPriority.watch : Watch mayTryAgainWithHighPriority where read := fun es => onlyAbout [comesToSend anyServiceRequest, mobility (comesToSend registrationRequestName)] (ueSteps (rejectedService [28]) .whole es)

/-- Until T3525 expires, the UE does not attempt a service request, unless: it responds to paging or notification; it is configured for high priority access; the request is to establish an emergency PDU session or for emergency services fallback; it has an emergency PDU session; it is registered in a new PLMN or SNPN; in NB-N1 mode, it may use exception data reporting; or it supports the reconnection due to RAN timing synchronization status change and is told of such a change. -/
abbrev heldByT3525 : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.heldByT3525 ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = false
  respected := { facts := [(runs t3525, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (onNewPlmn, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseQ, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := false }
  broken := { facts := [(runs t3525, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (onNewPlmn, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseQ, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heldByT3525.watch : Watch heldByT3525 where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps (toRequestService []) .whole es)

/-- While T3346 is running, the UE does not start the procedure, unless: it receives a paging, or a NOTIFICATION over one access for the other one where it is in 5GMM-IDLE mode; it is configured for high priority access; it has or is establishing an emergency PDU session; the request is for emergency services fallback or elevated signalling; in NB-N1 mode, it may use exception data reporting and T3346 was not started with "mo-ExceptionData"; or it is a MUSIM UE in 5GMM-CONNECTED mode that requests the release of the connection. -/
abbrev heldByT3346 : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.7"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.heldByT3346 ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = false
  respected := { facts := [(runs t3346, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := false }
  broken := { facts := [(runs t3346, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heldByT3346.watch : Watch heldByT3346 where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps (toRequestService []) .whole es)

/-- While T3447 is running, the UE does not start any service request procedure, unless: in 5GMM-IDLE mode it receives a paging request; it is configured for high priority access; it has or is establishing a PDU session for emergency services; the request is for emergency services fallback or elevated signalling; in 5GMM-CONNECTED mode it receives mobile terminated signalling or downlink data; it is a MUSIM UE that requests the release of the connection; or in NB-N1 mode it may use exception data reporting. -/
abbrev heldByT3447 : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.heldByT3447 ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = false
  respected := { facts := [(runs t3447, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (reachedWhileConnected, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := false }
  broken := { facts := [(runs t3447, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (reachedWhileConnected, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heldByT3447.watch : Watch heldByT3447 where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps (toRequestService []) .whole es)

/-- While T3448 is running, the UE in 5GMM-IDLE mode does not initiate the procedure for transport of user data via the control plane, unless: it is configured for high priority access; it only uses 5GS services with control plane CIoT 5GS optimization and received a paging request; in NB-N1 mode it may use exception data reporting; or the request is for emergency services or their fallback. -/
abbrev heldByT3448 : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.heldByT3448 ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = false
  respected := { facts := [(runs t3448, true), (viaControlPlane, true), (connected .gpp, false), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := false }
  broken := { facts := [(runs t3448, true), (viaControlPlane, true), (connected .gpp, false), (highPriority, false), (forEmergency, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (nbN1, false)], deed := comesToSend anyServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heldByT3448.watch : Watch heldByT3448 where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps (toRequestService []) .whole es)

/-- While T3346, T3447 or T3448 keeps the UE from starting the procedure, it stays in the current serving cell and applies the normal cell reselection process; for T3346, if it is in 5GMM-IDLE mode. -/
abbrev heldStaysInCell : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.heldByT3346 ∧ x.isNot (connected .gpp) ∨ x.heldByT3447 ∨ x.heldByT3448) ∧ x.concerns [performs staysInCell, performs cellReselection]
  demands x := x.done = true
  respected := { facts := [(runs t3447, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (reachedWhileConnected, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false)], deed := performs staysInCell, done := true }
  broken := { facts := [(runs t3447, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (reachedWhileConnected, false), (serviceFor caseA, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false)], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heldStaysInCell.watch : Watch heldStaysInCell where read := fun es => onlyAbout [performs staysInCell, performs cellReselection] (ueSteps (toRequestService []) .whole es)

/-- If T3346 keeps the UE from starting the procedure for an MO MMTEL voice call (access category 4), an MO MMTEL video call (5) or MO IMS registration related signalling (9), upper layers are notified that it was not initiated due to congestion. -/
abbrev heldNotice : Rule (Step (toRequestService [])) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.heldByT3346 ∧ (∃ n ∈ [4, 5, 9], x.is (accessCategory n)) ∧ x.concerns [performs congestionNotice]
  demands x := x.done = true
  respected := { facts := [(runs t3346, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (accessCategory 4, true)], deed := performs congestionNotice, done := true }
  broken := { facts := [(runs t3346, true), (highPriority, false), (forEmergency, false), (hasEmergency, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (serviceFor caseH, false), (serviceFor caseO, false), (serviceFor caseC, false), (nbN1, false), (accessCategory 4, true)], deed := performs congestionNotice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heldNotice.watch : Watch heldNotice where read := fun es => onlyAbout [performs congestionNotice] (ueSteps (toRequestService []) .whole es)

/-- If, while T3346 is running, the UE receives a paging with access type "Non-3GPP access", non-3GPP access is available and the UE is in 5GMM-REGISTERED.NORMAL-SERVICE over it, the UE stops T3346 and sends SERVICE REQUEST over non-3GPP access. -/
abbrev pagedForNon3gppDespiteT3346 : Rule (Step (toRequestService [caseA])) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (runs t3346) ∧ x.is pagedForNon3gpp ∧ x.is normalOverNon3gpp ∧ x.concerns [stops t3346, (comesToSend serviceRequestName).over .non]
  demands x := x.done = true
  respected := { facts := [(runs t3346, true), (pagedForNon3gpp, true), (normalOverNon3gpp, true)], deed := stops t3346, done := true }
  broken := { facts := [(runs t3346, true), (pagedForNon3gpp, true), (normalOverNon3gpp, true)], deed := stops t3346, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagedForNon3gppDespiteT3346.watch : Watch pagedForNon3gppDespiteT3346 where read := fun es => onlyAbout [stops t3346, (comesToSend serviceRequestName).over .non] (ueSteps (toRequestService [caseA]) .whole es)

/-- When T3346, T3447 or T3448 expires, T3346 or T3447 is stopped, or lower layers indicate that the barring is alleviated for the access category of the access attempt, the UE starts the procedure if it is still necessary and nothing else holds it. -/
abbrev startsOnceFree : Rule (Step barrierGone) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is serviceNeeded ∧ x.is updated ∧ x.is inTaiList ∧ x.isNot specificProcedure ∧ x.isNot servicePending ∧ (∀ t ∈ [t3346, t3447, t3448, t3525], x.isNot (runs t) ∨ x.deed = comesToSend anyServiceRequest ∧ x.reason = "" ∧ x.is (expires t)) ∧ x.isNot nonAllowedArea ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = true
  respected := { facts := [(serviceNeeded, true), (updated, true), (inTaiList, true), (specificProcedure, false), (servicePending, false), (runs t3346, false), (runs t3447, false), (runs t3448, false), (runs t3525, false), (nonAllowedArea, false)], deed := comesToSend anyServiceRequest, done := true }
  broken := { facts := [(serviceNeeded, true), (updated, true), (inTaiList, true), (specificProcedure, false), (servicePending, false), (runs t3346, false), (runs t3447, false), (runs t3448, false), (runs t3525, false), (nonAllowedArea, false)], deed := comesToSend anyServiceRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsOnceFree.watch : Watch startsOnceFree where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps barrierGone .whole es)

/-- The UE initiates the procedure by sending SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST; it starts T3517 and enters the state 5GMM-SERVICE-REQUEST-INITIATED. -/
abbrev startsProcedure : Rule (Step (sendsEither [])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [starts t3517, enters serviceInitiated]
  demands x := x.done = true
  respected := { facts := [], deed := starts t3517, done := true }
  broken := { facts := [], deed := starts t3517, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsProcedure.watch : Watch startsProcedure where read := fun es => onlyAbout [starts t3517, enters serviceInitiated] (ueSteps (sendsEither []) .whole es)

/-- The UE in 5GMM-CONNECTED mode with RRC inactive indication over 3GPP access, and in 5GMM-CONNECTED mode over non-3GPP access, that receives over non-3GPP access a NOTIFICATION with access type 3GPP access, goes to 5GMM-IDLE mode over 3GPP access and initiates the service request procedure over 3GPP access. -/
abbrev notifiedWhileInactive : Rule (Step (gets notificationName)) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is rrcInactive ∧ x.is (connected .non) ∧ x.is (over .non) ∧ x.is (notifiedFor .gpp) ∧ x.concerns [entersIdle.over .gpp, (comesToSend anyServiceRequest).over .gpp]
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true), (connected .non, true), (over .non, true), (notifiedFor .gpp, true)], deed := entersIdle.over .gpp, done := true }
  broken := { facts := [(rrcInactive, true), (connected .non, true), (over .non, true), (notifiedFor .gpp, true)], deed := entersIdle.over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notifiedWhileInactive.watch : Watch notifiedWhileInactive where read := fun es => onlyAbout [entersIdle.over .gpp, (comesToSend anyServiceRequest).over .gpp] (ueSteps (gets notificationName) .whole es)

/-- The service request attempt counter is reset when a registration procedure for mobility and periodic registration update is successfully completed. -/
abbrev updateResetsCounter : Rule (Step registrationDone) where
  sources := [⟨"24.501", "5.6.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is byUpdate ∧ x.concerns [resets serviceCounter]
  demands x := x.done = true
  respected := { facts := [(byUpdate, true)], deed := resets serviceCounter, done := true }
  broken := { facts := [(byUpdate, true)], deed := resets serviceCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateResetsCounter.watch : Watch updateResetsCounter where read := fun es => onlyAbout [resets serviceCounter] (ueSteps registrationDone .whole es)

/-- The service request attempt counter is reset when the UE moves to 5GMM-DEREGISTERED state. -/
abbrev deregistrationResetsCounter : Rule (Step movesToDeregistered) where
  sources := [⟨"24.501", "5.6.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [resets serviceCounter]
  demands x := x.done = true
  respected := { facts := [], deed := resets serviceCounter, done := true }
  broken := { facts := [], deed := resets serviceCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregistrationResetsCounter.watch : Watch deregistrationResetsCounter where read := fun es => onlyAbout [resets serviceCounter] (ueSteps movesToDeregistered .whole es)

end FiveG.Nas
