import FiveG.Nas.Mobility.Vocabulary

/-! 5GMM-CONNECTED mode with RRC inactive indication, and the suspend and resume of the N1 NAS signalling connection (24.501 5.3.1.4, 5.3.1.5). -/
namespace FiveG.Nas

def noInactiveInNbN1Cases : List StepCase :=
  [([connected .gpp, nbN1], [], [entersInactive])]

/-- 5GMM-CONNECTED mode with RRC inactive indication is not supported in NB-N1 mode: a UE in NB-N1 mode does not enter it. -/
abbrev noInactiveInNbN1 : Rule (Step rrcSuspended) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noInactiveInNbN1Cases
  demands x := x.done = false
  respected := { facts := [((connected .gpp), true), (nbN1, true)], deed := entersInactive, done := false }
  broken := { facts := [((connected .gpp), true), (nbN1, true)], deed := entersInactive, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noInactiveInNbN1.watch : Watch noInactiveInNbN1 where read := fun es => onlyAbout (noInactiveInNbN1Cases.flatMap (·.2.2)) (ueSteps rrcSuspended .whole es)

def inactiveWhenSuspendedCases : List StepCase :=
  [([connected .gpp], [nbN1, rrcInactive], [entersInactive])]

/-- In 5GMM-CONNECTED mode over 3GPP access, a UE that lower layers tell that the RRC connection is suspended enters 5GMM-CONNECTED mode with RRC inactive indication. -/
abbrev inactiveWhenSuspended : Rule (Step rrcSuspended) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase inactiveWhenSuspendedCases
  demands x := x.done = true
  respected := { facts := [((connected .gpp), true), (nbN1, false), (rrcInactive, false)], deed := entersInactive, done := true }
  broken := { facts := [((connected .gpp), true), (nbN1, false), (rrcInactive, false)], deed := entersInactive, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveWhenSuspended.watch : Watch inactiveWhenSuspended where read := fun es => onlyAbout (inactiveWhenSuspendedCases.flatMap (·.2.2)) (ueSteps rrcSuspended .whole es)

def restartsEcallTimersWhenInactiveCases : List StepCase :=
  [([connected .gpp, eCallOnlyMode, ecallConnection], [nbN1, rrcInactive], [stops t3444, resets t3444, starts t3444]),
   ([connected .gpp, eCallOnlyMode, testCallConnection], [nbN1, rrcInactive], [stops t3445, resets t3445, starts t3445])]

/-- A UE configured for eCall only mode in 3GPP access that moves to 5GMM-CONNECTED mode with RRC inactive indication stops, resets and starts with its initial value T3444 when the connection was for eCall over IMS, and T3445 when it was for a test or terminal reconfiguration call. -/
abbrev restartsEcallTimersWhenInactive : Rule (Step rrcSuspended) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase restartsEcallTimersWhenInactiveCases
  demands x := x.done = true
  respected := { facts := [((connected .gpp), true), (eCallOnlyMode, true), (ecallConnection, true), (nbN1, false), (rrcInactive, false)], deed := stops t3444, done := true }
  broken := { facts := [((connected .gpp), true), (eCallOnlyMode, true), (ecallConnection, true), (nbN1, false), (rrcInactive, false)], deed := stops t3444, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartsEcallTimersWhenInactive.watch : Watch restartsEcallTimersWhenInactive where read := fun es => onlyAbout (restartsEcallTimersWhenInactiveCases.flatMap (·.2.2)) (ueSteps rrcSuspended .whole es)

def staysInactiveWhenSuspendedAgainCases : List StepCase :=
  [([rrcInactive], [], [staysInactive]),
   ([rrcInactive, pendingTriggeredRequest], [], [reinitiatesPending])]

/-- Already in 5GMM-CONNECTED mode with RRC inactive indication, told again that the RRC connection is suspended, the UE stays in this mode, and re-initiates the pending procedure that had triggered the request to transition to RRC_CONNECTED if it is still needed. -/
abbrev staysInactiveWhenSuspendedAgain : Rule (Step rrcSuspended) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase staysInactiveWhenSuspendedAgainCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true)], deed := staysInactive, done := true }
  broken := { facts := [(rrcInactive, true)], deed := staysInactive, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staysInactiveWhenSuspendedAgain.watch : Watch staysInactiveWhenSuspendedAgain where read := fun es => onlyAbout (staysInactiveWhenSuspendedAgainCases.flatMap (·.2.2)) (ueSteps rrcSuspended .whole es)

def restrictionsAsInIdleCases : List StepCase :=
  [([rrcInactive], [], [asInIdle])]

/-- In 5GMM-CONNECTED mode with RRC inactive indication, the UE applies the mobility restrictions and performs the PLMN selection procedures as in 5GMM-IDLE mode over 3GPP access. -/
abbrev restrictionsAsInIdle : Rule (Step mobilityOrSelection) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase restrictionsAsInIdleCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true)], deed := asInIdle, done := true }
  broken := { facts := [(rrcInactive, true)], deed := asInIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictionsAsInIdle.watch : Watch restrictionsAsInIdle where read := fun es => onlyAbout (restrictionsAsInIdleCases.flatMap (·.2.2)) (ueSteps mobilityOrSelection .whole es)

def asksConnectedWhenTriggeredCases : List StepCase :=
  [([rrcInactive, triggerNasMessage], [forPartialSlice, forValiditySlice, triggerUplinkData], [asksRrcConnected]),
   ([rrcInactive, triggerNasMessage, forPartialSlice, taInSliceList], [forValiditySlice, triggerUplinkData], [asksRrcConnected]),
   ([rrcInactive, triggerNasMessage, forValiditySlice, insideNsAos], [forPartialSlice, triggerUplinkData], [asksRrcConnected]),
   ([rrcInactive, triggerNasMessage, forPartialSlice, taInSliceList, forValiditySlice, insideNsAos], [triggerUplinkData], [asksRrcConnected]),
   ([rrcInactive, triggerUplinkData], [forPartialSlice, supportsLocationValidity, triggerNasMessage], [asksRrcConnected]),
   ([rrcInactive, triggerUplinkData], [forPartialSlice, givenLocationValidity, triggerNasMessage], [asksRrcConnected]),
   ([rrcInactive, triggerUplinkData, forPartialSlice, taInSliceList], [supportsLocationValidity, triggerNasMessage], [asksRrcConnected]),
   ([rrcInactive, triggerUplinkData, forPartialSlice, taInSliceList], [givenLocationValidity, triggerNasMessage], [asksRrcConnected]),
   ([rrcInactive, triggerUplinkData, supportsLocationValidity, givenLocationValidity, insideNsAos], [forPartialSlice, triggerNasMessage], [asksRrcConnected]),
   ([rrcInactive, triggerUplinkData, supportsLocationValidity, givenLocationValidity, insideNsAos, forPartialSlice, taInSliceList], [triggerNasMessage], [asksRrcConnected]),
   ([rrcInactive, triggerPc5], [triggerNasMessage, triggerUplinkData], [asksRrcConnected])]

/-- In 5GMM-CONNECTED mode with RRC inactive indication, the UE asks the lower layers to transition to RRC_CONNECTED for a procedure that needs a NAS message other than a REGISTRATION REQUEST for a radio capability update, unless it establishes a PDU session of an S-NSSAI of the partially allowed NSSAI outside the TAs where it is allowed, or of an S-NSSAI with location validity information outside its NS-AoS; for uplink user data of a session with suspended user-plane resources, unless the S-NSSAI of the session is partially allowed and the TA is not one of its list, or the UE supports and has location validity information and is outside the NS-AoS; and to request resources over PC5. -/
abbrev asksConnectedWhenTriggered : Rule (Step needsConnection) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase asksConnectedWhenTriggeredCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true), (triggerNasMessage, true), (forPartialSlice, false), (forValiditySlice, false), (triggerUplinkData, false)], deed := asksRrcConnected, done := true }
  broken := { facts := [(rrcInactive, true), (triggerNasMessage, true), (forPartialSlice, false), (forValiditySlice, false), (triggerUplinkData, false)], deed := asksRrcConnected, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksConnectedWhenTriggered.watch : Watch asksConnectedWhenTriggered where read := fun es => onlyAbout (asksConnectedWhenTriggeredCases.flatMap (·.2.2)) (ueSteps needsConnection .whole es)

def noConnectedOutsideSliceCases : List StepCase :=
  [([rrcInactive, triggerNasMessage, forPartialSlice], [taInSliceList, triggerUplinkData], [asksRrcConnected]),
   ([rrcInactive, triggerNasMessage, forValiditySlice], [insideNsAos, triggerUplinkData], [asksRrcConnected]),
   ([rrcInactive, triggerUplinkData, forPartialSlice], [taInSliceList, triggerNasMessage], [asksRrcConnected]),
   ([rrcInactive, triggerUplinkData, supportsLocationValidity, givenLocationValidity], [insideNsAos, triggerNasMessage], [asksRrcConnected])]

/-- It does not ask for RRC_CONNECTED in the cases left out: a PDU session of a partially allowed S-NSSAI outside the TAs where it is allowed, or of an S-NSSAI with location validity information outside its NS-AoS; uplink data of a session in the same situation. -/
abbrev noConnectedOutsideSlice : Rule (Step needsConnection) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noConnectedOutsideSliceCases
  demands x := x.done = false
  respected := { facts := [(rrcInactive, true), (triggerNasMessage, true), (forPartialSlice, true), (taInSliceList, false), (triggerUplinkData, false)], deed := asksRrcConnected, done := false }
  broken := { facts := [(rrcInactive, true), (triggerNasMessage, true), (forPartialSlice, true), (taInSliceList, false), (triggerUplinkData, false)], deed := asksRrcConnected, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noConnectedOutsideSlice.watch : Watch noConnectedOutsideSlice where read := fun es => onlyAbout (noConnectedOutsideSliceCases.flatMap (·.2.2)) (ueSteps needsConnection .whole es)

def idleForRcuRegistrationCases : List StepCase :=
  [([rrcInactive, triggerRcuRegistration], [], [entersIdle, registrationAs55132])]

/-- In 5GMM-CONNECTED mode with RRC inactive indication, triggered to send a REGISTRATION REQUEST asking for a radio capability update, the UE moves to 5GMM-IDLE mode over 3GPP access and goes on with the registration for mobility and periodic registration update as 5.5.1.3.2 says. -/
abbrev idleForRcuRegistration : Rule (Step needsConnection) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase idleForRcuRegistrationCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true), (triggerRcuRegistration, true)], deed := entersIdle, done := true }
  broken := { facts := [(rrcInactive, true), (triggerRcuRegistration, true)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleForRcuRegistration.watch : Watch idleForRcuRegistration where read := fun es => onlyAbout (idleForRcuRegistrationCases.flatMap (·.2.2)) (ueSteps needsConnection .whole es)

def connectedAgainFromInactiveCases : List StepCase :=
  [([rrcInactive], [], [entersConnected .gpp])]

/-- Told by lower layers that it has transitioned to RRC_CONNECTED, the UE goes from 5GMM-CONNECTED mode with RRC inactive indication to 5GMM-CONNECTED mode over 3GPP access. -/
abbrev connectedAgainFromInactive : Rule (Step rrcConnectedAgain) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase connectedAgainFromInactiveCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true)], deed := entersConnected .gpp, done := true }
  broken := { facts := [(rrcInactive, true)], deed := entersConnected .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectedAgainFromInactive.watch : Watch connectedAgainFromInactive where read := fun es => onlyAbout (connectedAgainFromInactiveCases.flatMap (·.2.2)) (ueSteps rrcConnectedAgain .whole es)

def idleOnOtherPlmnCases : List StepCase :=
  [([rrcInactive], [], [entersIdle])]

/-- Upon selection of a PLMN or SNPN that is not equivalent to the registered one, the UE in 5GMM-CONNECTED mode with RRC inactive indication triggers a transition to 5GMM-IDLE mode. -/
abbrev idleOnOtherPlmn : Rule (Step selectsOtherPlmn) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase idleOnOtherPlmnCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true)], deed := entersIdle, done := true }
  broken := { facts := [(rrcInactive, true)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleOnOtherPlmn.watch : Watch idleOnOtherPlmn where read := fun es => onlyAbout (idleOnOtherPlmnCases.flatMap (·.2.2)) (ueSteps selectsOtherPlmn .whole es)

/-- The cases of `notIdleOnEquivalent`.
Differs: FiveG.Nas.idleOnOtherPlmnCases, the same cases for another rule -/
def notIdleOnEquivalentCases : List StepCase :=
  [([rrcInactive], [], [entersIdle])]

/-- Entering a PLMN or SNPN of the list of equivalent PLMNs or SNPNs, it does not trigger such a transition. -/
abbrev notIdleOnEquivalent : Rule (Step entersEquivalent) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase notIdleOnEquivalentCases
  demands x := x.done = false
  respected := { facts := [(rrcInactive, true)], deed := entersIdle, done := false }
  broken := { facts := [(rrcInactive, true)], deed := entersIdle, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notIdleOnEquivalent.watch : Watch notIdleOnEquivalent where read := fun es => onlyAbout (notIdleOnEquivalentCases.flatMap (·.2.2)) (ueSteps entersEquivalent .whole es)

/-- The cases of `idleOnRefresh`.
Differs: FiveG.Nas.idleOnOtherPlmnCases, FiveG.Nas.notIdleOnEquivalentCases, the same cases for another rule -/
def idleOnRefreshCases : List StepCase :=
  [([rrcInactive], [], [entersIdle])]

/-- Upon a REFRESH command from the UICC as 5.4.5.3.3 says, the UE in 5GMM-CONNECTED mode with RRC inactive indication triggers a transition to 5GMM-IDLE mode. -/
abbrev idleOnRefresh : Rule (Step getsRefresh) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase idleOnRefreshCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true)], deed := entersIdle, done := true }
  broken := { facts := [(rrcInactive, true)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleOnRefresh.watch : Watch idleOnRefresh where read := fun es => onlyAbout (idleOnRefreshCases.flatMap (·.2.2)) (ueSteps getsRefresh .whole es)

def inactiveFallbackNothingPendingCases : List StepCase :=
  [([rrcInactive], [nasPending, uplinkDataPending], [entersIdle, updateWithActive])]

/-- In 5GMM-CONNECTED mode with RRC inactive indication, with no pending NAS procedure and no pending uplink user data, the UE that gets a fallback indication enters 5GMM-IDLE mode and initiates a registration for mobility and periodic registration update with the Uplink data status IE of the sessions active before, as 5.5.1.3 says. -/
abbrev inactiveFallbackNothingPending : Rule (Step fallbackIndication) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase inactiveFallbackNothingPendingCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true), (nasPending, false), (uplinkDataPending, false)], deed := entersIdle, done := true }
  broken := { facts := [(rrcInactive, true), (nasPending, false), (uplinkDataPending, false)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveFallbackNothingPending.watch : Watch inactiveFallbackNothingPending where read := fun es => onlyAbout (inactiveFallbackNothingPendingCases.flatMap (·.2.2)) (ueSteps fallbackIndication .whole es)

def inactiveFallbackForProcedureCases : List StepCase :=
  [([rrcInactive, requestedForProcedure], [], [entersIdle, proceedsPending]),
   ([rrcInactive, requestedForProcedure, pendingWithoutRelease], [], [uplinkStatusWithPending])]

/-- If it had asked to transition to RRC_CONNECTED when it initiated a registration, a service request or a de-registration, it enters 5GMM-IDLE mode and proceeds with the pending procedure; for a service request or registration whose message does not ask for the release of the NAS signalling connection, with the Uplink data status IE of the sessions with pending data and of those active before. -/
abbrev inactiveFallbackForProcedure : Rule (Step fallbackIndication) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase inactiveFallbackForProcedureCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true), (requestedForProcedure, true)], deed := entersIdle, done := true }
  broken := { facts := [(rrcInactive, true), (requestedForProcedure, true)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveFallbackForProcedure.watch : Watch inactiveFallbackForProcedure where read := fun es => onlyAbout (inactiveFallbackForProcedureCases.flatMap (·.2.2)) (ueSteps fallbackIndication .whole es)

def inactiveFallbackForOtherCases : List StepCase :=
  [([rrcInactive, requestedForOther], [], [entersIdle, serviceWithActive, proceedsAfterService]),
   ([rrcInactive, requestedForOther, transportTriggered], [], [includesTransportData])]

/-- If it had asked for another reason, it enters 5GMM-IDLE mode, initiates a service request with the Uplink data status IE of the sessions active before, and proceeds with the pending procedure once the service request succeeds; if the request was triggered by a UE-initiated NAS transport with SMS, a location services message or CIoT user data, these go in the CONTROL PLANE SERVICE REQUEST. -/
abbrev inactiveFallbackForOther : Rule (Step fallbackIndication) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase inactiveFallbackForOtherCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true), (requestedForOther, true)], deed := entersIdle, done := true }
  broken := { facts := [(rrcInactive, true), (requestedForOther, true)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveFallbackForOther.watch : Watch inactiveFallbackForOther where read := fun es => onlyAbout (inactiveFallbackForOtherCases.flatMap (·.2.2)) (ueSteps fallbackIndication .whole es)

def inactiveFallbackWithDataCases : List StepCase :=
  [([rrcInactive, uplinkDataPending], [nasPending], [entersIdle, serviceWithActive])]

/-- With pending uplink user data but no pending NAS procedure, it enters 5GMM-IDLE mode and initiates a service request with the Uplink data status IE of the sessions active before. -/
abbrev inactiveFallbackWithData : Rule (Step fallbackIndication) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase inactiveFallbackWithDataCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true), (uplinkDataPending, true), (nasPending, false)], deed := entersIdle, done := true }
  broken := { facts := [(rrcInactive, true), (uplinkDataPending, true), (nasPending, false)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveFallbackWithData.watch : Watch inactiveFallbackWithData where read := fun es => onlyAbout (inactiveFallbackWithDataCases.flatMap (·.2.2)) (ueSteps fallbackIndication .whole es)

def inactiveFallbackAsServiceAreaSaysCases : List StepCase :=
  [([rrcInactive, nonAllowedHere], [], [handling535])]

/-- In these cases, a UE in a non-allowed area or not in an allowed area behaves as 5.3.5 says. -/
abbrev inactiveFallbackAsServiceAreaSays : Rule (Step fallbackIndication) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase inactiveFallbackAsServiceAreaSaysCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true), (nonAllowedHere, true)], deed := handling535, done := true }
  broken := { facts := [(rrcInactive, true), (nonAllowedHere, true)], deed := handling535, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveFallbackAsServiceAreaSays.watch : Watch inactiveFallbackAsServiceAreaSays where read := fun es => onlyAbout (inactiveFallbackAsServiceAreaSaysCases.flatMap (·.2.2)) (ueSteps fallbackIndication .whole es)

def resumeFailureWhileBarredCases : List StepCase :=
  [([rrcInactive, barredButEmergency], [], [staysInactive])]

/-- When the resumption of the RRC connection fails while access barring applies to all access categories except 0 and 2, or except 0, the UE stays in 5GMM-CONNECTED mode with RRC inactive indication. -/
abbrev resumeFailureWhileBarred : Rule (Step resumeFailed) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resumeFailureWhileBarredCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true), (barredButEmergency, true)], deed := staysInactive, done := true }
  broken := { facts := [(rrcInactive, true), (barredButEmergency, true)], deed := staysInactive, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeFailureWhileBarred.watch : Watch resumeFailureWhileBarred where read := fun es => onlyAbout (resumeFailureWhileBarredCases.flatMap (·.2.2)) (ueSteps resumeFailed .whole es)

def resumeFailureRecoversCases : List StepCase :=
  [([rrcInactive], [barredButEmergency], [entersIdle]),
   ([rrcInactive], [barredButEmergency, uplinkDataPending, pendingOtherProcedure], [recoveryUpdate]),
   ([rrcInactive, uplinkDataPending], [barredButEmergency], [recoveryService]),
   ([rrcInactive, pendingOtherProcedure], [barredButEmergency], [recoveryService])]

/-- Otherwise it enters 5GMM-IDLE mode and, without pending uplink user data, initiates a mobility registration updating for N1 NAS signalling connection recovery; with pending uplink user data, or a pending NAS procedure other than registration, service request and de-registration, a service request for this recovery. -/
abbrev resumeFailureRecovers : Rule (Step resumeFailed) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resumeFailureRecoversCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true), (barredButEmergency, false)], deed := entersIdle, done := true }
  broken := { facts := [(rrcInactive, true), (barredButEmergency, false)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeFailureRecovers.watch : Watch resumeFailureRecovers where read := fun es => onlyAbout (resumeFailureRecoversCases.flatMap (·.2.2)) (ueSteps resumeFailed .whole es)

/-- The cases of `idleWhenRrcIdle`.
Differs: FiveG.Nas.idleOnOtherPlmnCases, FiveG.Nas.notIdleOnEquivalentCases, FiveG.Nas.idleOnRefreshCases, the same cases for another rule -/
def idleWhenRrcIdleCases : List StepCase :=
  [([rrcInactive], [], [entersIdle])]

/-- The UE goes from 5GMM-CONNECTED mode with RRC inactive indication to 5GMM-IDLE mode over 3GPP access when lower layers tell it of a transition from RRC_INACTIVE to RRC_IDLE, or of a cell selection to E-UTRAN or another RAT that it supports. -/
abbrev idleWhenRrcIdle : Rule (Step toRrcIdle) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase idleWhenRrcIdleCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true)], deed := entersIdle, done := true }
  broken := { facts := [(rrcInactive, true)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleWhenRrcIdle.watch : Watch idleWhenRrcIdle where read := fun es => onlyAbout (idleWhenRrcIdleCases.flatMap (·.2.2)) (ueSteps toRrcIdle .whole es)

def idleAndUpdateOnOtherRatCases : List StepCase :=
  [([rrcInactive], [], [entersIdle, registrationAs55132])]

/-- The same for a cell selection to E-UTRAN or another RAT; for a cell (re-)selection to a different RAT, the UE also initiates a mobility registration updating as 5.5.1.3.2 says. -/
abbrev idleAndUpdateOnOtherRat : Rule (Step selectsOtherRatCell) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase idleAndUpdateOnOtherRatCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true)], deed := entersIdle, done := true }
  broken := { facts := [(rrcInactive, true)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleAndUpdateOnOtherRat.watch : Watch idleAndUpdateOnOtherRat where read := fun es => onlyAbout (idleAndUpdateOnOtherRatCases.flatMap (·.2.2)) (ueSteps selectsOtherRatCell .whole es)

def recoversAfterLimitedServiceCases : List StepCase :=
  [([limitedAfterInactive], [uplinkDataPending, signallingPending], [recoveryUpdate])]

/-- A UE that entered 5GMM-REGISTERED.LIMITED-SERVICE when lower layers took it from RRC_INACTIVE to RRC_IDLE initiates, once it enters 5GMM-REGISTERED.NORMAL-SERVICE with no uplink user data or signalling pending, a mobility registration updating for N1 NAS signalling connection recovery as 5.5.1.3.2 says. -/
abbrev recoversAfterLimitedService : Rule (Step entersNormalService) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase recoversAfterLimitedServiceCases
  demands x := x.done = true
  respected := { facts := [(limitedAfterInactive, true), (uplinkDataPending, false), (signallingPending, false)], deed := recoveryUpdate, done := true }
  broken := { facts := [(limitedAfterInactive, true), (uplinkDataPending, false), (signallingPending, false)], deed := recoveryUpdate, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recoversAfterLimitedService.watch : Watch recoversAfterLimitedService where read := fun es => onlyAbout (recoversAfterLimitedServiceCases.flatMap (·.2.2)) (ueSteps entersNormalService .whole es)

def mayRejectRanPagingCases : List StepCase :=
  [([rrcInactive, musimUe, declinesRanPaging], [], [rejectsRanPaging, givesPagingPreferences])]

/-- A MUSIM UE in 5GMM-CONNECTED mode with RRC inactive indication that decides not to answer a RAN paging with a service request for mobile terminated services may reject it with a service request that asks for the release of the NAS signalling connection, as 5.6.1.2 says for case o), and may give its paging restriction preferences in it. -/
abbrev mayRejectRanPaging : Rule (Step ranPagingIndication) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayRejectRanPagingCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true), (musimUe, true), (declinesRanPaging, true)], deed := rejectsRanPaging, done := true }
  broken := { facts := [(rrcInactive, true), (musimUe, true), (declinesRanPaging, true)], deed := rejectsRanPaging, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRejectRanPaging.watch : Watch mayRejectRanPaging where read := fun es => onlyAbout (mayRejectRanPagingCases.flatMap (·.2.2)) (ueSteps ranPagingIndication .whole es)

def idleOnAmfPagingCases : List StepCase :=
  [([rrcInactive], [], [entersIdle, handlesAsPaging])]

/-- Given an AMF paging indication in 5GMM-CONNECTED mode with RRC inactive indication, the UE moves to 5GMM-IDLE mode over 3GPP access and treats it as paging received in 5GMM-IDLE mode (5.6.1). -/
abbrev idleOnAmfPaging : Rule (Step amfPaging) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase idleOnAmfPagingCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true)], deed := entersIdle, done := true }
  broken := { facts := [(rrcInactive, true)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleOnAmfPaging.watch : Watch idleOnAmfPaging where read := fun es => onlyAbout (idleOnAmfPagingCases.flatMap (·.2.2)) (ueSteps amfPaging .whole es)

def connectsOnTimingChangeCases : List StepCase :=
  [([rrcInactive, reconnectOnTimingChange], [], [asksRrcConnected])]

/-- A UE asked to reconnect upon a change in the RAN timing synchronization status asks the lower layers, in 5GMM-CONNECTED mode with RRC inactive indication, to transition to RRC_CONNECTED when such a change is indicated. -/
abbrev connectsOnTimingChange : Rule (Step timingChange) where
  sources := [⟨"24.501", "5.3.1.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase connectsOnTimingChangeCases
  demands x := x.done = true
  respected := { facts := [(rrcInactive, true), (reconnectOnTimingChange, true)], deed := asksRrcConnected, done := true }
  broken := { facts := [(rrcInactive, true), (reconnectOnTimingChange, true)], deed := asksRrcConnected, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectsOnTimingChange.watch : Watch connectsOnTimingChange where read := fun es => onlyAbout (connectsOnTimingChangeCases.flatMap (·.2.2)) (ueSteps timingChange .whole es)

def suspendsOnIdleIndicationCases : List StepCase :=
  [([usesUserPlaneCiot], [], [entersIdleSuspended])]

/-- With user plane CIoT 5GS optimization, upon an idle suspend indication from the lower layers, the UE and the network enter 5GMM-IDLE mode with suspend indication. -/
abbrev suspendsOnIdleIndication : Rule (Step idleSuspendIndication) where
  sources := [⟨"24.501", "5.3.1.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase suspendsOnIdleIndicationCases
  demands x := x.done = true
  respected := { facts := [(usesUserPlaneCiot, true)], deed := entersIdleSuspended, done := true }
  broken := { facts := [(usesUserPlaneCiot, true)], deed := entersIdleSuspended, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendsOnIdleIndication.watch : Watch suspendsOnIdleIndication where read := fun es => onlyAbout (suspendsOnIdleIndicationCases.flatMap (·.2.2)) (ueSteps idleSuspendIndication .whole es ++ networkSteps idleSuspendIndication .whole es)

def suspendKeepsConnectionCases : List StepCase :=
  [([usesUserPlaneCiot], [], [considersReleased, endsSecureExchange])]

/-- They then consider neither the N1 NAS signalling connection released nor the secure exchange of NAS messages terminated. -/
abbrev suspendKeepsConnection : Rule (Step idleSuspendIndication) where
  sources := [⟨"24.501", "5.3.1.5"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase suspendKeepsConnectionCases
  demands x := x.done = false
  respected := { facts := [(usesUserPlaneCiot, true)], deed := considersReleased, done := false }
  broken := { facts := [(usesUserPlaneCiot, true)], deed := considersReleased, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendKeepsConnection.watch : Watch suspendKeepsConnection where read := fun es => onlyAbout (suspendKeepsConnectionCases.flatMap (·.2.2)) (ueSteps idleSuspendIndication .whole es ++ networkSteps idleSuspendIndication .whole es)

def rcuRegistrationDropsSuspendCases : List StepCase :=
  [([suspended, usesUserPlaneCiot, triggerRcuRegistration], [], [dropsSuspend, proceedsPending]),
   ([suspended, usesUserPlaneCiot], [triggerRcuRegistration], [asksResume])]

/-- In 5GMM-IDLE mode with suspend indication, with user plane CIoT 5GS optimization, triggered to send a REGISTRATION REQUEST asking for a radio capability update, the UE enters 5GMM-IDLE mode without suspend indication and proceeds with the registration; for any other initial NAS message, it asks the lower layers to resume the RRC connection. -/
abbrev rcuRegistrationDropsSuspend : Rule (Step needsInitialMessage) where
  sources := [⟨"24.501", "5.3.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase rcuRegistrationDropsSuspendCases
  demands x := x.done = true
  respected := { facts := [(suspended, true), (usesUserPlaneCiot, true), (triggerRcuRegistration, true)], deed := dropsSuspend, done := true }
  broken := { facts := [(suspended, true), (usesUserPlaneCiot, true), (triggerRcuRegistration, true)], deed := dropsSuspend, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rcuRegistrationDropsSuspend.watch : Watch rcuRegistrationDropsSuspend where read := fun es => onlyAbout (rcuRegistrationDropsSuspendCases.flatMap (·.2.2)) (ueSteps needsInitialMessage .whole es)

def connectedWhenResumedCases : List StepCase :=
  [([suspended, usesUserPlaneCiot], [], [entersConnected .gpp]),
   ([suspended, usesUserPlaneCiot], [pendingBareService], [ciphersPending, sendsPendingMessage])]

/-- In 5GMM-IDLE mode with suspend indication, once lower layers say that the RRC connection is resumed, the UE enters 5GMM-CONNECTED mode; it ciphers and sends the pending initial NAS message unless this is a service request that carries nothing to deliver. -/
abbrev connectedWhenResumed : Rule (Step rrcResumed) where
  sources := [⟨"24.501", "5.3.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase connectedWhenResumedCases
  demands x := x.done = true
  respected := { facts := [(suspended, true), (usesUserPlaneCiot, true)], deed := entersConnected .gpp, done := true }
  broken := { facts := [(suspended, true), (usesUserPlaneCiot, true)], deed := entersConnected .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectedWhenResumed.watch : Watch connectedWhenResumed where read := fun es => onlyAbout (connectedWhenResumedCases.flatMap (·.2.2)) (ueSteps rrcResumed .whole es)

def bareServiceNotSentCases : List StepCase :=
  [([suspended, usesUserPlaneCiot, pendingBareService], [], [sendsPendingMessage])]

/-- Such a service request is not sent. -/
abbrev bareServiceNotSent : Rule (Step rrcResumed) where
  sources := [⟨"24.501", "5.3.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase bareServiceNotSentCases
  demands x := x.done = false
  respected := { facts := [(suspended, true), (usesUserPlaneCiot, true), (pendingBareService, true)], deed := sendsPendingMessage, done := false }
  broken := { facts := [(suspended, true), (usesUserPlaneCiot, true), (pendingBareService, true)], deed := sendsPendingMessage, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bareServiceNotSent.watch : Watch bareServiceNotSent where read := fun es => onlyAbout (bareServiceNotSentCases.flatMap (·.2.2)) (ueSteps rrcResumed .whole es)

def fallbackAtResumeCases : List StepCase :=
  [([suspended, usesUserPlaneCiot], [connected .gpp], [dropsSuspend, sendsPendingMessage, asIfEstablishing])]

/-- Upon a fallback indication at the resumption of the RRC connection, in 5GMM-IDLE mode with suspend indication, the UE enters 5GMM-IDLE mode without suspend indication, sends any pending initial NAS message and goes on as if RRC connection establishment had been requested. -/
abbrev fallbackAtResume : Rule (Step fallbackIndication) where
  sources := [⟨"24.501", "5.3.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fallbackAtResumeCases
  demands x := x.done = true
  respected := { facts := [(suspended, true), (usesUserPlaneCiot, true), ((connected .gpp), false)], deed := dropsSuspend, done := true }
  broken := { facts := [(suspended, true), (usesUserPlaneCiot, true), ((connected .gpp), false)], deed := dropsSuspend, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackAtResume.watch : Watch fallbackAtResume where read := fun es => onlyAbout (fallbackAtResumeCases.flatMap (·.2.2)) (ueSteps fallbackIndication .whole es)

def resumeFailureWithSuspendCases : List StepCase :=
  [([suspended, usesUserPlaneCiot, toldSuspended], [rrcInactive], [entersIdleSuspended]),
   ([suspended, usesUserPlaneCiot], [toldSuspended, rrcInactive], [dropsSuspend]),
   ([suspended, usesUserPlaneCiot, restartRequired], [rrcInactive], [restartsProcedure])]

/-- When the resumption fails, in 5GMM-IDLE mode with suspend indication, the UE enters 5GMM-IDLE mode with suspend indication if lower layers say that the RRC connection is suspended, and without it if they say that it is not; and it restarts the ongoing NAS procedure if required. -/
abbrev resumeFailureWithSuspend : Rule (Step resumeFailed) where
  sources := [⟨"24.501", "5.3.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resumeFailureWithSuspendCases
  demands x := x.done = true
  respected := { facts := [(suspended, true), (usesUserPlaneCiot, true), (toldSuspended, true), (rrcInactive, false)], deed := entersIdleSuspended, done := true }
  broken := { facts := [(suspended, true), (usesUserPlaneCiot, true), (toldSuspended, true), (rrcInactive, false)], deed := entersIdleSuspended, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resumeFailureWithSuspend.watch : Watch resumeFailureWithSuspend where read := fun es => onlyAbout (resumeFailureWithSuspendCases.flatMap (·.2.2)) (ueSteps resumeFailed .whole es)

def networkConnectedOnResumeCases : List StepCase :=
  [([suspended, usesUserPlaneCiot], [], [entersConnected .gpp])]

/-- With user plane CIoT 5GS optimization, in 5GMM-IDLE mode with suspend indication, the network enters 5GMM-CONNECTED mode once lower layers say that they received an NGAP UE context resume request or path switch request. -/
abbrev networkConnectedOnResume : Rule (Step resumeRequested) where
  sources := [⟨"24.501", "5.3.1.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase networkConnectedOnResumeCases
  demands x := x.done = true
  respected := { facts := [(suspended, true), (usesUserPlaneCiot, true)], deed := entersConnected .gpp, done := true }
  broken := { facts := [(suspended, true), (usesUserPlaneCiot, true)], deed := entersConnected .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkConnectedOnResume.watch : Watch networkConnectedOnResume where read := fun es => onlyAbout (networkConnectedOnResumeCases.flatMap (·.2.2)) (networkSteps resumeRequested .whole es)

end FiveG.Nas
