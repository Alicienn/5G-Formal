import FiveG.Nas.CommonReading

/-! Unified access control: what the NAS does with the answer of the barring check, attempts that go on without a check, and the indication that most categories are barred (24.501 4.5.4.1, 4.5.4.2, 4.5.5). -/
namespace FiveG.Nas

/-! ## Barring check -/

def givesForBarringCases : List StepCase :=
  [([], [connected .gpp, exceptedBy455], [givesIdentitiesAndCategory]),
   ([connected .gpp, voiceOrVideoStarted], [exceptedBy455], [givesIdentitiesAndCategory]),
   ([connected .gpp, smsIpOrImsRegStarted], [exceptedBy455], [givesIdentitiesAndCategory]),
   ([connected .gpp, userPlaneAsked], [exceptedBy455], [givesIdentitiesAndCategory]),
   ([connected .gpp, suspendedDataPacket], [exceptedBy455], [givesIdentitiesAndCategory]),
   ([connected .gpp, smsOverNasAsked], [triggeredLeavingIdle, exceptedBy455], [givesIdentitiesAndCategory]),
   ([connected .gpp, sessionEstablishmentAsked], [triggeredLeavingIdle, exceptedBy455], [givesIdentitiesAndCategory]),
   ([connected .gpp, sessionModificationAsked], [triggeredLeavingIdle, exceptedBy455], [givesIdentitiesAndCategory]),
   ([connected .gpp, locationAsked], [triggeredLeavingIdle, exceptedBy455], [givesIdentitiesAndCategory]),
   ([connected .gpp, pcfTransactionAsked], [triggeredLeavingIdle, exceptedBy455], [givesIdentitiesAndCategory])]
/-- In 5GMM-IDLE mode, and in 5GMM-CONNECTED mode for the events 1) to 8) of 4.5.1, the NAS gives the access identities and the access category of the attempt to the lower layers for the barring check, unless 4.5.5 lets the attempt go on. -/
abbrev givesForBarring : Rule (Step needsAccess) where
  sources := [⟨"24.501", "4.5.4.1"⟩, ⟨"24.501", "4.5.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesForBarringCases
  demands x := x.done = true
  respected := { facts := [(connected .gpp, false), (exceptedBy455, false)], deed := givesIdentitiesAndCategory, done := true }
  broken := { facts := [(connected .gpp, false), (exceptedBy455, false)], deed := givesIdentitiesAndCategory, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesForBarring.watch : Watch givesForBarring where read := ueSteps needsAccess

def mayGiveRrcCauseCases : List StepCase :=
  [([], [connected .gpp, exceptedBy455], [givesRrcCause]),
   ([connected .gpp, voiceOrVideoStarted], [exceptedBy455], [givesRrcCause]),
   ([connected .gpp, smsIpOrImsRegStarted], [exceptedBy455], [givesRrcCause]),
   ([connected .gpp, userPlaneAsked], [exceptedBy455], [givesRrcCause]),
   ([connected .gpp, suspendedDataPacket], [exceptedBy455], [givesRrcCause]),
   ([connected .gpp, smsOverNasAsked], [triggeredLeavingIdle, exceptedBy455], [givesRrcCause]),
   ([connected .gpp, sessionEstablishmentAsked], [triggeredLeavingIdle, exceptedBy455], [givesRrcCause]),
   ([connected .gpp, sessionModificationAsked], [triggeredLeavingIdle, exceptedBy455], [givesRrcCause]),
   ([connected .gpp, locationAsked], [triggeredLeavingIdle, exceptedBy455], [givesRrcCause]),
   ([connected .gpp, pcfTransactionAsked], [triggeredLeavingIdle, exceptedBy455], [givesRrcCause])]
/-- With the access identities and category, the NAS may give the lower layers the RRC establishment cause chosen as 4.5.6 says. -/
abbrev mayGiveRrcCause : Rule (Step needsAccess) where
  sources := [⟨"24.501", "4.5.4.1"⟩, ⟨"24.501", "4.5.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGiveRrcCauseCases
  demands x := x.done = true
  respected := { facts := [(connected .gpp, false), (exceptedBy455, false)], deed := givesRrcCause, done := true }
  broken := { facts := [(connected .gpp, false), (exceptedBy455, false)], deed := givesRrcCause, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveRrcCause.watch : Watch mayGiveRrcCause where read := ueSteps needsAccess

/-! ## Answer of the barring check -/

def indicatesPendingCases : List StepCase :=
  [([pendingForSessions, messageIs registrationRequestName], [], [indicatesPendingSessions]),
   ([pendingForSessions, messageIs serviceRequestName], [], [indicatesPendingSessions]),
   ([pendingForSessions, messageIs controlPlaneRequestName, usesControlPlane], [], [indicatesPendingSessions])]
/-- With uplink user data pending, a REGISTRATION REQUEST or SERVICE REQUEST built for an access attempt indicates the PDU sessions concerned in the Uplink data status IE, and a CONTROL PLANE SERVICE REQUEST of a UE using control plane CIoT 5GS optimization indicates them as 5.6.1.2.2 says, whatever the category checked. -/
abbrev indicatesPending : Rule (Step buildsAccessRequest) where
  sources := [⟨"24.501", "4.5.4.1"⟩, ⟨"24.501", "4.5.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesPendingCases
  demands x := x.done = true
  respected := { facts := [(pendingForSessions, true), (messageIs registrationRequestName, true)], deed := indicatesPendingSessions, done := true }
  broken := { facts := [(pendingForSessions, true), (messageIs registrationRequestName, true)], deed := indicatesPendingSessions, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesPending.watch : Watch indicatesPending where read := ueSteps buildsAccessRequest

def allowedGoesOnCases : List StepCase :=
  [([], [connected .gpp], [sendsInitialFor]),
   ([connected .gpp, voiceOrVideoStarted], [], [tellsUpper allowedNotice]),
   ([connected .gpp, smsIpOrImsRegStarted], [], [tellsUpper allowedNotice]),
   ([connected .gpp, smsOverNasAsked], [], [performs aNasTransport]),
   ([connected .gpp, sessionEstablishmentAsked], [], [performs aNasTransport]),
   ([connected .gpp, sessionModificationAsked], [], [performs aNasTransport]),
   ([connected .gpp, locationAsked], [], [performs aNasTransport]),
   ([connected .gpp, pcfTransactionAsked], [], [performs aNasTransport]),
   ([connected .gpp, userPlaneAsked], [], [performs aService]),
   ([connected .gpp, suspendedDataPacket], [], [allowsPacket])]
/-- Allowed by the lower layers, in 5GMM-IDLE mode the NAS starts the procedure that sends the initial NAS message; in 5GMM-CONNECTED mode it tells upper layers for the IMS indications, starts the NAS transport procedure for an SMS, a PDU session establishment or modification, a location request or a PCF transaction, the service request procedure for user-plane resources, and lets the waiting uplink packet be sent. -/
abbrev allowedGoesOn : Rule (Step attemptAllowed) where
  sources := [⟨"24.501", "4.5.4.1"⟩, ⟨"24.501", "4.5.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase allowedGoesOnCases
  demands x := x.done = true
  respected := { facts := [(connected .gpp, false)], deed := sendsInitialFor, done := true }
  broken := { facts := [(connected .gpp, false)], deed := sendsInitialFor, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowedGoesOn.watch : Watch allowedGoesOn where read := ueSteps attemptAllowed

def barredHoldsCases : List StepCase :=
  [([], [connected .gpp], [sendsInitialFor]),
   ([connected .gpp, smsOverNasAsked], [], [performs aNasTransport]),
   ([connected .gpp, sessionEstablishmentAsked], [], [performs aNasTransport]),
   ([connected .gpp, sessionModificationAsked], [], [performs aNasTransport]),
   ([connected .gpp, locationAsked], [], [performs aNasTransport]),
   ([connected .gpp, pcfTransactionAsked], [], [performs aNasTransport]),
   ([connected .gpp, userPlaneAsked], [], [performs aService]),
   ([connected .gpp, suspendedDataPacket], [], [allowsPacket])]
/-- Barred, in 5GMM-IDLE mode the NAS does not start the procedure that sends the initial NAS message; in 5GMM-CONNECTED mode it does not start the NAS transport procedure for an SMS, a PDU session establishment or modification, a location request or a PCF transaction, nor the service request procedure for user-plane resources, and the waiting uplink packet is not allowed. -/
abbrev barredHolds : Rule (Step accessBarred) where
  sources := [⟨"24.501", "4.5.4.1"⟩, ⟨"24.501", "4.5.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase barredHoldsCases
  demands x := x.done = false
  respected := { facts := [(connected .gpp, false)], deed := sendsInitialFor, done := false }
  broken := { facts := [(connected .gpp, false)], deed := sendsInitialFor, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredHolds.watch : Watch barredHolds where read := ueSteps accessBarred

def barredMayMoveCases : List StepCase :=
  [([dualRegistration, voiceOrVideoStarted], [], [performs s1ForIms]),
   ([dualRegistration, smsIpOrImsRegStarted], [], [performs s1ForIms]),
   ([singleRegistration, voiceCentric, voiceOrVideoStarted], [connected .gpp, eutraDisabled], [performs eutraForIms]),
   ([singleRegistration, smsIpOrImsRegStarted], [connected .gpp], [performs eutraForIms])]
/-- Barred for an IMS indication, a UE in dual-registration mode may go on in S1 mode to make IMS available; in 5GMM-IDLE mode, one in single-registration mode may try an E-UTRA cell connected to EPC for this, for voice or video only with usage setting voice centric and E-UTRA capability not disabled. -/
abbrev barredMayMove : Rule (Step accessBarred) where
  sources := [⟨"24.501", "4.5.4.1"⟩, ⟨"24.501", "4.5.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase barredMayMoveCases
  demands x := x.done = true
  respected := { facts := [(dualRegistration, true), (voiceOrVideoStarted, true)], deed := performs s1ForIms, done := true }
  broken := { facts := [(dualRegistration, true), (voiceOrVideoStarted, true)], deed := performs s1ForIms, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredMayMove.watch : Watch barredMayMove where read := ueSteps accessBarred

def barredToldCases : List StepCase :=
  [([voiceOrVideoStarted], [connected .gpp, singleRegistration, dualRegistration], [tellsUpper barredNotice]),
   ([voiceOrVideoStarted, singleRegistration], [connected .gpp, voiceCentric, dualRegistration], [tellsUpper barredNotice]),
   ([voiceOrVideoStarted, singleRegistration, eutraDisabled], [connected .gpp, dualRegistration], [tellsUpper barredNotice]),
   ([smsIpOrImsRegStarted], [connected .gpp, singleRegistration, dualRegistration], [tellsUpper barredNotice]),
   ([emergencyAttempt], [connected .gpp], [tellsUpper barredNotice]),
   ([connected .gpp, voiceOrVideoStarted], [dualRegistration], [tellsUpper barredNotice]),
   ([connected .gpp, smsIpOrImsRegStarted], [dualRegistration], [tellsUpper barredNotice])]
/-- Barred for an IMS indication when the other options of the mode do not apply (in 5GMM-IDLE mode, neither dual-registration mode nor single-registration mode, for voice and video with voice centric usage and E-UTRA enabled; in 5GMM-CONNECTED mode, not dual-registration mode), or in 5GMM-IDLE mode for emergency, the NAS tells upper layers that the attempt is barred. -/
abbrev barredTold : Rule (Step accessBarred) where
  sources := [⟨"24.501", "4.5.4.1"⟩, ⟨"24.501", "4.5.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase barredToldCases
  demands x := x.done = true
  respected := { facts := [(voiceOrVideoStarted, true), (connected .gpp, false), (singleRegistration, false), (dualRegistration, false)], deed := tellsUpper barredNotice, done := true }
  broken := { facts := [(voiceOrVideoStarted, true), (connected .gpp, false), (singleRegistration, false), (dualRegistration, false)], deed := tellsUpper barredNotice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredTold.watch : Watch barredTold where read := ueSteps accessBarred

def alleviationToldCases : List StepCase :=
  [([voiceOrVideoStarted], [connected .gpp, singleRegistration, dualRegistration], [tellsUpper alleviatedNotice]),
   ([voiceOrVideoStarted, singleRegistration], [connected .gpp, voiceCentric, dualRegistration], [tellsUpper alleviatedNotice]),
   ([voiceOrVideoStarted, singleRegistration, eutraDisabled], [connected .gpp, dualRegistration], [tellsUpper alleviatedNotice]),
   ([smsIpOrImsRegStarted], [connected .gpp, singleRegistration, dualRegistration], [tellsUpper alleviatedNotice]),
   ([emergencyAttempt], [connected .gpp], [tellsUpper alleviatedNotice]),
   ([connected .gpp, voiceOrVideoStarted], [dualRegistration], [tellsUpper alleviatedNotice]),
   ([connected .gpp, smsIpOrImsRegStarted], [dualRegistration], [tellsUpper alleviatedNotice]),
   ([connected .gpp, suspendedDataPacket], [], [considersAlleviated])]
/-- When the lower layers alleviate the barring for its category, the NAS tells upper layers so after a barred attempt it told them about; for a barred uplink packet, 5GMM considers the barring alleviated for the category. -/
abbrev alleviationTold : Rule (Step barringAlleviated) where
  sources := [⟨"24.501", "4.5.4.1"⟩, ⟨"24.501", "4.5.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase alleviationToldCases
  demands x := x.done = true
  respected := { facts := [(voiceOrVideoStarted, true), (connected .gpp, false), (singleRegistration, false), (dualRegistration, false)], deed := tellsUpper alleviatedNotice, done := true }
  broken := { facts := [(voiceOrVideoStarted, true), (connected .gpp, false), (singleRegistration, false), (dualRegistration, false)], deed := tellsUpper alleviatedNotice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alleviationTold.watch : Watch alleviationTold where read := ueSteps barringAlleviated

def alleviationMayRetryCases : List StepCase :=
  [([voiceOrVideoStarted, attemptStillNeeded], [connected .gpp, singleRegistration, dualRegistration], [sendsInitialFor]),
   ([voiceOrVideoStarted, singleRegistration, attemptStillNeeded], [connected .gpp, voiceCentric, dualRegistration], [sendsInitialFor]),
   ([voiceOrVideoStarted, singleRegistration, eutraDisabled, attemptStillNeeded], [connected .gpp, dualRegistration], [sendsInitialFor]),
   ([smsIpOrImsRegStarted, attemptStillNeeded], [connected .gpp, singleRegistration, dualRegistration], [sendsInitialFor]),
   ([emergencyAttempt, attemptStillNeeded], [connected .gpp], [sendsInitialFor]),
   ([connected .gpp, smsOverNasAsked, attemptStillNeeded], [], [performs aNasTransport]),
   ([connected .gpp, sessionEstablishmentAsked, attemptStillNeeded], [], [performs aNasTransport]),
   ([connected .gpp, sessionModificationAsked, attemptStillNeeded], [], [performs aNasTransport]),
   ([connected .gpp, locationAsked, attemptStillNeeded], [], [performs aNasTransport]),
   ([connected .gpp, pcfTransactionAsked, attemptStillNeeded], [], [performs aNasTransport]),
   ([connected .gpp, userPlaneAsked, attemptStillNeeded], [], [performs aService])]
/-- Then, if still needed, the NAS may start the procedure that sends the initial NAS message, in 5GMM-IDLE mode after one it told upper layers about; in 5GMM-CONNECTED mode, the NAS transport procedure for an SMS, a PDU session establishment or modification, a location request or a PCF transaction, or the service request procedure. -/
abbrev alleviationMayRetry : Rule (Step barringAlleviated) where
  sources := [⟨"24.501", "4.5.4.1"⟩, ⟨"24.501", "4.5.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase alleviationMayRetryCases
  demands x := x.done = true
  respected := { facts := [(voiceOrVideoStarted, true), (attemptStillNeeded, true), (connected .gpp, false), (singleRegistration, false), (dualRegistration, false)], deed := sendsInitialFor, done := true }
  broken := { facts := [(voiceOrVideoStarted, true), (attemptStillNeeded, true), (connected .gpp, false), (singleRegistration, false), (dualRegistration, false)], deed := sendsInitialFor, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alleviationMayRetry.watch : Watch alleviationMayRetry where read := ueSteps barringAlleviated

/-! ## Attempts without further check -/

def proceedsUncheckedCases : List StepCase :=
  [([iabNode], [connected .gpp], [handlesAsIn "4.5.6", sendsInitialFor, givesRrcCause]),
   ([relayForRemote], [connected .gpp], [handlesAsIn "4.5.6", sendsInitialFor, givesRrcCause]),
   ([multiHopForRemote], [connected .gpp], [handlesAsIn "4.5.6", sendsInitialFor, givesRrcCause]),
   ([ncrMt], [connected .gpp], [handlesAsIn "4.5.6", sendsInitialFor, givesRrcCause]),
   ([recoveryFromIdle], [], [handlesAsIn "4.5.6", sendsInitialFor, givesRrcCause]),
   ([emergencyPassed, emergencySessionAttempt], [], [handlesAsIn "4.5.6", sendsInitialFor, givesRrcCause]),
   ([imsServicePassed, imsSessionAttempt], [inBarringWindow], [handlesAsIn "4.5.6", sendsInitialFor, givesRrcCause]),
   ([imsServicePassed, imsRegStart], [], [handlesAsIn "4.5.6", sendsInitialFor, givesRrcCause]),
   ([smsIpPassed, smsIpDnnAttempt], [inBarringWindow6], [handlesAsIn "4.5.6", sendsInitialFor, givesRrcCause]),
   ([imsRegPassed, imsSessionAttempt], [inBarringWindow], [handlesAsIn "4.5.6", sendsInitialFor, givesRrcCause]),
   ([imsRegPassed, smsIpDnnAttempt], [inBarringWindow], [handlesAsIn "4.5.6", sendsInitialFor, givesRrcCause]),
   ([nextImsRegAfterSession], [], [handlesAsIn "4.5.6", sendsInitialFor, givesRrcCause])]
/-- When the check is skipped, the NAS chooses the RRC establishment cause as 4.5.6 says from the identities and category, starts the procedure that sends the initial NAS message, and gives the cause to the lower layers. The check is skipped, in 5GMM-IDLE mode, for an IAB-node, a relay for a remote UE and an NCR-MT node; and for: a recovery or fallback service request or registration; once an emergency service passed access control, the attempts of its PDU session; once MMTEL voice, video or SMSoIP passed, those of the IMS PDU session outside the window between an indication that most categories are barred and the alleviation for the category, and the start of IMS registration signalling; once SMSoIP passed, those of the distinct SMSoIP DNN session outside the window that ends with the alleviation of category 6; once IMS registration signalling passed, those of the IMS and SMSoIP DNN sessions outside the window; the next category 9 attempt for IMS registration after a session one passed. -/
abbrev proceedsUnchecked : Rule (Step needsAccess) where
  sources := [⟨"24.501", "4.5.5"⟩, ⟨"24.501", "4.5.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase proceedsUncheckedCases
  demands x := x.done = true
  respected := { facts := [(iabNode, true), (connected .gpp, false)], deed := handlesAsIn "4.5.6", done := true }
  broken := { facts := [(iabNode, true), (connected .gpp, false)], deed := handlesAsIn "4.5.6", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proceedsUnchecked.watch : Watch proceedsUnchecked where read := ueSteps needsAccess

/-! ## Most categories barred -/

def broadBarringMayMoveCases : List StepCase :=
  [([voiceOngoing, singleRegistration, voiceCentric], [], [performs eutraForIms]),
   ([videoOngoing, singleRegistration, voiceCentric], [], [performs eutraForIms]),
   ([smsIpOngoing, singleRegistration], [], [performs eutraForIms]),
   ([imsRegOngoing, singleRegistration], [], [performs eutraForIms]),
   ([voiceOngoing, dualRegistration], [], [performs s1ForIms]),
   ([videoOngoing, dualRegistration], [], [performs s1ForIms]),
   ([smsIpOngoing, dualRegistration], [], [performs s1ForIms]),
   ([imsRegOngoing, dualRegistration], [], [performs s1ForIms])]
/-- Told that access barring applies to all categories but 0 and 2, or but 0, during an MMTEL voice or video call a UE in single-registration mode with usage setting voice centric, and during SMSoIP or IMS registration signalling one in single-registration mode, may try an E-UTRA cell connected to EPC to make IMS available; during any of these a UE in dual-registration mode may go on in S1 mode for this. -/
abbrev broadBarringMayMove : Rule (Step mostBarred) where
  sources := [⟨"24.501", "4.5.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase broadBarringMayMoveCases
  demands x := x.done = true
  respected := { facts := [(voiceOngoing, true), (singleRegistration, true), (voiceCentric, true)], deed := performs eutraForIms, done := true }
  broken := { facts := [(voiceOngoing, true), (singleRegistration, true), (voiceCentric, true)], deed := performs eutraForIms, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadBarringMayMove.watch : Watch broadBarringMayMove where read := ueSteps mostBarred

end FiveG.Nas
