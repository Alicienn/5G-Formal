import FiveG.Nas.Session.EstablishmentVocabulary

/-! What the UE does when its PDU session establishment is rejected, for causes other than congestion control, and when it may ask again (24.501 6.4.1.4.1, 6.4.1.4.3). -/
namespace FiveG.Nas

def endsOnRejectCases : List StepCase :=
  [([], [], [stops t3580, releasesPti, considersNotEstablished])]

/-- On the reject and a PDU session ID received by the NAS transport procedure, the UE stops T3580, releases the PTI value allocated and considers the PDU session not established. -/
abbrev endsOnReject : Rule (Step getsEstablishmentReject) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase endsOnRejectCases
  demands x := x.done = true
  respected := { facts := [], deed := stops t3580, done := true }
  broken := { facts := [], deed := stops t3580, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsOnReject.watch : Watch endsOnReject where read := fun es => onlyAbout (endsOnRejectCases.flatMap (·.2.2)) (ueSteps getsEstablishmentReject .whole es)

def mayActOnEmergencyRejectCases : List StepCase :=
  [([emergencyRequest], [], [tellsUpper "failure of the procedure"]),
   ([emergencyRequest], [], [reRegistersForEmergency])]

/-- When a request of type initial emergency request or existing emergency PDU session is rejected, the UE may tell upper layers that the procedure failed, or de-register locally if it is not yet and attempt an initial registration for emergency services. -/
abbrev mayActOnEmergencyReject : Rule (Step getsEstablishmentReject) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayActOnEmergencyRejectCases
  demands x := x.done = true
  respected := { facts := [(emergencyRequest, true)], deed := tellsUpper "failure of the procedure", done := true }
  broken := { facts := [(emergencyRequest, true)], deed := tellsUpper "failure of the procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayActOnEmergencyReject.watch : Watch mayActOnEmergencyReject where read := fun es => onlyAbout (mayActOnEmergencyRejectCases.flatMap (·.2.2)) (ueSteps getsEstablishmentReject .whole es)

def shouldReactivateTransferredCases : List StepCase :=
  [([smCauseIs 39, asksEpsTransfer, estRequestTypeIs existingSession], [], [reestablishesTransferred])]

/-- Rejected with #39 for a PDU session transferred from EPS with request type existing PDU session, the UE should start the procedure again for the PDU session type, SSC mode, DNN and S-NSSAI, with the mapped S-NSSAI if given, of the transferred PDU session. -/
abbrev shouldReactivateTransferred : Rule (Step getsEstablishmentReject) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldReactivateTransferredCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 39, true), (asksEpsTransfer, true), (estRequestTypeIs existingSession, true)], deed := reestablishesTransferred, done := true }
  broken := { facts := [(smCauseIs 39, true), (asksEpsTransfer, true), (estRequestTypeIs existingSession, true)], deed := reestablishesTransferred, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldReactivateTransferred.watch : Watch shouldReactivateTransferred where read := fun es => onlyAbout (shouldReactivateTransferredCases.flatMap (·.2.2)) (ueSteps getsEstablishmentReject .whole es)

def givesUavIdAfterRefusalCases : List StepCase :=
  [([buildsEstablishment, forUasServices, refusedWithoutUavId], [], [estIncludes "service-level device ID set to the CAA-level UAV ID"])]

/-- Once rejected with #86 for a request without the CAA-level UAV ID as service-level device ID, the UE puts it in each later request for UAS services. -/
abbrev givesUavIdAfterRefusal : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.4.1"⟩, ⟨"24.501", "6.4.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesUavIdAfterRefusalCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (forUasServices, true), (refusedWithoutUavId, true)], deed := estIncludes "service-level device ID set to the CAA-level UAV ID", done := true }
  broken := { facts := [(buildsEstablishment, true), (forUasServices, true), (refusedWithoutUavId, true)], deed := estIncludes "service-level device ID set to the CAA-level UAV ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesUavIdAfterRefusal.watch : Watch givesUavIdAfterRefusal where read := fun es => onlyAbout (givesUavIdAfterRefusalCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def ignoresTimersForSomeCausesCases : List StepCase :=
  [([smCauseIs 26, backOffInMessage], [], [ignores "5GSM congestion re-attempt indicator IE", ignores "Re-attempt indicator IE"]),
   ([smCauseIs 67, backOffInMessage], [], [ignores "Re-attempt indicator IE"]),
   ([smCauseIs 69, backOffInMessage], [], [ignores "Re-attempt indicator IE"]),
   ([smCauseIs 28, typeGiven], [], [ignores backOffValue, ignores "Re-attempt indicator IE"]),
   ([smCauseIs 39], [], [ignores backOffValue, ignores "Re-attempt indicator IE"]),
   ([smCauseIs 46], [], [ignores backOffValue, ignores "Re-attempt indicator IE"]),
   ([smCauseIs 54], [], [ignores backOffValue, ignores "Re-attempt indicator IE"]),
   ([smCauseIs 68], [], [ignores backOffValue, ignores "Re-attempt indicator IE"]),
   ([smCauseIs 86], [], [ignores backOffValue, ignores "Re-attempt indicator IE"]),
   ([smCauseIs 33, askedMa], [], [ignores backOffValue, ignores "Re-attempt indicator IE"]),
   ([smCauseIs 50], [], [ignores backOffValue, ignores "RATC bit of the Re-attempt indicator IE"]),
   ([smCauseIs 51], [], [ignores backOffValue, ignores "RATC bit of the Re-attempt indicator IE"]),
   ([smCauseIs 57], [], [ignores backOffValue, ignores "RATC bit of the Re-attempt indicator IE"]),
   ([smCauseIs 58], [], [ignores backOffValue, ignores "RATC bit of the Re-attempt indicator IE"]),
   ([smCauseIs 61], [], [ignores backOffValue, ignores "RATC bit of the Re-attempt indicator IE"]),
   ([], [backOffInMessage, smCauseIs 50, smCauseIs 51, smCauseIs 57, smCauseIs 58, smCauseIs 61], [ignores "Re-attempt indicator IE"])]

/-- The UE ignores the 5GSM congestion re-attempt indicator and the Re-attempt indicator IE with #26 and a Back-off timer value IE, and the latter with #67 or #69 and one; the Back-off timer value IE and the Re-attempt indicator IE with #28 for a request that gave a PDU session type, #39, #46, #54, #68, #86, and #33 for an MA PDU session; the Back-off timer value IE and the RATC bit of the Re-attempt indicator IE with #50, #51, #57, #58 and #61; the Re-attempt indicator IE when there is no Back-off timer value IE. -/
abbrev ignoresTimersForSomeCauses : Rule (Step getsEstablishmentReject) where
  sources := [⟨"24.501", "6.4.1.4.2"⟩, ⟨"24.501", "6.4.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ignoresTimersForSomeCausesCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 26, true), (backOffInMessage, true)], deed := ignores "5GSM congestion re-attempt indicator IE", done := true }
  broken := { facts := [(smCauseIs 26, true), (backOffInMessage, true)], deed := ignores "5GSM congestion re-attempt indicator IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresTimersForSomeCauses.watch : Watch ignoresTimersForSomeCauses where read := fun es => onlyAbout (ignoresTimersForSomeCausesCases.flatMap (·.2.2)) (ueSteps getsEstablishmentReject .whole es)

def startsRejectBackOffCases : List StepCase :=
  [([backOffInMessage, backOffValueIs "neither zero nor deactivated"], [snpnMode, smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa], [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the PLMN, the DNN or no DNN, and the (mapped) HPLMN S-NSSAI or no S-NSSAI given"]),
   ([backOffInMessage, backOffValueIs "neither zero nor deactivated", askedMa], [snpnMode, smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33], [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the PLMN, the DNN or no DNN, and the (mapped) HPLMN S-NSSAI or no S-NSSAI given"]),
   ([backOffInMessage, backOffValueIs "neither zero nor deactivated", smCauseIs 27], [snpnMode, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa], [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the PLMN and the DNN or no DNN given"]),
   ([backOffInMessage, backOffValueIs "neither zero nor deactivated", smCauseIs 27, askedMa], [snpnMode, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33], [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the PLMN and the DNN or no DNN given"]),
   ([backOffInMessage, backOffValueIs "neither zero nor deactivated", snpnMode], [smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa], [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, the DNN or no DNN, and the (mapped) subscribed SNPN S-NSSAI or no S-NSSAI given"]),
   ([backOffInMessage, backOffValueIs "neither zero nor deactivated", snpnMode, askedMa], [smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33], [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, the DNN or no DNN, and the (mapped) subscribed SNPN S-NSSAI or no S-NSSAI given"]),
   ([backOffInMessage, backOffValueIs "neither zero nor deactivated", snpnMode, smCauseIs 27], [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa], [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, and the DNN or no DNN given"]),
   ([backOffInMessage, backOffValueIs "neither zero nor deactivated", snpnMode, smCauseIs 27, askedMa], [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33], [startsAsReceived rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, and the DNN or no DNN given"]),
   ([backOffInMessage, backOffValueIs "deactivated"], [snpnMode, smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa], [deactivates rejectionBackOff, timerScope rejectionBackOff "the PLMN, the DNN or no DNN, and the (mapped) HPLMN S-NSSAI or no S-NSSAI given"]),
   ([backOffInMessage, backOffValueIs "deactivated", askedMa], [snpnMode, smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33], [deactivates rejectionBackOff, timerScope rejectionBackOff "the PLMN, the DNN or no DNN, and the (mapped) HPLMN S-NSSAI or no S-NSSAI given"]),
   ([backOffInMessage, backOffValueIs "deactivated", smCauseIs 27], [snpnMode, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa], [deactivates rejectionBackOff, timerScope rejectionBackOff "the PLMN and the DNN or no DNN given"]),
   ([backOffInMessage, backOffValueIs "deactivated", smCauseIs 27, askedMa], [snpnMode, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33], [deactivates rejectionBackOff, timerScope rejectionBackOff "the PLMN and the DNN or no DNN given"]),
   ([backOffInMessage, backOffValueIs "deactivated", snpnMode], [smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa], [deactivates rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, the DNN or no DNN, and the (mapped) subscribed SNPN S-NSSAI or no S-NSSAI given"]),
   ([backOffInMessage, backOffValueIs "deactivated", snpnMode, askedMa], [smCauseIs 27, smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33], [deactivates rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, the DNN or no DNN, and the (mapped) subscribed SNPN S-NSSAI or no S-NSSAI given"]),
   ([backOffInMessage, backOffValueIs "deactivated", snpnMode, smCauseIs 27], [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa], [deactivates rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, and the DNN or no DNN given"]),
   ([backOffInMessage, backOffValueIs "deactivated", snpnMode, smCauseIs 27, askedMa], [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33], [deactivates rejectionBackOff, timerScope rejectionBackOff "the SNPN, the selected entry or PLMN subscription, and the DNN or no DNN given"])]

/-- With a Back-off timer value IE and a cause other than #26, #28, #39, #46, #50, #51, #54, #57, #58, #61, #67, #68, #69, #86, and #33 for an MA PDU session, a value neither zero nor deactivated starts the back-off timer of the PDU session establishment, and a deactivated one holds it deactivated, for the PLMN, the DNN or no DNN and the (mapped) HPLMN S-NSSAI or no S-NSSAI given, or the PLMN and the DNN or no DNN for #27; in an SNPN, also with the selected entry or PLMN subscription and the subscribed SNPN S-NSSAI. -/
abbrev startsRejectBackOff : Rule (Step getsEstablishmentReject) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase startsRejectBackOffCases
  demands x := x.done = true
  respected := { facts := [(backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (snpnMode, false), (smCauseIs 27, false), (smCauseIs 26, false), (smCauseIs 28, false), (smCauseIs 39, false), (smCauseIs 46, false), (smCauseIs 50, false), (smCauseIs 51, false), (smCauseIs 54, false), (smCauseIs 57, false), (smCauseIs 58, false), (smCauseIs 61, false), (smCauseIs 67, false), (smCauseIs 68, false), (smCauseIs 69, false), (smCauseIs 86, false), (askedMa, false)], deed := startsAsReceived rejectionBackOff, done := true }
  broken := { facts := [(backOffInMessage, true), (backOffValueIs "neither zero nor deactivated", true), (snpnMode, false), (smCauseIs 27, false), (smCauseIs 26, false), (smCauseIs 28, false), (smCauseIs 39, false), (smCauseIs 46, false), (smCauseIs 50, false), (smCauseIs 51, false), (smCauseIs 54, false), (smCauseIs 57, false), (smCauseIs 58, false), (smCauseIs 61, false), (smCauseIs 67, false), (smCauseIs 68, false), (smCauseIs 69, false), (smCauseIs 86, false), (askedMa, false)], deed := startsAsReceived rejectionBackOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsRejectBackOff.watch : Watch startsRejectBackOff where read := fun es => onlyAbout (startsRejectBackOffCases.flatMap (·.2.2)) (ueSteps getsEstablishmentReject .whole es)

def mayAskAgainAfterRejectCases : List StepCase :=
  [([smCauseIs 26], [backOffInMessage], [initiates establishmentProc, initiates ueModificationProc]),
   ([smCauseIs 67], [backOffInMessage], [initiates establishmentProc, initiates ueModificationProc]),
   ([smCauseIs 69], [backOffInMessage], [initiates establishmentProc, initiates ueModificationProc]),
   ([smCauseIs 26, backOffInMessage, backOffValueIs "zero"], [], [initiates establishmentProc, initiates ueModificationProc]),
   ([smCauseIs 67, backOffInMessage, backOffValueIs "zero"], [], [initiates establishmentProc, initiates ueModificationProc]),
   ([smCauseIs 69, backOffInMessage, backOffValueIs "zero"], [], [initiates establishmentProc, initiates ueModificationProc]),
   ([backOffInMessage, backOffValueIs "zero"], [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa], [initiates establishmentProc]),
   ([backOffInMessage, backOffValueIs "zero", askedMa], [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33], [initiates establishmentProc])]

/-- With #26, #67 or #69 without Back-off timer value IE, or with a zero one, the UE may ask again for a PDU session establishment or modification for the same DNN, S-NSSAI or their absence; with one of the other causes and a zero value, for the PDU session establishment. -/
abbrev mayAskAgainAfterReject : Rule (Step getsEstablishmentReject) where
  sources := [⟨"24.501", "6.4.1.4.2"⟩, ⟨"24.501", "6.4.1.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskAgainAfterRejectCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 26, true), (backOffInMessage, false)], deed := initiates establishmentProc, done := true }
  broken := { facts := [(smCauseIs 26, true), (backOffInMessage, false)], deed := initiates establishmentProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskAgainAfterReject.watch : Watch mayAskAgainAfterReject where read := fun es => onlyAbout (mayAskAgainAfterRejectCases.flatMap (·.2.2)) (ueSteps getsEstablishmentReject .whole es)

def usesRetryTimerWithoutBackOffCases : List StepCase :=
  [([smCauseIs 8, inHomePlmn, smRetryConfigured], [backOffInMessage, snpnMode], [startsEstablishmentBackOffWith "the configured SM Retry Timer value"]),
   ([smCauseIs 8], [backOffInMessage, snpnMode, inHomePlmn], [startsEstablishmentBackOffWith "the default value of 12 minutes"]),
   ([smCauseIs 8], [backOffInMessage, snpnMode, smRetryConfigured], [startsEstablishmentBackOffWith "the default value of 12 minutes"]),
   ([smCauseIs 8, snpnMode, smRetryForSnpn], [backOffInMessage], [startsEstablishmentBackOffWith "the configured SM Retry Timer value"]),
   ([smCauseIs 8, snpnMode], [backOffInMessage, smRetryForSnpn], [startsEstablishmentBackOffWith "the default value of 12 minutes"]),
   ([smCauseIs 32, inHomePlmn, smRetryConfigured], [backOffInMessage, snpnMode], [startsEstablishmentBackOffWith "the configured SM Retry Timer value"]),
   ([smCauseIs 32], [backOffInMessage, snpnMode, inHomePlmn], [startsEstablishmentBackOffWith "the default value of 12 minutes"]),
   ([smCauseIs 32], [backOffInMessage, snpnMode, smRetryConfigured], [startsEstablishmentBackOffWith "the default value of 12 minutes"]),
   ([smCauseIs 32, snpnMode, smRetryForSnpn], [backOffInMessage], [startsEstablishmentBackOffWith "the configured SM Retry Timer value"]),
   ([smCauseIs 32, snpnMode], [backOffInMessage, smRetryForSnpn], [startsEstablishmentBackOffWith "the default value of 12 minutes"]),
   ([smCauseIs 70, inHomePlmn, smRetryConfigured], [backOffInMessage, snpnMode], [startsEstablishmentBackOffWith "the configured SM Retry Timer value"]),
   ([smCauseIs 70], [backOffInMessage, snpnMode, inHomePlmn], [startsEstablishmentBackOffWith "the default value of 12 minutes"]),
   ([smCauseIs 70], [backOffInMessage, snpnMode, smRetryConfigured], [startsEstablishmentBackOffWith "the default value of 12 minutes"]),
   ([smCauseIs 70, snpnMode, smRetryForSnpn], [backOffInMessage], [startsEstablishmentBackOffWith "the configured SM Retry Timer value"]),
   ([smCauseIs 70, snpnMode], [backOffInMessage, smRetryForSnpn], [startsEstablishmentBackOffWith "the default value of 12 minutes"]),
   ([smCauseIs 27, inHomePlmn, smRetryConfigured], [backOffInMessage, snpnMode], [startsEstablishmentBackOffWith "the configured SM Retry Timer value"]),
   ([smCauseIs 27], [backOffInMessage, snpnMode, inHomePlmn], [startsEstablishmentBackOffWith "the default value of 12 minutes"]),
   ([smCauseIs 27], [backOffInMessage, snpnMode, smRetryConfigured], [startsEstablishmentBackOffWith "the default value of 12 minutes"]),
   ([smCauseIs 27, snpnMode, smRetryForSnpn], [backOffInMessage], [startsEstablishmentBackOffWith "the configured SM Retry Timer value"]),
   ([smCauseIs 27, snpnMode], [backOffInMessage, smRetryForSnpn], [startsEstablishmentBackOffWith "the default value of 12 minutes"]),
   ([smCauseIs 33, inHomePlmn, smRetryConfigured], [backOffInMessage, askedMa, snpnMode], [startsEstablishmentBackOffWith "the configured SM Retry Timer value"]),
   ([smCauseIs 33], [backOffInMessage, askedMa, snpnMode, inHomePlmn], [startsEstablishmentBackOffWith "the default value of 12 minutes"]),
   ([smCauseIs 33], [backOffInMessage, askedMa, snpnMode, smRetryConfigured], [startsEstablishmentBackOffWith "the default value of 12 minutes"]),
   ([smCauseIs 33, snpnMode, smRetryForSnpn], [backOffInMessage, askedMa], [startsEstablishmentBackOffWith "the configured SM Retry Timer value"]),
   ([smCauseIs 33, snpnMode], [backOffInMessage, askedMa, smRetryForSnpn], [startsEstablishmentBackOffWith "the default value of 12 minutes"])]

/-- Without Back-off timer value IE, with #8, #27, #32, #33 for a PDU session that is not an MA PDU session, or #70, the UE starts the back-off timer with the configured SM Retry Timer value in the HPLMN or an EHPLMN, or with the one for the current SNPN in an SNPN; otherwise with the default value of 12 minutes. -/
abbrev usesRetryTimerWithoutBackOff : Rule (Step getsEstablishmentReject) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase usesRetryTimerWithoutBackOffCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 8, true), (inHomePlmn, true), (smRetryConfigured, true), (backOffInMessage, false), (snpnMode, false)], deed := startsEstablishmentBackOffWith "the configured SM Retry Timer value", done := true }
  broken := { facts := [(smCauseIs 8, true), (inHomePlmn, true), (smRetryConfigured, true), (backOffInMessage, false), (snpnMode, false)], deed := startsEstablishmentBackOffWith "the configured SM Retry Timer value", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesRetryTimerWithoutBackOff.watch : Watch usesRetryTimerWithoutBackOff where read := fun es => onlyAbout (usesRetryTimerWithoutBackOffCases.flatMap (·.2.2)) (ueSteps getsEstablishmentReject .whole es)

def scopesForEquivalentsCases : List StepCase :=
  [([backOffInMessage, noEquivalentReattempt, reattemptAllowed], [backOffValueIs "zero", smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa, snpnMode], [timerScope rejectionBackOff "each PLMN of the equivalent PLMN list with the combination, in N1 mode only"]),
   ([backOffInMessage, noEquivalentReattempt, askedMa, reattemptAllowed], [backOffValueIs "zero", smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33, snpnMode], [timerScope rejectionBackOff "each PLMN of the equivalent PLMN list with the combination, in N1 mode only"]),
   ([backOffInMessage, noEquivalentReattempt], [backOffValueIs "zero", smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa, snpnMode, reattemptAllowed], [timerScope rejectionBackOff "each PLMN of the equivalent PLMN list with the combination, in S1 and N1 mode"]),
   ([backOffInMessage, noEquivalentReattempt, askedMa], [backOffValueIs "zero", smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33, snpnMode, reattemptAllowed], [timerScope rejectionBackOff "each PLMN of the equivalent PLMN list with the combination, in S1 and N1 mode"]),
   ([backOffInMessage, noEquivalentReattempt, snpnMode, supportsEquivalentSnpns], [backOffValueIs "zero", smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, askedMa], [timerScope rejectionBackOff "each SNPN of the equivalent SNPN list with the combination, in N1 mode"]),
   ([backOffInMessage, noEquivalentReattempt, askedMa, snpnMode, supportsEquivalentSnpns], [backOffValueIs "zero", smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86, smCauseIs 33], [timerScope rejectionBackOff "each SNPN of the equivalent SNPN list with the combination, in N1 mode"])]

/-- When the Re-attempt indicator IE says that re-attempt in an equivalent PLMN or SNPN is not allowed, the back-off timer started or deactivated holds for each PLMN of the equivalent PLMN list with the combination, in N1 mode only if re-attempt in S1 mode is allowed, in S1 and N1 mode otherwise; in an SNPN, for a UE supporting equivalent SNPNs, for each SNPN of the equivalent SNPN list, in N1 mode. -/
abbrev scopesForEquivalents : Rule (Step getsEstablishmentReject) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase scopesForEquivalentsCases
  demands x := x.done = true
  respected := { facts := [(backOffInMessage, true), (noEquivalentReattempt, true), (reattemptAllowed, true), (backOffValueIs "zero", false), (smCauseIs 26, false), (smCauseIs 28, false), (smCauseIs 39, false), (smCauseIs 46, false), (smCauseIs 50, false), (smCauseIs 51, false), (smCauseIs 54, false), (smCauseIs 57, false), (smCauseIs 58, false), (smCauseIs 61, false), (smCauseIs 67, false), (smCauseIs 68, false), (smCauseIs 69, false), (smCauseIs 86, false), (askedMa, false), (snpnMode, false)], deed := timerScope rejectionBackOff "each PLMN of the equivalent PLMN list with the combination, in N1 mode only", done := true }
  broken := { facts := [(backOffInMessage, true), (noEquivalentReattempt, true), (reattemptAllowed, true), (backOffValueIs "zero", false), (smCauseIs 26, false), (smCauseIs 28, false), (smCauseIs 39, false), (smCauseIs 46, false), (smCauseIs 50, false), (smCauseIs 51, false), (smCauseIs 54, false), (smCauseIs 57, false), (smCauseIs 58, false), (smCauseIs 61, false), (smCauseIs 67, false), (smCauseIs 68, false), (smCauseIs 69, false), (smCauseIs 86, false), (askedMa, false), (snpnMode, false)], deed := timerScope rejectionBackOff "each PLMN of the equivalent PLMN list with the combination, in N1 mode only", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scopesForEquivalents.watch : Watch scopesForEquivalents where read := fun es => onlyAbout (scopesForEquivalentsCases.flatMap (·.2.2)) (ueSteps getsEstablishmentReject .whole es)

def releasesForMissingSessionCases : List StepCase :=
  [([smCauseIs 54, asksHandover], [], [releasesLocally])]

/-- With #54 for a handover between 3GPP access and non-3GPP access, the UE releases locally the existing PDU session of the PDU session ID of the reject. -/
abbrev releasesForMissingSession : Rule (Step getsEstablishmentReject) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesForMissingSessionCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 54, true), (asksHandover, true)], deed := releasesLocally, done := true }
  broken := { facts := [(smCauseIs 54, true), (asksHandover, true)], deed := releasesLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesForMissingSession.watch : Watch releasesForMissingSession where read := fun es => onlyAbout (releasesForMissingSessionCases.flatMap (·.2.2)) (ueSteps getsEstablishmentReject .whole es)

def mayAskInitialAfterMissingSessionCases : List StepCase :=
  [([smCauseIs 54], [], [asksInitialAgain])]

/-- It may then ask with request type initial request for a PDU session of the same DNN and (mapped) S-NSSAI, or their absence. -/
abbrev mayAskInitialAfterMissingSession : Rule (Step getsEstablishmentReject) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskInitialAfterMissingSessionCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 54, true)], deed := asksInitialAgain, done := true }
  broken := { facts := [(smCauseIs 54, true)], deed := asksInitialAgain, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskInitialAfterMissingSession.watch : Watch mayAskInitialAfterMissingSession where read := fun es => onlyAbout (mayAskInitialAfterMissingSessionCases.flatMap (·.2.2)) (ueSteps getsEstablishmentReject .whole es)

def mayAskOtherTypeAfter28Cases : List StepCase :=
  [([smCauseIs 28, typeGiven], [], [asksOtherType])]

/-- With #28 for a request that gave a PDU session type, also for an MA PDU session, the UE may ask for a new PDU session of another PDU session type. -/
abbrev mayAskOtherTypeAfter28 : Rule (Step getsEstablishmentReject) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskOtherTypeAfter28Cases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 28, true), (typeGiven, true)], deed := asksOtherType, done := true }
  broken := { facts := [(smCauseIs 28, true), (typeGiven, true)], deed := asksOtherType, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskOtherTypeAfter28.watch : Watch mayAskOtherTypeAfter28 where read := fun es => onlyAbout (mayAskOtherTypeAfter28Cases.flatMap (·.2.2)) (ueSteps getsEstablishmentReject .whole es)

def evaluatesUrspAfterRefusalCases : List StepCase :=
  [([smCauseIs 50], [], [evaluatesUrsp]),
   ([smCauseIs 51], [], [evaluatesUrsp]),
   ([smCauseIs 57], [], [evaluatesUrsp]),
   ([smCauseIs 58], [], [evaluatesUrsp]),
   ([smCauseIs 61], [], [evaluatesUrsp]),
   ([smCauseIs 68], [], [evaluatesUrsp]),
   ([smCauseIs 33, askedMa], [], [evaluatesUrsp])]

/-- With #50, #51, #57, #58, #61, #68, or #33 for an MA PDU session, the UE evaluates the URSP rules, if it has them. -/
abbrev evaluatesUrspAfterRefusal : Rule (Step getsEstablishmentReject) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase evaluatesUrspAfterRefusalCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 50, true)], deed := evaluatesUrsp, done := true }
  broken := { facts := [(smCauseIs 50, true)], deed := evaluatesUrsp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def evaluatesUrspAfterRefusal.watch : Watch evaluatesUrspAfterRefusal where read := fun es => onlyAbout (evaluatesUrspAfterRefusalCases.flatMap (·.2.2)) (ueSteps getsEstablishmentReject .whole es)

def mayAskAfterUrspFor33Cases : List StepCase :=
  [([smCauseIs 33, askedMa], [], [initiates establishmentProc])]

/-- With #33 for an MA PDU session, it may send a PDU SESSION ESTABLISHMENT REQUEST after this evaluation. -/
abbrev mayAskAfterUrspFor33 : Rule (Step getsEstablishmentReject) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskAfterUrspFor33Cases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 33, true), (askedMa, true)], deed := initiates establishmentProc, done := true }
  broken := { facts := [(smCauseIs 33, true), (askedMa, true)], deed := initiates establishmentProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskAfterUrspFor33.watch : Watch mayAskAfterUrspFor33 where read := fun es => onlyAbout (mayAskAfterUrspFor33Cases.flatMap (·.2.2)) (ueSteps getsEstablishmentReject .whole es)

def heldBackByEstablishmentBackOffCases : List StepCase :=
  [([blockedBy rejectionBackOff], [emergencyRequest, highPriority], [initiates establishmentProc]),
   ([blockedBy dnnSliceBackOff], [], [initiates establishmentProc]),
   ([s1BackOffN1Barred], [], [initiates establishmentProc])]

/-- While the back-off timer of the PDU session establishment runs or is deactivated for the combination of the request, the UE does not request the establishment, except for emergency services or as a UE of high priority access; nor while the back-off timer of a DNN not supported or not subscribed in a slice holds the DNN and S-NSSAI or no S-NSSAI, until the DNN comes in LADN information; nor after an inter-system change to N1 mode, for the DNN or no DNN with any S-NSSAI or none, while a back-off timer started or deactivated in S1 mode with re-attempt in N1 mode not allowed runs. -/
abbrev heldBackByEstablishmentBackOff : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase heldBackByEstablishmentBackOffCases
  demands x := x.done = false
  respected := { facts := [(blockedBy rejectionBackOff, true), (emergencyRequest, false), (highPriority, false)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(blockedBy rejectionBackOff, true), (emergencyRequest, false), (highPriority, false)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heldBackByEstablishmentBackOff.watch : Watch heldBackByEstablishmentBackOff where read := fun es => onlyAbout (heldBackByEstablishmentBackOffCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def mayAskWhenTimerHoldsElsewhereCases : List StepCase :=
  [([leftNetworkOnly t3584], [blockedBy t3396, blockedBy t3584, blockedBy t3585, blockedBy rejectionBackOff, blockedBy authBackOff, blockedBy dnnSliceBackOff, allPlmnsTimer t3584, allPlmnsTimer t3585, allPlmnsTimerNoSlice t3584, allPlmnsTimerNoSlice t3585, s1BackOffN1Barred, ladnHeld], [initiates establishmentProc]),
   ([leftNetworkOnly t3585], [blockedBy t3396, blockedBy t3584, blockedBy t3585, blockedBy rejectionBackOff, blockedBy authBackOff, blockedBy dnnSliceBackOff, allPlmnsTimer t3584, allPlmnsTimer t3585, allPlmnsTimerNoSlice t3584, allPlmnsTimerNoSlice t3585, s1BackOffN1Barred, ladnHeld], [initiates establishmentProc]),
   ([leftNetworkOnly rejectionBackOff], [blockedBy t3396, blockedBy t3584, blockedBy t3585, blockedBy rejectionBackOff, blockedBy authBackOff, blockedBy dnnSliceBackOff, allPlmnsTimer t3584, allPlmnsTimer t3585, allPlmnsTimerNoSlice t3584, allPlmnsTimerNoSlice t3585, s1BackOffN1Barred, ladnHeld], [initiates establishmentProc]),
   ([s1BackOffN1Allowed], [blockedBy t3396, blockedBy t3584, blockedBy t3585, blockedBy rejectionBackOff, blockedBy authBackOff, blockedBy dnnSliceBackOff, allPlmnsTimer t3584, allPlmnsTimer t3585, allPlmnsTimerNoSlice t3584, allPlmnsTimerNoSlice t3585, s1BackOffN1Barred, ladnHeld], [initiates establishmentProc])]

/-- After a change of PLMN or SNPN, a T3584, T3585 or back-off timer of the PDU session establishment that holds only for the network left lets the UE request the establishment in the new one; a back-off timer of S1 mode with re-attempt in N1 mode allowed does not keep it from requesting it after an inter-system change to N1 mode. -/
abbrev mayAskWhenTimerHoldsElsewhere : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.4.1.4.2"⟩, ⟨"24.501", "6.4.1.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskWhenTimerHoldsElsewhereCases
  demands x := x.done = true
  respected := { facts := [(leftNetworkOnly t3584, true), (blockedBy t3396, false), (blockedBy t3584, false), (blockedBy t3585, false), (blockedBy rejectionBackOff, false), (blockedBy authBackOff, false), (blockedBy dnnSliceBackOff, false), (allPlmnsTimer t3584, false), (allPlmnsTimer t3585, false), (allPlmnsTimerNoSlice t3584, false), (allPlmnsTimerNoSlice t3585, false), (s1BackOffN1Barred, false), (ladnHeld, false)], deed := initiates establishmentProc, done := true }
  broken := { facts := [(leftNetworkOnly t3584, true), (blockedBy t3396, false), (blockedBy t3584, false), (blockedBy t3585, false), (blockedBy rejectionBackOff, false), (blockedBy authBackOff, false), (blockedBy dnnSliceBackOff, false), (allPlmnsTimer t3584, false), (allPlmnsTimer t3585, false), (allPlmnsTimerNoSlice t3584, false), (allPlmnsTimerNoSlice t3585, false), (s1BackOffN1Barred, false), (ladnHeld, false)], deed := initiates establishmentProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskWhenTimerHoldsElsewhere.watch : Watch mayAskWhenTimerHoldsElsewhere where read := fun es => onlyAbout (mayAskWhenTimerHoldsElsewhereCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def emergencyDespiteT3585Cases : List StepCase :=
  [([hasMmContext, emergencyRequest, blockedBy t3585], [], [emergencyEstablishment])]

/-- A running or deactivated T3585 does not keep the UE from requesting a PDU session for emergency services. -/
abbrev emergencyDespiteT3585 : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.4.1.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase emergencyDespiteT3585Cases
  demands x := x.done = true
  respected := { facts := [(hasMmContext, true), (emergencyRequest, true), (blockedBy t3585, true)], deed := emergencyEstablishment, done := true }
  broken := { facts := [(hasMmContext, true), (emergencyRequest, true), (blockedBy t3585, true)], deed := emergencyEstablishment, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyDespiteT3585.watch : Watch emergencyDespiteT3585 where read := fun es => onlyAbout (emergencyDespiteT3585Cases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def noTypeOrSscAgainstRefusalCases : List StepCase :=
  [([typeHeldByAccept], [], [asksDisallowedType]),
   ([typeHeldByReject], [], [asksDisallowedType]),
   ([sscHeld], [], [asksDisallowedSsc])]

/-- While other PDU session types are held back for the DNN and S-NSSAI, after an accept of an IPv4v6 request with #50 or #51 or after a reject with #50, #51, #57, #58 or #61, the UE does not ask another PDU session for them with another type; while SSC modes are held back after #68, not with the same SSC mode nor one outside the Allowed SSC mode IE. -/
abbrev noTypeOrSscAgainstRefusal : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.3"⟩, ⟨"24.501", "6.4.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noTypeOrSscAgainstRefusalCases
  demands x := x.done = false
  respected := { facts := [(typeHeldByAccept, true)], deed := asksDisallowedType, done := false }
  broken := { facts := [(typeHeldByAccept, true)], deed := asksDisallowedType, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTypeOrSscAgainstRefusal.watch : Watch noTypeOrSscAgainstRefusal where read := fun es => onlyAbout (noTypeOrSscAgainstRefusalCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def noLadnRequestAfter46Cases : List StepCase :=
  [([ladnHeld], [dataOffChange], [initiates establishmentProc, initiates ueModificationProc])]

/-- Rejected with #46 and outside the LADN service area, until its LADN information for the DNN is updated, the UE requests for the LADN DNN neither a PDU session establishment nor a modification, except one to report a change of its 3GPP PS data off UE status. -/
abbrev noLadnRequestAfter46 : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noLadnRequestAfter46Cases
  demands x := x.done = false
  respected := { facts := [(ladnHeld, true), (dataOffChange, false)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(ladnHeld, true), (dataOffChange, false)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noLadnRequestAfter46.watch : Watch noLadnRequestAfter46 where read := fun es => onlyAbout (noLadnRequestAfter46Cases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def mayWithholdInEquivalentCases : List StepCase :=
  [([rejectedNoReattempt, newEquivalentNetwork], [], [withholdsAutomaticRequest])]

/-- Rejected with #8, #27, #32, #33 not for an MA PDU session, or #70, without Re-attempt indicator IE, the UE may choose not to send automatically a new request for the same combination and PDU session type when it registers in a new PLMN or SNPN of the equivalent list. -/
abbrev mayWithholdInEquivalent : Rule (Step changesNetwork) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayWithholdInEquivalentCases
  demands x := x.done = true
  respected := { facts := [(rejectedNoReattempt, true), (newEquivalentNetwork, true)], deed := withholdsAutomaticRequest, done := true }
  broken := { facts := [(rejectedNoReattempt, true), (newEquivalentNetwork, true)], deed := withholdsAutomaticRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayWithholdInEquivalent.watch : Watch mayWithholdInEquivalent where read := fun es => onlyAbout (mayWithholdInEquivalentCases.flatMap (·.2.2)) (ueSteps changesNetwork .whole es)

def keepsRejectBackOffAcrossChangesCases : List StepCase :=
  [([holdsTimer rejectionBackOff], [], [stops rejectionBackOff])]

/-- A change of PLMN or SNPN, an inter-system change, or a registration over another access type stops no back-off timer of the PDU session establishment, which stays deactivated if it was. -/
abbrev keepsRejectBackOffAcrossChanges : Rule (Step changesNetwork) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsRejectBackOffAcrossChangesCases
  demands x := x.done = false
  respected := { facts := [(holdsTimer rejectionBackOff, true)], deed := stops rejectionBackOff, done := false }
  broken := { facts := [(holdsTimer rejectionBackOff, true)], deed := stops rejectionBackOff, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsRejectBackOffAcrossChanges.watch : Watch keepsRejectBackOffAcrossChanges where read := fun es => onlyAbout (keepsRejectBackOffAcrossChangesCases.flatMap (·.2.2)) (ueSteps changesNetwork .whole es)

def appliesRetryAtRatChangeForPdnCases : List StepCase :=
  [([inHomePlmn, retryAtRatConfigured], [reattemptIndicated], [appliesRetryAtRat])]

/-- Without Re-attempt indicator IE about S1 mode, or ignoring it, a UE in its HPLMN or an EHPLMN uses the configured SM_RetryAtRATChange value to decide whether it may attempt a PDN connectivity procedure in S1 mode for the same DNN, or no DNN. -/
abbrev appliesRetryAtRatChangeForPdn : Rule (Step wantsPdnInS1) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase appliesRetryAtRatChangeForPdnCases
  demands x := x.done = true
  respected := { facts := [(inHomePlmn, true), (retryAtRatConfigured, true), (reattemptIndicated, false)], deed := appliesRetryAtRat, done := true }
  broken := { facts := [(inHomePlmn, true), (retryAtRatConfigured, true), (reattemptIndicated, false)], deed := appliesRetryAtRat, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def appliesRetryAtRatChangeForPdn.watch : Watch appliesRetryAtRatChangeForPdn where read := fun es => onlyAbout (appliesRetryAtRatChangeForPdnCases.flatMap (·.2.2)) (ueSteps wantsPdnInS1 .whole es)

def abortsWhenDnnNotInSliceCases : List StepCase :=
  [([notForwardedFor dnnRefusal], [], [stops t3580, abortsEstablishment]),
   ([notForwardedFor dnnRefusal, backOffFromMm, backOffValueIs "neither zero nor deactivated"], [], [startsAsReceived dnnSliceBackOff]),
   ([notForwardedFor dnnRefusal, backOffFromMm, backOffValueIs "deactivated"], [], [deactivates dnnSliceBackOff]),
   ([notForwardedFor dnnRefusal], [backOffFromMm], [deactivates dnnSliceBackOff])]

/-- Told that the request was not forwarded because the DNN is not supported or not subscribed in a slice, the UE stops T3580 and aborts the procedure; with a value neither zero nor deactivated it starts the back-off timer with it for the PLMN, or the SNPN with the selected entry or PLMN subscription, the DNN and the S-NSSAI sent or no S-NSSAI; without value or with a deactivated one it holds this timer deactivated. -/
abbrev abortsWhenDnnNotInSlice : Rule (Step establishmentNotForwarded) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase abortsWhenDnnNotInSliceCases
  demands x := x.done = true
  respected := { facts := [(notForwardedFor dnnRefusal, true)], deed := stops t3580, done := true }
  broken := { facts := [(notForwardedFor dnnRefusal, true)], deed := stops t3580, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsWhenDnnNotInSlice.watch : Watch abortsWhenDnnNotInSlice where read := fun es => onlyAbout (abortsWhenDnnNotInSliceCases.flatMap (·.2.2)) (ueSteps establishmentNotForwarded .whole es)

def mayAskAgainAfterDnnRefusalCases : List StepCase :=
  [([notForwardedFor dnnRefusal, backOffFromMm, backOffValueIs "zero"], [], [initiates establishmentProc])]

/-- With a zero value, it may ask again for the same combination. -/
abbrev mayAskAgainAfterDnnRefusal : Rule (Step establishmentNotForwarded) where
  sources := [⟨"24.501", "6.4.1.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskAgainAfterDnnRefusalCases
  demands x := x.done = true
  respected := { facts := [(notForwardedFor dnnRefusal, true), (backOffFromMm, true), (backOffValueIs "zero", true)], deed := initiates establishmentProc, done := true }
  broken := { facts := [(notForwardedFor dnnRefusal, true), (backOffFromMm, true), (backOffValueIs "zero", true)], deed := initiates establishmentProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskAgainAfterDnnRefusal.watch : Watch mayAskAgainAfterDnnRefusal where read := fun es => onlyAbout (mayAskAgainAfterDnnRefusalCases.flatMap (·.2.2)) (ueSteps establishmentNotForwarded .whole es)

end FiveG.Nas
