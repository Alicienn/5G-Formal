import FiveG.Nas.Reading

/-! The service request procedure that fails in the UE: for emergency services and their fallback (24.501 5.6.1.6, 5.6.1.6A), and the abnormal cases (24.501 5.6.1.7). -/
namespace FiveG.Nas

/-- If the service request for initiating an emergency PDU session or an emergency services fallback fails due to AUTHENTICATION REJECT, the UE performs the procedures of 5.4.1. -/
abbrev failureHandlesAuthentication : Rule (Step serviceFails) where
  sources := [⟨"24.501", "5.6.1.6"⟩, ⟨"24.501", "5.6.1.6A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (failedBy byAuthentication) ∧ (x.is forEmergency ∨ x.is (serviceFor caseH)) ∧ x.concerns [performs authenticationRejectHandling]
  demands x := x.done = true
  respected := { facts := [(failedBy byAuthentication, true), (forEmergency, true)], deed := performs authenticationRejectHandling, done := true }
  broken := { facts := [(failedBy byAuthentication, true), (forEmergency, true)], deed := performs authenticationRejectHandling, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureHandlesAuthentication.watch : Watch failureHandlesAuthentication where read := fun es => onlyAbout [performs authenticationRejectHandling] (ueSteps serviceFails .whole es)

/-- If the service request for initiating an emergency PDU session is not accepted, or fails due to AUTHENTICATION REJECT or the abnormal cases a, f or l of 5.6.1.7, and the UE is in the same selected PLMN where the last service request was attempted, it either informs upper layers of the failure, or de-registers locally, if not de-registered already, and attempts initial registration for emergency services. -/
abbrev emergencyFailureNotice : Rule (Step serviceFails) where
  sources := [⟨"24.501", "5.6.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is forEmergency ∧ x.is samePlmnAsAttempt ∧ (∃ w ∈ [serviceRejectName, byAbnormalReject, byAuthentication, byExpiry, byCollision, byLowerLayers], x.is (failedBy w)) ∧ x.concerns [performs failureNoticeOrEmergencyRegistration]
  demands x := x.done = true
  respected := { facts := [(forEmergency, true), (samePlmnAsAttempt, true), (failedBy byExpiry, true)], deed := performs failureNoticeOrEmergencyRegistration, done := true }
  broken := { facts := [(forEmergency, true), (samePlmnAsAttempt, true), (failedBy byExpiry, true)], deed := performs failureNoticeOrEmergencyRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyFailureNotice.watch : Watch emergencyFailureNotice where read := fun es => onlyAbout [performs failureNoticeOrEmergencyRegistration] (ueSteps serviceFails .whole es)

/-- If the service request for initiating a PDU session for emergency services fails because the access attempt is barred, the UE informs upper layers of the failure to access the network. -/
abbrev emergencyBarredNotice : Rule (Step serviceFails) where
  sources := [⟨"24.501", "5.6.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is forEmergency ∧ x.is (failedBy byBarring) ∧ x.concerns [performs failureNotice]
  demands x := x.done = true
  respected := { facts := [(forEmergency, true), (failedBy byBarring, true)], deed := performs failureNotice, done := true }
  broken := { facts := [(forEmergency, true), (failedBy byBarring, true)], deed := performs failureNotice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyBarredNotice.watch : Watch emergencyBarredNotice where read := fun es => onlyAbout [performs failureNotice] (ueSteps serviceFails .whole es)

/-- If the service request for initiating an emergency services fallback is not accepted or fails due to AUTHENTICATION REJECT, the UE does not attempt to select an E-UTRA cell connected to EPC or 5GCN, and it is camped on an NR or E-UTRA cell connected to 5GCN in the same PLMN where the last service request was attempted, it informs upper layers of the failure of the procedure. -/
abbrev fallbackFailureNotice : Rule (Step serviceFails) where
  sources := [⟨"24.501", "5.6.1.6A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (serviceFor caseH) ∧ (∃ w ∈ [serviceRejectName, byAbnormalReject, byAuthentication], x.is (failedBy w)) ∧ x.isNot attemptsEutra ∧ x.is campedOn5gcn ∧ x.is samePlmnAsAttempt ∧ x.concerns [performs failureNotice]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseH, true), (failedBy byAuthentication, true), (attemptsEutra, false), (campedOn5gcn, true), (samePlmnAsAttempt, true)], deed := performs failureNotice, done := true }
  broken := { facts := [(serviceFor caseH, true), (failedBy byAuthentication, true), (attemptsEutra, false), (campedOn5gcn, true), (samePlmnAsAttempt, true)], deed := performs failureNotice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackFailureNotice.watch : Watch fallbackFailureNotice where read := fun es => onlyAbout [performs failureNotice] (ueSteps serviceFails .whole es)

/-- If the service request for initiating an emergency services fallback fails because T3517 expires, the UE informs upper layers of the failure of the emergency services fallback. -/
abbrev fallbackExpiryNotice : Rule (Step serviceFails) where
  sources := [⟨"24.501", "5.6.1.6A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (serviceFor caseH) ∧ x.is (failedBy byExpiry) ∧ x.concerns [performs failureNotice]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseH, true), (failedBy byExpiry, true)], deed := performs failureNotice, done := true }
  broken := { facts := [(serviceFor caseH, true), (failedBy byExpiry, true)], deed := performs failureNotice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackExpiryNotice.watch : Watch fallbackExpiryNotice where read := fun es => onlyAbout [performs failureNotice] (ueSteps serviceFails .whole es)

/-- If the service request procedure for initiating an emergency services fallback fails due to another abnormal case of 5.6.1.7, a SERVICE REJECT that is one included, the UE may abort the procedure, if not aborted already, and attempt to select an E-UTRA cell connected to EPC or 5GCN. -/
abbrev fallbackMaySelectEutra : Rule (Step serviceFails) where
  sources := [⟨"24.501", "5.6.1.6A"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is (serviceFor caseH) ∧ (∃ w ∈ [byAbnormalReject, byCollision, byLowerLayers, byTransmission, byBarring], x.is (failedBy w)) ∧ x.concerns [aborts serviceProcedure, performs eutraCellSelection]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseH, true), (failedBy byLowerLayers, true)], deed := aborts serviceProcedure, done := true }
  broken := { facts := [(serviceFor caseH, true), (failedBy byLowerLayers, true)], deed := aborts serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackMaySelectEutra.watch : Watch fallbackMaySelectEutra where read := fun es => onlyAbout [aborts serviceProcedure, performs eutraCellSelection] (ueSteps serviceFails .whole es)

/-- If the UE that attempts to select an E-UTRA cell after such a failure or rejection finds a suitable one, it proceeds with the appropriate EMM or 5GMM procedures. -/
abbrev proceedsInEutra : Rule (Step serviceFails) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.6.1.6A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (serviceFor caseH) ∧ x.is attemptsEutra ∧ x.is foundEutra ∧ x.concerns [performs eutraProcedures]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseH, true), (attemptsEutra, true), (foundEutra, true)], deed := performs eutraProcedures, done := true }
  broken := { facts := [(serviceFor caseH, true), (attemptsEutra, true), (foundEutra, true)], deed := performs eutraProcedures, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proceedsInEutra.watch : Watch proceedsInEutra where read := fun es => onlyAbout [performs eutraProcedures] (ueSteps serviceFails .whole es)

/-- When T3517 expires, the UE enters the state 5GMM-REGISTERED and aborts the procedure. -/
abbrev expiryAborts : Rule (Step (expires t3517)) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ x.concerns [enters registeredState, aborts serviceProcedure]
  demands x := x.done = true
  respected := { facts := [(servicePending, true)], deed := enters registeredState, done := true }
  broken := { facts := [(servicePending, true)], deed := enters registeredState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryAborts.watch : Watch expiryAborts where read := fun es => onlyAbout [enters registeredState, aborts serviceProcedure] (ueSteps (expires t3517) .whole es)

/-- If the procedure was triggered in 5GMM-IDLE mode, the UE releases locally any resources allocated for the service request procedure. -/
abbrev expiryReleases : Rule (Step (expires t3517)) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ x.is fromIdle ∧ x.concerns [performs resourceRelease]
  demands x := x.done = true
  respected := { facts := [(servicePending, true), (fromIdle, true)], deed := performs resourceRelease, done := true }
  broken := { facts := [(servicePending, true), (fromIdle, true)], deed := performs resourceRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryReleases.watch : Watch expiryReleases where read := fun es => onlyAbout [performs resourceRelease] (ueSteps (expires t3517) .whole es)

/-- If the procedure was triggered in 5GMM-CONNECTED mode, the UE stays in 5GMM-CONNECTED mode. -/
abbrev expiryStaysConnected : Rule (Step (expires t3517)) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ x.isNot fromIdle ∧ x.concerns [staysConnected]
  demands x := x.done = true
  respected := { facts := [(servicePending, true), (fromIdle, false)], deed := staysConnected, done := true }
  broken := { facts := [(servicePending, true), (fromIdle, false)], deed := staysConnected, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryStaysConnected.watch : Watch expiryStaysConnected where read := fun es => onlyAbout [staysConnected] (ueSteps (expires t3517) .whole es)

/-- If the procedure was triggered in 5GMM-IDLE mode and is not for emergency services fallback, the UE increments the service request attempt counter; unless the procedure is to establish an emergency PDU session or in response to paging or notification, the UE has an emergency PDU session or is configured for high priority access, or, in NB-N1 mode, it may use exception data reporting. -/
abbrev expiryCounts : Rule (Step (expires t3517)) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ x.is fromIdle ∧ x.isNot forFallback ∧ x.notExempt [forEmergency, hasEmergency, highPriority] [caseA, caseB, caseG, caseP] ∧ x.notExceptional ∧ x.concerns [increments serviceCounter]
  demands x := x.done = true
  respected := { facts := [(servicePending, true), (fromIdle, true), (forFallback, false), (forEmergency, false), (hasEmergency, false), (highPriority, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (nbN1, false)], deed := increments serviceCounter, done := true }
  broken := { facts := [(servicePending, true), (fromIdle, true), (forFallback, false), (forEmergency, false), (hasEmergency, false), (highPriority, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (nbN1, false)], deed := increments serviceCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryCounts.watch : Watch expiryCounts where read := fun es => onlyAbout [increments serviceCounter] (ueSteps (expires t3517) .whole es)

/-- In these other cases, for emergency services fallback, and when the procedure was triggered in 5GMM-CONNECTED mode, the UE does not increment the service request attempt counter. -/
abbrev expiryCountsNot : Rule (Step (expires t3517)) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ (x.isNot fromIdle ∨ x.is forFallback ∨ x.exempt [forEmergency, hasEmergency, highPriority] [caseA, caseB, caseG, caseP] ∨ x.exceptional) ∧ x.concerns [increments serviceCounter]
  demands x := x.done = false
  respected := { facts := [(servicePending, true), (forFallback, true)], deed := increments serviceCounter, done := false }
  broken := { facts := [(servicePending, true), (forFallback, true)], deed := increments serviceCounter, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryCountsNot.watch : Watch expiryCountsNot where read := fun es => onlyAbout [increments serviceCounter] (ueSteps (expires t3517) .whole es)

/-- If the service request attempt counter, incremented or not, is then greater than or equal to 5, the UE starts T3525. The procedure was triggered in 5GMM-IDLE mode and is not for emergency services fallback. -/
abbrev expiryStartsT3525 : Rule (Step (expires t3517)) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ x.is fromIdle ∧ x.isNot forFallback ∧ (x.is attemptsUsedUp ∨ x.is lastAttempt ∧ x.notExempt [forEmergency, hasEmergency, highPriority] [caseA, caseB, caseG, caseP] ∧ x.notExceptional) ∧ x.concerns [starts t3525]
  demands x := x.done = true
  respected := { facts := [(servicePending, true), (fromIdle, true), (forFallback, false), (forEmergency, false), (hasEmergency, false), (highPriority, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (nbN1, false), (lastAttempt, true)], deed := starts t3525, done := true }
  broken := { facts := [(servicePending, true), (fromIdle, true), (forFallback, false), (forEmergency, false), (hasEmergency, false), (highPriority, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (nbN1, false), (lastAttempt, true)], deed := starts t3525, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryStartsT3525.watch : Watch expiryStartsT3525 where read := fun es => onlyAbout [starts t3525] (ueSteps (expires t3517) .whole es)

/-- If the service request attempt counter is then less than 5, the UE does not start T3525. -/
abbrev expiryStartsNoT3525 : Rule (Step (expires t3517)) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ x.isNot attemptsUsedUp ∧ (x.isNot lastAttempt ∨ x.exempt [forEmergency, hasEmergency, highPriority] [caseA, caseB, caseG, caseP] ∨ x.exceptional) ∧ x.concerns [starts t3525]
  demands x := x.done = false
  respected := { facts := [(servicePending, true), (lastAttempt, false), (attemptsUsedUp, false)], deed := starts t3525, done := false }
  broken := { facts := [(servicePending, true), (lastAttempt, false), (attemptsUsedUp, false)], deed := starts t3525, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryStartsNoT3525.watch : Watch expiryStartsNoT3525 where read := fun es => onlyAbout [starts t3525] (ueSteps (expires t3517) .whole es)

/-- If the UE starts T3525 and the procedure was initiated for an MO MMTEL voice call (access category 4), an MO MMTEL video call (5) or MO IMS registration related signalling (9), upper layers are notified that the service request was not initiated due to the start of T3525. -/
abbrev expiryNotice : Rule (Step (expires t3517)) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ x.is fromIdle ∧ x.isNot forFallback ∧ (x.is attemptsUsedUp ∨ x.is lastAttempt ∧ x.notExempt [forEmergency, hasEmergency, highPriority] [caseA, caseB, caseG, caseP] ∧ x.notExceptional) ∧ (∃ n ∈ [4, 5, 9], x.is (accessCategory n)) ∧ x.concerns [performs t3525Notice]
  demands x := x.done = true
  respected := { facts := [(servicePending, true), (fromIdle, true), (forFallback, false), (forEmergency, false), (hasEmergency, false), (highPriority, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (nbN1, false), (lastAttempt, true), (accessCategory 5, true)], deed := performs t3525Notice, done := true }
  broken := { facts := [(servicePending, true), (fromIdle, true), (forFallback, false), (forEmergency, false), (hasEmergency, false), (highPriority, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (nbN1, false), (lastAttempt, true), (accessCategory 5, true)], deed := performs t3525Notice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryNotice.watch : Watch expiryNotice where read := fun es => onlyAbout [performs t3525Notice] (ueSteps (expires t3517) .whole es)

/-- If it was initiated for anything else, the UE may, upon an upper layer request, attempt to select an E-UTRA cell connected to EPC or any other suitable cell of another RAT. -/
abbrev expiryMayLeave : Rule (Step (expires t3517)) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is servicePending ∧ x.is fromIdle ∧ x.isNot forFallback ∧ (x.is attemptsUsedUp ∨ x.is lastAttempt ∧ x.notExempt [forEmergency, hasEmergency, highPriority] [caseA, caseB, caseG, caseP] ∧ x.notExceptional) ∧ (∀ n ∈ [4, 5, 9], x.isNot (accessCategory n)) ∧ x.concerns [performs otherRatSelection]
  demands x := x.done = true
  respected := { facts := [(servicePending, true), (fromIdle, true), (forFallback, false), (forEmergency, false), (hasEmergency, false), (highPriority, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (nbN1, false), (lastAttempt, true), (accessCategory 4, false), (accessCategory 5, false), (accessCategory 9, false)], deed := performs otherRatSelection, done := true }
  broken := { facts := [(servicePending, true), (fromIdle, true), (forFallback, false), (forEmergency, false), (hasEmergency, false), (highPriority, false), (serviceFor caseA, false), (serviceFor caseB, false), (serviceFor caseG, false), (serviceFor caseP, false), (nbN1, false), (lastAttempt, true), (accessCategory 4, false), (accessCategory 5, false), (accessCategory 9, false)], deed := performs otherRatSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryMayLeave.watch : Watch expiryMayLeave where read := fun es => onlyAbout [performs otherRatSelection] (ueSteps (expires t3517) .whole es)

/-- When the access attempt of the service request is barred, the UE does not start the procedure. -/
abbrev barredNoService : Rule (Step serviceBarred) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot servicePending ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = false
  respected := { facts := [(servicePending, false)], deed := comesToSend anyServiceRequest, done := false }
  broken := { facts := [(servicePending, false)], deed := comesToSend anyServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredNoService.watch : Watch barredNoService where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps serviceBarred .whole es)

/-- When the access attempt is barred, before the request is sent or after, the UE stays in the current serving cell and applies the normal cell reselection process. -/
abbrev barredServiceStays : Rule (Step serviceBarred) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [performs staysInCell, performs cellReselection]
  demands x := x.done = true
  respected := { facts := [], deed := performs staysInCell, done := true }
  broken := { facts := [], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredServiceStays.watch : Watch barredServiceStays where read := fun es => onlyAbout [performs staysInCell, performs cellReselection] (ueSteps serviceBarred .whole es)

/-- The access barred indication does not trigger the selection of a different core network type. -/
abbrev barredServiceCore : Rule (Step serviceBarred) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot servicePending ∧ x.concerns [performs coreNetworkChange]
  demands x := x.done = false
  respected := { facts := [(servicePending, false)], deed := performs coreNetworkChange, done := false }
  broken := { facts := [(servicePending, false)], deed := performs coreNetworkChange, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredServiceCore.watch : Watch barredServiceCore where read := fun es => onlyAbout [performs coreNetworkChange] (ueSteps serviceBarred .whole es)

/-- If lower layers indicate that barring is applicable for all access categories but 0, or 0 and 2, and that of the access attempt is another one, while the request has been sent, the UE aborts the service request procedure and stops T3517. -/
abbrev barredOnceSent : Rule (Step serviceBarred) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ x.concerns [aborts serviceProcedure, stops t3517]
  demands x := x.done = true
  respected := { facts := [(servicePending, true)], deed := aborts serviceProcedure, done := true }
  broken := { facts := [(servicePending, true)], deed := aborts serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredOnceSent.watch : Watch barredOnceSent where read := fun es => onlyAbout [aborts serviceProcedure, stops t3517] (ueSteps serviceBarred .whole es)

/-- If the transmission of the request fails and the current TAI is not in the TAI list, the UE aborts the service request procedure to perform the registration procedure for mobility and periodic registration update. -/
abbrev failureElsewhereRegisters : Rule (Step serviceNotTransmitted) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot inTaiList ∧ x.concerns [aborts serviceProcedure, mobility (comesToSend registrationRequestName)]
  demands x := x.done = true
  respected := { facts := [(inTaiList, false)], deed := aborts serviceProcedure, done := true }
  broken := { facts := [(inTaiList, false)], deed := aborts serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureElsewhereRegisters.watch : Watch failureElsewhereRegisters where read := fun es => onlyAbout [aborts serviceProcedure, mobility (comesToSend registrationRequestName)] (ueSteps serviceNotTransmitted .whole es)

/-- If the transmission of the request fails and the current TAI is in the TAI list, the UE restarts the service request procedure, unless it was initiated for case o or p. -/
abbrev failureRestarts : Rule (Step serviceNotTransmitted) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is inTaiList ∧ x.isNot (serviceFor caseO) ∧ x.isNot (serviceFor caseP) ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = true
  respected := { facts := [(inTaiList, true), (serviceFor caseO, false), (serviceFor caseP, false)], deed := comesToSend anyServiceRequest, done := true }
  broken := { facts := [(inTaiList, true), (serviceFor caseO, false), (serviceFor caseP, false)], deed := comesToSend anyServiceRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureRestarts.watch : Watch failureRestarts where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps serviceNotTransmitted .whole es)

/-- For case o or p, the UE then aborts the procedure, enters the state 5GMM-REGISTERED, locally releases the N1 NAS signalling connection, stops T3517 and locally releases any resources allocated for the procedure. -/
abbrev failureEndsRelease : Rule (Step serviceNotTransmitted) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is inTaiList ∧ x.isFor [caseO, caseP] ∧ x.concerns [aborts serviceProcedure, enters registeredState, stops t3517, performs resourceRelease, performs n1Release]
  demands x := x.done = true
  respected := { facts := [(inTaiList, true), (serviceFor caseO, true)], deed := aborts serviceProcedure, done := true }
  broken := { facts := [(inTaiList, true), (serviceFor caseO, true)], deed := aborts serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureEndsRelease.watch : Watch failureEndsRelease where read := fun es => onlyAbout [aborts serviceProcedure, enters registeredState, stops t3517, performs resourceRelease, performs n1Release] (ueSteps serviceNotTransmitted .whole es)

/-- For case o or p, it does not restart the procedure. -/
abbrev failureNoRestart : Rule (Step serviceNotTransmitted) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isFor [caseO, caseP] ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = false
  respected := { facts := [(serviceFor caseO, true)], deed := comesToSend anyServiceRequest, done := false }
  broken := { facts := [(serviceFor caseO, true)], deed := comesToSend anyServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureNoRestart.watch : Watch failureNoRestart where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps serviceNotTransmitted .whole es)

/-- Upon a lower layer failure, the release of the N1 signalling connection or the suspension of the RRC connection before the procedure is completed or SERVICE REJECT is received, the UE aborts the service request procedure, stops T3517, locally releases any resources allocated for it and enters the state 5GMM-REGISTERED. -/
abbrev lossAborts : Rule (Step serviceLost) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [aborts serviceProcedure, enters registeredState, stops t3517, performs resourceRelease]
  demands x := x.done = true
  respected := { facts := [], deed := aborts serviceProcedure, done := true }
  broken := { facts := [], deed := aborts serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lossAborts.watch : Watch lossAborts where read := fun es => onlyAbout [aborts serviceProcedure, enters registeredState, stops t3517, performs resourceRelease] (ueSteps serviceLost .whole es)

/-- For case m, the UE may retry the service request procedure, at most 5 times. -/
abbrev lossMayRetry : Rule (Step serviceLost) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is (serviceFor caseM) ∧ x.isNot noRetryLeft ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseM, true), (noRetryLeft, false)], deed := comesToSend anyServiceRequest, done := true }
  broken := { facts := [(serviceFor caseM, true), (noRetryLeft, false)], deed := comesToSend anyServiceRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lossMayRetry.watch : Watch lossMayRetry where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps serviceLost .whole es)

/-- For case m, the UE does not retry after 5 re-attempts. -/
abbrev lossRetriesFive : Rule (Step serviceLost) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (serviceFor caseM) ∧ x.is noRetryLeft ∧ x.concerns [comesToSend anyServiceRequest]
  demands x := x.done = false
  respected := { facts := [(serviceFor caseM, true), (noRetryLeft, true)], deed := comesToSend anyServiceRequest, done := false }
  broken := { facts := [(serviceFor caseM, true), (noRetryLeft, true)], deed := comesToSend anyServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lossRetriesFive.watch : Watch lossRetriesFive where read := fun es => onlyAbout [comesToSend anyServiceRequest] (ueSteps serviceLost .whole es)

/-- When a registration procedure for mobility and periodic registration update is triggered, the UE aborts the service request procedure, stops T3517 if running, performs the registration procedure, and handles the Follow-on request indicator as 5.5.1.3.2 specifies. -/
abbrev updateOvertakes : Rule (Step updateTriggered) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ (x.otherThan (stops t3517) ∨ x.is (runs t3517)) ∧ x.concerns [aborts serviceProcedure, stops t3517, mobility (comesToSend registrationRequestName), performs followOnHandling]
  demands x := x.done = true
  respected := { facts := [(servicePending, true), (runs t3517, true)], deed := aborts serviceProcedure, done := true }
  broken := { facts := [(servicePending, true), (runs t3517, true)], deed := aborts serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateOvertakes.watch : Watch updateOvertakes where read := fun es => onlyAbout [aborts serviceProcedure, stops t3517, mobility (comesToSend registrationRequestName), performs followOnHandling] (ueSteps updateTriggered .whole es)

/-- If the UE is in the state 5GMM-SERVICE-REQUEST-INITIATED at switch off, the de-registration procedure is performed. -/
abbrev switchOffDuringService : Rule (Step toDeregister) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.reason = switchOff ∧ x.is servicePending ∧ x.concerns [comesToSend ueRequestName]
  demands x := x.done = true
  respected := { facts := [(servicePending, true)], reason := switchOff, deed := comesToSend ueRequestName, done := true }
  broken := { facts := [(servicePending, true)], reason := switchOff, deed := comesToSend ueRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def switchOffDuringService.watch : Watch switchOffDuringService where read := fun es => onlyAbout [comesToSend ueRequestName] (ueSteps toDeregister .whole es)

/-- The UE that receives a DEREGISTRATION REQUEST from the network in the state 5GMM-SERVICE-REQUEST-INITIATED progresses this message, whatever access it indicates. -/
abbrev deregistrationProgressed : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ x.concerns [continues networkDeregistration]
  demands x := x.done = true
  respected := { facts := [(servicePending, true)], deed := continues networkDeregistration, done := true }
  broken := { facts := [(servicePending, true)], deed := continues networkDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregistrationProgressed.watch : Watch deregistrationProgressed where read := fun es => onlyAbout [continues networkDeregistration] (ueSteps (gets networkRequestName) .whole es)

/-- If the UE receives a DEREGISTRATION REQUEST for the access over which the service request procedure is attempted, it aborts the service request procedure. -/
abbrev deregistrationOvertakes : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ (∃ a ∈ Access.all, x.is (over a) ∧ x.is (requestFor a)) ∧ x.concerns [aborts serviceProcedure]
  demands x := x.done = true
  respected := { facts := [(servicePending, true), (over .gpp, true), (requestFor .gpp, true)], deed := aborts serviceProcedure, done := true }
  broken := { facts := [(servicePending, true), (over .gpp, true), (requestFor .gpp, true)], deed := aborts serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregistrationOvertakes.watch : Watch deregistrationOvertakes where read := fun es => onlyAbout [aborts serviceProcedure] (ueSteps (gets networkRequestName) .whole es)

/-- If the DEREGISTRATION REQUEST does not indicate this access, the service request procedure is progressed too. -/
abbrev deregistrationElsewhere : Rule (Step (gets networkRequestName)) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ (∃ a ∈ Access.all, x.is (over a) ∧ x.isNot (requestFor a)) ∧ x.concerns [continues serviceProcedure]
  demands x := x.done = true
  respected := { facts := [(servicePending, true), (over .gpp, true), (requestFor .gpp, false)], deed := continues serviceProcedure, done := true }
  broken := { facts := [(servicePending, true), (over .gpp, true), (requestFor .gpp, false)], deed := continues serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregistrationElsewhere.watch : Watch deregistrationElsewhere where read := fun es => onlyAbout [continues serviceProcedure] (ueSteps (gets networkRequestName) .whole es)

/-- Upon SERVICE REJECT with a 5GMM cause that 5.6.1.5 does not treat, or one that it considers here as an abnormal case, the UE enters the state 5GMM-REGISTERED, aborts the service request procedure, stops T3517 and locally releases any resources allocated for it. -/
abbrev otherRejection : Rule (Step (rejectedService [])) where
  sources := [⟨"24.501", "5.6.1.7"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [aborts serviceProcedure, enters registeredState, stops t3517, performs resourceRelease]
  demands x := x.done = true
  respected := { facts := [], deed := aborts serviceProcedure, done := true }
  broken := { facts := [], deed := aborts serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherRejection.watch : Watch otherRejection where read := fun es => onlyAbout [aborts serviceProcedure, enters registeredState, stops t3517, performs resourceRelease] (ueSteps (rejectedService []) .whole es)

/-- When access for localized services in SNPN is disabled or the validity information of the selected SNPN is no longer met, if the request is not for emergency services, there is no PDU session for emergency services and the registered SNPN is one selected for localized services in SNPN, the UE resets the service request attempt counter, stops T3517, aborts the service request procedure and locally releases the NAS signalling connection, in order to perform SNPN selection. -/
abbrev localizedServicesEnd : Rule (Step localizedServicesOver) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ x.is localizedSnpn ∧ x.isNot forEmergency ∧ x.isNot (serviceFor caseH) ∧ x.isNot hasEmergency ∧ x.concerns [resets serviceCounter, stops t3517, aborts serviceProcedure, performs n1Release, performs snpnSelection]
  demands x := x.done = true
  respected := { facts := [(servicePending, true), (localizedSnpn, true), (forEmergency, false), (serviceFor caseH, false), (hasEmergency, false)], deed := resets serviceCounter, done := true }
  broken := { facts := [(servicePending, true), (localizedSnpn, true), (forEmergency, false), (serviceFor caseH, false), (hasEmergency, false)], deed := resets serviceCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localizedServicesEnd.watch : Watch localizedServicesEnd where read := fun es => onlyAbout [resets serviceCounter, stops t3517, aborts serviceProcedure, performs n1Release, performs snpnSelection] (ueSteps localizedServicesOver .whole es)

/-- The state that the UE then enters is 5GMM-REGISTERED.LIMITED-SERVICE or 5GMM-REGISTERED.PLMN-SEARCH. -/
abbrev localizedServicesState : Rule (Step localizedServicesOver) where
  sources := [⟨"24.501", "5.6.1.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ x.is localizedSnpn ∧ x.isNot forEmergency ∧ x.isNot (serviceFor caseH) ∧ x.isNot hasEmergency ∧ x.done = true ∧ x.deed.verb = (enters "").verb ∧ x.deed.value ≠ registeredState
  demands x := x.deed.value ∈ [registeredLimited, registeredPlmnSearch]
  respected := { facts := [(servicePending, true), (localizedSnpn, true), (forEmergency, false), (serviceFor caseH, false), (hasEmergency, false)], deed := enters registeredLimited, done := true }
  broken := { facts := [(servicePending, true), (localizedSnpn, true), (forEmergency, false), (serviceFor caseH, false), (hasEmergency, false)], deed := enters limitedService, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localizedServicesState.watch : Watch localizedServicesState where read := ueSteps localizedServicesOver

end FiveG.Nas
