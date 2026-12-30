import FiveG.Nas.Session.EstablishmentVocabulary

/-! Abnormal cases of the UE-requested PDU session establishment in the UE: expiry of T3580, request not forwarded, collisions with other procedures, an accept over the other access that does not match (24.501 6.4.1.6). -/
namespace FiveG.Nas

/-- Differs: FiveG.Nas.mayActOnEmergencyRejectCases, the same cases for a rule of another cause. -/
def mayActOnEmergencyExpiryCases : List StepCase :=
  [([emergencyRequest], [], [tellsUpper "failure of the procedure"]),
   ([emergencyRequest], [], [reRegistersForEmergency])]

/-- At the expiry of T3580 for a request of type initial emergency request or existing emergency PDU session, the UE may tell upper layers that the procedure failed, or de-register locally if it is not yet and attempt an initial registration for emergency services. -/
abbrev mayActOnEmergencyExpiry : Rule (Step t3580Expires) where
  sources := [⟨"24.501", "6.4.1.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayActOnEmergencyExpiryCases
  demands x := x.done = true
  respected := { facts := [(emergencyRequest, true)], deed := tellsUpper "failure of the procedure", done := true }
  broken := { facts := [(emergencyRequest, true)], deed := tellsUpper "failure of the procedure", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayActOnEmergencyExpiry.watch : Watch mayActOnEmergencyExpiry where read := fun es => onlyAbout (mayActOnEmergencyExpiryCases.flatMap (·.2.2)) (ueSteps t3580Expires .whole es)

def retransmitsAtExpiryCases : List StepCase :=
  [([], [emergencyRequest, fifthT3580], [retransmitsRequest, starts t3580])]

/-- For another request, at each of the first four expiries the UE sends the request again with the PDU session information first sent with it and starts T3580 again. -/
abbrev retransmitsAtExpiry : Rule (Step t3580Expires) where
  sources := [⟨"24.501", "6.4.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase retransmitsAtExpiryCases
  demands x := x.done = true
  respected := { facts := [(emergencyRequest, false), (fifthT3580, false)], deed := retransmitsRequest, done := true }
  broken := { facts := [(emergencyRequest, false), (fifthT3580, false)], deed := retransmitsRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retransmitsAtExpiry.watch : Watch retransmitsAtExpiry where read := fun es => onlyAbout (retransmitsAtExpiryCases.flatMap (·.2.2)) (ueSteps t3580Expires .whole es)

def abortsAtFifthExpiryCases : List StepCase :=
  [([fifthT3580], [emergencyRequest], [abortsEstablishment, releasesPtiValue, setsTransactionState transactionInactive])]

/-- At the fifth expiry it aborts the procedure, releases the PTI allocated and enters PROCEDURE TRANSACTION INACTIVE. -/
abbrev abortsAtFifthExpiry : Rule (Step t3580Expires) where
  sources := [⟨"24.501", "6.4.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase abortsAtFifthExpiryCases
  demands x := x.done = true
  respected := { facts := [(fifthT3580, true), (emergencyRequest, false)], deed := abortsEstablishment, done := true }
  broken := { facts := [(fifthT3580, true), (emergencyRequest, false)], deed := abortsEstablishment, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsAtFifthExpiry.watch : Watch abortsAtFifthExpiry where read := fun es => onlyAbout (abortsAtFifthExpiryCases.flatMap (·.2.2)) (ueSteps t3580Expires .whole es)

def keepsSourceAccessAtExpiryCases : List StepCase :=
  [([emergencyRequest, asksHandover], [], [keepsSourceAccess]),
   ([asksHandover, fifthT3580], [emergencyRequest], [keepsSourceAccess])]

/-- For a handover of an existing PDU session between 3GPP access and non-3GPP access, the PDU session stays associated with the source access type: for an emergency PDU session at the expiry, for another at the fifth expiry. -/
abbrev keepsSourceAccessAtExpiry : Rule (Step t3580Expires) where
  sources := [⟨"24.501", "6.4.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsSourceAccessAtExpiryCases
  demands x := x.done = true
  respected := { facts := [(emergencyRequest, true), (asksHandover, true)], deed := keepsSourceAccess, done := true }
  broken := { facts := [(emergencyRequest, true), (asksHandover, true)], deed := keepsSourceAccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsSourceAccessAtExpiry.watch : Watch keepsSourceAccessAtExpiry where read := fun es => onlyAbout (keepsSourceAccessAtExpiryCases.flatMap (·.2.2)) (ueSteps t3580Expires .whole es)

def abortsWhenNotForwardedCases : List StepCase :=
  [([notForwardedFor routingFailure], [], [stops t3580, abortsEstablishment]),
   ([notForwardedFor areaRestriction], [], [stops t3580, abortsEstablishment]),
   ([notForwardedFor locationRefusal], [], [stops t3580, abortsEstablishment]),
   ([notForwardedFor uasRefusal], [], [stops t3580, abortsEstablishment]),
   ([notForwardedFor maxSessions], [], [stops t3580, abortsEstablishment]),
   ([notForwardedFor unexpectedCause], [], [stops t3580, abortsEstablishment]),
   ([notForwardedFor routingFailure, asksHandover], [], [keepsSourceAccess]),
   ([notForwardedFor areaRestriction, asksHandover], [], [keepsSourceAccess])]

/-- Told that the request was not forwarded because of a routing failure, service area restrictions, a satellite access not allowed at the UE location, UAS services not allowed, the maximum number of PDU sessions of the PLMN, or an unexpected cause, the UE stops T3580 and aborts the procedure; for a handover between accesses after a routing failure or service area restrictions, the PDU session stays associated with the source access type. -/
abbrev abortsWhenNotForwarded : Rule (Step establishmentNotForwarded) where
  sources := [⟨"24.501", "6.4.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase abortsWhenNotForwardedCases
  demands x := x.done = true
  respected := { facts := [(notForwardedFor routingFailure, true)], deed := stops t3580, done := true }
  broken := { facts := [(notForwardedFor routingFailure, true)], deed := stops t3580, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortsWhenNotForwarded.watch : Watch abortsWhenNotForwarded where read := fun es => onlyAbout (abortsWhenNotForwardedCases.flatMap (·.2.2)) (ueSteps establishmentNotForwarded .whole es)

def noEstablishmentAfterUasRefusalCases : List StepCase :=
  [([uasRefusedUntilDeregistered], [], [initiates establishmentProc])]

/-- Told that a request was not forwarded because it may not request UAS services, the UE starts no PDU session establishment until it is deregistered from the PLMN. -/
abbrev noEstablishmentAfterUasRefusal : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noEstablishmentAfterUasRefusalCases
  demands x := x.done = false
  respected := { facts := [(uasRefusedUntilDeregistered, true)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(uasRefusedUntilDeregistered, true)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEstablishmentAfterUasRefusal.watch : Watch noEstablishmentAfterUasRefusal where read := fun es => onlyAbout (noEstablishmentAfterUasRefusalCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def releaseDuringEstablishmentCases : List StepCase :=
  [([smMessageIs releaseCommandName, establishingIt, forMaOtherAccess], [withIe accessTypeIe, asksHandover], [proceedsWithRelease, abortsEstablishment, stops t3580, releasesPtiValue, setsTransactionState transactionInactive]),
   ([smMessageIs releaseCommandName, establishingIt, forMaOtherAccess, accessTypeFirst], [asksHandover], [proceedsWithRelease, abortsEstablishment, stops t3580, releasesPtiValue, setsTransactionState transactionInactive]),
   ([smMessageIs releaseCommandName, establishingIt, asksHandover], [], [abortsEstablishment, proceedsWithRelease]),
   ([smMessageIs releaseCommandName, establishingIt], [forMaOtherAccess, asksHandover], [ignores "PDU SESSION RELEASE COMMAND", goesOnWithEstablishment]),
   ([smMessageIs releaseCommandName, establishingIt, forMaOtherAccess, withIe accessTypeIe], [accessTypeFirst, asksHandover], [ignores "PDU SESSION RELEASE COMMAND", goesOnWithEstablishment])]

/-- A PDU SESSION RELEASE COMMAND for the PDU session of the request under way: for user-plane resources on the second access of an MA PDU session, without Access type IE or with one naming the first access, the UE carries on the release, aborts the establishment, stops T3580, releases the PTI and enters PROCEDURE TRANSACTION INACTIVE; for a handover between accesses, it aborts the establishment and carries on the release; otherwise it ignores the command and carries on the establishment. -/
abbrev releaseDuringEstablishment : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.4.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releaseDuringEstablishmentCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs releaseCommandName, true), (establishingIt, true), (forMaOtherAccess, true), (withIe accessTypeIe, false), (asksHandover, false)], deed := proceedsWithRelease, done := true }
  broken := { facts := [(smMessageIs releaseCommandName, true), (establishingIt, true), (forMaOtherAccess, true), (withIe accessTypeIe, false), (asksHandover, false)], deed := proceedsWithRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releaseDuringEstablishment.watch : Watch releaseDuringEstablishment where read := fun es => onlyAbout (releaseDuringEstablishmentCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def modificationDuringEstablishmentCases : List StepCase :=
  [([smMessageIs modificationCommandName, establishingIt, forMaOtherAccess], [asksHandover], [goesOnWithEstablishment, proceedsWithModification]),
   ([smMessageIs modificationCommandName, establishingIt, asksHandover], [], [goesOnWithEstablishment, abortsNetworkModification])]

/-- A PDU SESSION MODIFICATION COMMAND for the PDU session of the request under way: for user-plane resources on the second access of an MA PDU session, the UE carries on both procedures; for a handover between accesses, it carries on the establishment and aborts the modification. -/
abbrev modificationDuringEstablishment : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.4.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase modificationDuringEstablishmentCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (establishingIt, true), (forMaOtherAccess, true), (asksHandover, false)], deed := goesOnWithEstablishment, done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (establishingIt, true), (forMaOtherAccess, true), (asksHandover, false)], deed := goesOnWithEstablishment, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modificationDuringEstablishment.watch : Watch modificationDuringEstablishment where read := fun es => onlyAbout (modificationDuringEstablishmentCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def releasesOnMismatchOverOtherAccessCases : List StepCase :=
  [([overOtherAccessOfMa, differsFromStored], [estPdnAsResource], [releasesLocally, registersOverBothWithStatus]),
   ([maSession, estPdnAsResource, acceptOverNon3gpp, differsFromMapped], [], [releasesLocally, registersOverNon3gppWithStatus, updatesTrackingAreaWithStatus])]

/-- For an MA PDU session established on one access, an accept over the other access whose selected PDU session type, selected SSC mode, 5GSM cause, PDU address, S-NSSAI or DNN differs from what is stored makes the UE release it locally and register for mobility and periodic registration update with the PDU session status IE over both accesses; for one with a PDN connection as user-plane resource, an accept over non-3GPP access that differs from the mapped values stored makes it release it locally, register so over non-3GPP access, and perform the tracking area updating of 24.301 5.5.3.2.2 with the EPS bearer context status IE. -/
abbrev releasesOnMismatchOverOtherAccess : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesOnMismatchOverOtherAccessCases
  demands x := x.done = true
  respected := { facts := [(overOtherAccessOfMa, true), (differsFromStored, true), (estPdnAsResource, false)], deed := releasesLocally, done := true }
  broken := { facts := [(overOtherAccessOfMa, true), (differsFromStored, true), (estPdnAsResource, false)], deed := releasesLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesOnMismatchOverOtherAccess.watch : Watch releasesOnMismatchOverOtherAccess where read := fun es => onlyAbout (releasesOnMismatchOverOtherAccessCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def handsOverAfterNotificationCases : List StepCase :=
  [([asksHandover, forTransferTo3gpp], [], [abortsEstablishment, stops t3580, handsOverByServiceRequest])]

/-- A NOTIFICATION with access type non-3GPP during a request that hands over a PDU session from non-3GPP access to 3GPP access makes the UE abort the procedure, stop T3580 and hand over the existing PDU sessions by the service request procedure. -/
abbrev handsOverAfterNotification : Rule (Step notifiedNon3gpp) where
  sources := [⟨"24.501", "6.4.1.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase handsOverAfterNotificationCases
  demands x := x.done = true
  respected := { facts := [(asksHandover, true), (forTransferTo3gpp, true)], deed := abortsEstablishment, done := true }
  broken := { facts := [(asksHandover, true), (forTransferTo3gpp, true)], deed := abortsEstablishment, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handsOverAfterNotification.watch : Watch handsOverAfterNotification where read := fun es => onlyAbout (handsOverAfterNotificationCases.flatMap (·.2.2)) (ueSteps notifiedNon3gpp .whole es)

def mayRetransmitAfterCutCases : List StepCase :=
  [([establishmentOverExisting], [lastSendAfterT3580, smAfterRequest], [resendsSm establishmentRequestName, stops t3580, starts t3580])]

/-- When the N1 NAS signalling connection is released, a request that went first over an existing connection, whose last sending was not due to an expiry of T3580, and after which no 5GSM message about the PDU session came, may be sent again at once, T3580 being stopped and started again. -/
abbrev mayRetransmitAfterCut : Rule (Step establishmentCut) where
  sources := [⟨"24.501", "6.4.1.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayRetransmitAfterCutCases
  demands x := x.done = true
  respected := { facts := [(establishmentOverExisting, true), (lastSendAfterT3580, false), (smAfterRequest, false)], deed := resendsSm establishmentRequestName, done := true }
  broken := { facts := [(establishmentOverExisting, true), (lastSendAfterT3580, false), (smAfterRequest, false)], deed := resendsSm establishmentRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRetransmitAfterCut.watch : Watch mayRetransmitAfterCut where read := fun es => onlyAbout (mayRetransmitAfterCutCases.flatMap (·.2.2)) (ueSteps establishmentCut .whole es)

end FiveG.Nas
