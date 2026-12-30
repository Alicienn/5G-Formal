import FiveG.Nas.Session.EstablishmentVocabulary

/-! Which UE-requested PDU session establishments the UE starts, or does not start: emergency PDU sessions, handovers between accesses, MA PDU sessions, UAS (24.501 6.4.1.2). -/
namespace FiveG.Nas

def onlyEmergencyWhenRegisteredForItCases : List StepCase :=
  [([emergencyRegisteredHere], [forEmergencySession], [initiates establishmentProc, establishmentTransfer]),
   ([emergencyRegisteredOther, forEmergencySession], [forTransferTo3gpp, movesToNon3gpp], [initiates establishmentProc, establishmentTransfer])]

/-- Registered for emergency services over an access, the UE requests no non-emergency PDU session over it, and no emergency PDU session over the other access except to transfer the emergency PDU session there. -/
abbrev onlyEmergencyWhenRegisteredForIt : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase onlyEmergencyWhenRegisteredForItCases
  demands x := x.done = false
  respected := { facts := [(emergencyRegisteredHere, true), (forEmergencySession, false)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(emergencyRegisteredHere, true), (forEmergencySession, false)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyEmergencyWhenRegisteredForIt.watch : Watch onlyEmergencyWhenRegisteredForIt where read := fun es => onlyAbout (onlyEmergencyWhenRegisteredForItCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def checksCellBeforeEmergencyTransferCases : List StepCase :=
  [([forTransferTo3gpp, forEmergencySession], [], [checksEmergencyCell]),
   ([asksUntrustedTransfer, forEmergencySession, requestOver3gpp], [], [checksEmergencyCell])]

/-- Before transferring an emergency PDU session from non-3GPP access to 3GPP access, or a PDN connection for emergency bearer services from an untrusted non-3GPP access connected to the EPC to 3GPP access, the UE checks that the NR or E-UTRA cell of NG-RAN where it camps supports emergency services. -/
abbrev checksCellBeforeEmergencyTransfer : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase checksCellBeforeEmergencyTransferCases
  demands x := x.done = true
  respected := { facts := [(forTransferTo3gpp, true), (forEmergencySession, true)], deed := checksEmergencyCell, done := true }
  broken := { facts := [(forTransferTo3gpp, true), (forEmergencySession, true)], deed := checksEmergencyCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksCellBeforeEmergencyTransfer.watch : Watch checksCellBeforeEmergencyTransfer where read := fun es => onlyAbout (checksCellBeforeEmergencyTransferCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def noSecondEmergencySessionCases : List StepCase :=
  [([hasEmergencySession, newEmergency], [], [initiates establishmentProc])]

/-- A UE that has an emergency PDU session does not establish another one. -/
abbrev noSecondEmergencySession : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noSecondEmergencySessionCases
  demands x := x.done = false
  respected := { facts := [(hasEmergencySession, true), (newEmergency, true)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(hasEmergencySession, true), (newEmergency, true)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSecondEmergencySession.watch : Watch noSecondEmergencySession where read := fun es => onlyAbout (noSecondEmergencySessionCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def mayTransferEmergencyCases : List StepCase :=
  [([forEmergencySession, asksHandover], [newEmergency], [transfersEmergency]),
   ([forEmergencySession, asksEpsTransfer], [newEmergency], [transfersEmergency]),
   ([forEmergencySession, asksUntrustedTransfer], [newEmergency], [transfersEmergency])]

/-- It may still request the transfer of its emergency PDU session, or of a PDN connection for emergency services. -/
abbrev mayTransferEmergency : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayTransferEmergencyCases
  demands x := x.done = true
  respected := { facts := [(forEmergencySession, true), (asksHandover, true), (newEmergency, false)], deed := transfersEmergency, done := true }
  broken := { facts := [(forEmergencySession, true), (asksHandover, true), (newEmergency, false)], deed := transfersEmergency, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTransferEmergency.watch : Watch mayTransferEmergency where read := fun es => onlyAbout (mayTransferEmergencyCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def noHandoverOutsideAllowedSliceCases : List StepCase :=
  [([asksHandover, sliceNotAllowedForTarget], [forEmergencySession], [establishmentTransfer]),
   ([forTransferTo3gpp, sliceNotPartiallyAllowed], [forEmergencySession], [establishmentTransfer]),
   ([forTransferTo3gpp, outsideSliceTas], [forEmergencySession], [establishmentTransfer])]

/-- The UE does not ask the handover of a non-emergency PDU session between accesses when its S-NSSAI is not in the allowed NSSAI of the target access; nor, from non-3GPP access to 3GPP access, when it is not in the partially allowed NSSAI for 3GPP access, or is there but the current TAI is not in its list of TAs. -/
abbrev noHandoverOutsideAllowedSlice : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noHandoverOutsideAllowedSliceCases
  demands x := x.done = false
  respected := { facts := [(asksHandover, true), (sliceNotAllowedForTarget, true), (forEmergencySession, false)], deed := establishmentTransfer, done := false }
  broken := { facts := [(asksHandover, true), (sliceNotAllowedForTarget, true), (forEmergencySession, false)], deed := establishmentTransfer, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noHandoverOutsideAllowedSlice.watch : Watch noHandoverOutsideAllowedSlice where read := fun es => onlyAbout (noHandoverOutsideAllowedSliceCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def mayRequestMaSessionCases : List StepCase :=
  [([networkSupportsAtsss], [], [initiatesMaSession])]

/-- Registered to a network that supports ATSSS, the UE may request an MA PDU session. -/
abbrev mayRequestMaSession : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayRequestMaSessionCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsAtsss, true)], deed := initiatesMaSession, done := true }
  broken := { facts := [(networkSupportsAtsss, true)], deed := initiatesMaSession, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRequestMaSession.watch : Watch mayRequestMaSession where read := fun es => onlyAbout (mayRequestMaSessionCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def noMaWithoutAtsssCases : List StepCase :=
  [([], [networkSupportsAtsss], [initiatesMaSession]),
   ([hasMaOnOneAccess], [networkSupportsAtsss], [asksMaOtherAccess])]

/-- Registered to a network that does not support ATSSS, the UE requests no MA PDU session, and does not try to establish user-plane resources of its MA PDU session over this network. -/
abbrev noMaWithoutAtsss : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noMaWithoutAtsssCases
  demands x := x.done = false
  respected := { facts := [(networkSupportsAtsss, false)], deed := initiatesMaSession, done := false }
  broken := { facts := [(networkSupportsAtsss, false)], deed := initiatesMaSession, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMaWithoutAtsss.watch : Watch noMaWithoutAtsss where read := fun es => onlyAbout (noMaWithoutAtsssCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def mayAddOtherAccessCases : List StepCase :=
  [([networkSupportsAtsss, hasMaOnOneAccess, maSliceAllowedOther], [], [asksMaOtherAccess])]

/-- Registered to a network that supports ATSSS, with an MA PDU session over one access whose S-NSSAI is in the allowed NSSAI of the other access, the UE may establish user-plane resources of the MA PDU session over the other access, as 23.502 4.22 says. -/
abbrev mayAddOtherAccess : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAddOtherAccessCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsAtsss, true), (hasMaOnOneAccess, true), (maSliceAllowedOther, true)], deed := asksMaOtherAccess, done := true }
  broken := { facts := [(networkSupportsAtsss, true), (hasMaOnOneAccess, true), (maSliceAllowedOther, true)], deed := asksMaOtherAccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAddOtherAccess.watch : Watch mayAddOtherAccess where read := fun es => onlyAbout (mayAddOtherAccessCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def noRequestWhileSlaOngoingCases : List StepCase :=
  [([supportsUas, sameAsOngoingSla], [], [initiates establishmentProc, establishmentTransfer])]

/-- A UE supporting UAS services requests no PDU session for the DNN and S-NSSAI, or their absence, of a service-level authentication and authorization it asked for that is ongoing. -/
abbrev noRequestWhileSlaOngoing : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRequestWhileSlaOngoingCases
  demands x := x.done = false
  respected := { facts := [(supportsUas, true), (sameAsOngoingSla, true)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(supportsUas, true), (sameAsOngoingSla, true)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRequestWhileSlaOngoing.watch : Watch noRequestWhileSlaOngoing where read := fun es => onlyAbout (noRequestWhileSlaOngoingCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

end FiveG.Nas
