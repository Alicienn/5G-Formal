import FiveG.Nas.Session.Vocabulary

/-! The overview of 5GS session management, its states, PTI handling, PDU session types and management, the coordination with SM and with the ePDG (24.501 6.1.1 to 6.1.3, 6.1.4A, 6.1.5, 6.2.1 to 6.2.3). -/
namespace FiveG.Nas

def smOnlyWithMmContextCases : List StepCase :=
  [([], [hasMmContext], [startsSm])]

/-- A 5GSM procedure is not performed while there is no 5GMM context with the AMF, or while the AMF has not started the secure exchange of NAS messages. -/
abbrev smOnlyWithMmContext : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase smOnlyWithMmContextCases
  demands x := x.done = false
  respected := { facts := [(hasMmContext, false)], deed := startsSm, done := false }
  broken := { facts := [(hasMmContext, false)], deed := startsSm, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smOnlyWithMmContext.watch : Watch smOnlyWithMmContext where read := fun es => onlyAbout (smOnlyWithMmContextCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def smContextFirstCases : List StepCase :=
  [([], [hasMmContextOnly], [performsMmFirst])]

/-- Without a 5GMM context, the 5GMM sublayer first establishes one with the procedures of clause 5. -/
abbrev smContextFirst : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase smContextFirstCases
  demands x := x.done = true
  respected := { facts := [(hasMmContextOnly, false)], deed := performsMmFirst, done := true }
  broken := { facts := [(hasMmContextOnly, false)], deed := performsMmFirst, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smContextFirst.watch : Watch smContextFirst where read := fun es => onlyAbout (smContextFirstCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def mayEstablishSeveralCases : List StepCase :=
  [([hasSession], [], [initiates establishmentProc])]

/-- A UE with a PDU session may establish others, to the same data network or to other ones, over 3GPP access and non-3GPP access at once. -/
abbrev mayEstablishSeveral : Rule (Step establishesAnother) where
  sources := [⟨"24.501", "6.2.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayEstablishSeveralCases
  demands x := x.done = true
  respected := { facts := [(hasSession, true)], deed := initiates establishmentProc, done := true }
  broken := { facts := [(hasSession, true)], deed := initiates establishmentProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayEstablishSeveral.watch : Watch mayEstablishSeveral where read := fun es => onlyAbout (mayEstablishSeveralCases.flatMap (·.2.2)) (ueSteps establishesAnother .whole es)

def answersTransactionByProcedureCases : List StepCase :=
  [([], [], [answersByNetworkProcedure])]

/-- A successful modification or release that the UE requested makes the network run its own modification or release procedure for the PDU session. -/
abbrev answersTransactionByProcedure : Rule (Step acceptsTransaction) where
  sources := [⟨"24.501", "6.1.2"⟩, ⟨"24.501", "6.4.2.3"⟩, ⟨"24.501", "6.4.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase answersTransactionByProcedureCases
  demands x := x.done = true
  respected := { facts := [], deed := answersByNetworkProcedure, done := true }
  broken := { facts := [], deed := answersByNetworkProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersTransactionByProcedure.watch : Watch answersTransactionByProcedure where read := fun es => onlyAbout (answersTransactionByProcedureCases.flatMap (·.2.2)) (networkSteps acceptsTransaction .whole es)

def procedureEndsTransactionCases : List StepCase :=
  [([transactionIn transactionPending], [], [completesTransaction])]

/-- The UE takes the start of the procedure of the network about the PDU session as the end of its own transaction related procedure. -/
abbrev procedureEndsTransaction : Rule (Step getsSessionProcedure) where
  sources := [⟨"24.501", "6.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase procedureEndsTransactionCases
  demands x := x.done = true
  respected := { facts := [(transactionIn transactionPending, true)], deed := completesTransaction, done := true }
  broken := { facts := [(transactionIn transactionPending, true)], deed := completesTransaction, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def procedureEndsTransaction.watch : Watch procedureEndsTransaction where read := fun es => onlyAbout (procedureEndsTransactionCases.flatMap (·.2.2)) (ueSteps getsSessionProcedure .whole es)

def pendingAfterEstablishmentRequestCases : List StepCase :=
  [([], [], [setsSessionState stateActivePending])]

/-- Once the UE has started a PDU session establishment and waits for the answer, the PDU session is in PDU SESSION ACTIVE PENDING. -/
abbrev pendingAfterEstablishmentRequest : Rule (Step (initiates establishmentProc)) where
  sources := [⟨"24.501", "6.1.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase pendingAfterEstablishmentRequestCases
  demands x := x.done = true
  respected := { facts := [], deed := setsSessionState stateActivePending, done := true }
  broken := { facts := [], deed := setsSessionState stateActivePending, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingAfterEstablishmentRequest.watch : Watch pendingAfterEstablishmentRequest where read := fun es => onlyAbout (pendingAfterEstablishmentRequestCases.flatMap (·.2.2)) (ueSteps (initiates establishmentProc) .whole es)

def pendingAfterReleaseRequestCases : List StepCase :=
  [([], [], [setsSessionState stateInactivePending])]

/-- Once the UE has started a PDU session release and waits for the answer, the PDU session is in PDU SESSION INACTIVE PENDING. -/
abbrev pendingAfterReleaseRequest : Rule (Step (initiates ueReleaseProc)) where
  sources := [⟨"24.501", "6.1.3.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase pendingAfterReleaseRequestCases
  demands x := x.done = true
  respected := { facts := [], deed := setsSessionState stateInactivePending, done := true }
  broken := { facts := [], deed := setsSessionState stateInactivePending, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingAfterReleaseRequest.watch : Watch pendingAfterReleaseRequest where read := fun es => onlyAbout (pendingAfterReleaseRequestCases.flatMap (·.2.2)) (ueSteps (initiates ueReleaseProc) .whole es)

def pendingAfterModificationRequestCases : List StepCase :=
  [([], [], [setsSessionState stateModificationPending])]

/-- Once the UE has started a PDU session modification and waits for the answer, the PDU session is in PDU SESSION MODIFICATION PENDING. -/
abbrev pendingAfterModificationRequest : Rule (Step (initiates ueModificationProc)) where
  sources := [⟨"24.501", "6.1.3.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase pendingAfterModificationRequestCases
  demands x := x.done = true
  respected := { facts := [], deed := setsSessionState stateModificationPending, done := true }
  broken := { facts := [], deed := setsSessionState stateModificationPending, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingAfterModificationRequest.watch : Watch pendingAfterModificationRequest where read := fun es => onlyAbout (pendingAfterModificationRequestCases.flatMap (·.2.2)) (ueSteps (initiates ueModificationProc) .whole es)

/-- Once the network has started a PDU session release and waits for the answer of the UE, the PDU session is in PDU SESSION INACTIVE PENDING there. -/
abbrev pendingAfterReleaseCommand : Rule (Step (initiates nwReleaseProc)) where
  sources := [⟨"24.501", "6.1.3.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase pendingAfterReleaseRequestCases
  demands x := x.done = true
  respected := { facts := [], deed := setsSessionState stateInactivePending, done := true }
  broken := { facts := [], deed := setsSessionState stateInactivePending, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingAfterReleaseCommand.watch : Watch pendingAfterReleaseCommand where read := fun es => onlyAbout (pendingAfterReleaseRequestCases.flatMap (·.2.2)) (networkSteps (initiates nwReleaseProc) .whole es)

/-- Once the network has started a PDU session modification and waits for the answer of the UE, the PDU session is in PDU SESSION MODIFICATION PENDING there. -/
abbrev pendingAfterModificationCommand : Rule (Step (initiates nwModificationProc)) where
  sources := [⟨"24.501", "6.1.3.3.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase pendingAfterModificationRequestCases
  demands x := x.done = true
  respected := { facts := [], deed := setsSessionState stateModificationPending, done := true }
  broken := { facts := [], deed := setsSessionState stateModificationPending, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingAfterModificationCommand.watch : Watch pendingAfterModificationCommand where read := fun es => onlyAbout (pendingAfterModificationRequestCases.flatMap (·.2.2)) (networkSteps (initiates nwModificationProc) .whole es)

def pendingTransactionCases : List StepCase :=
  [([], [], [setsTransactionState transactionPending])]

/-- A node that has started a procedure transaction towards the other is in PROCEDURE TRANSACTION PENDING. -/
abbrev pendingTransaction : Rule (Step startsTransactionProc) where
  sources := [⟨"24.501", "6.1.3.2.8"⟩, ⟨"24.501", "6.1.3.3.7"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase pendingTransactionCases
  demands x := x.done = true
  respected := { facts := [], deed := setsTransactionState transactionPending, done := true }
  broken := { facts := [], deed := setsTransactionState transactionPending, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingTransaction.watch : Watch pendingTransaction where read := fun es => onlyAbout (pendingTransactionCases.flatMap (·.2.2)) (ueSteps startsTransactionProc .whole es ++ networkSteps startsTransactionProc .whole es)

def validPtiInFirstMessageCases : List StepCase :=
  [([smKind startsTransaction], [], [setsSm ptiField ptiValid])]

/-- The request or command that starts a transaction related procedure has a valid PTI in its header. -/
abbrev validPtiInFirstMessage : Rule (Step sendsSm) where
  sources := [⟨"24.501", "6.2.1"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase validPtiInFirstMessageCases
  demands x := x.done = true
  respected := { facts := [(smKind startsTransaction, true)], deed := setsSm ptiField ptiValid, done := true }
  broken := { facts := [(smKind startsTransaction, true)], deed := setsSm ptiField ptiValid, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validPtiInFirstMessage.watch : Watch validPtiInFirstMessage where read := fun es => onlyAbout (validPtiInFirstMessageCases.flatMap (·.2.2)) (ueSteps sendsSm .whole es ++ networkSteps sendsSm .whole es)

def ptiOfTheRequestCases : List StepCase :=
  [([smKind answersReceived], [], [setsSm ptiField ptiReceived]),
   ([smKind commandForRequest], [], [setsSm ptiField ptiReceived])]

/-- A response to a request or command, and a command sent because of a request, have the PTI of the message received. -/
abbrev ptiOfTheRequest : Rule (Step sendsSm) where
  sources := [⟨"24.501", "6.2.1"⟩, ⟨"24.501", "6.3.2.2"⟩, ⟨"24.501", "6.3.3.2"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase ptiOfTheRequestCases
  demands x := x.done = true
  respected := { facts := [(smKind answersReceived, true)], deed := setsSm ptiField ptiReceived, done := true }
  broken := { facts := [(smKind answersReceived, true)], deed := setsSm ptiField ptiReceived, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ptiOfTheRequest.watch : Watch ptiOfTheRequest where read := fun es => onlyAbout (ptiOfTheRequestCases.flatMap (·.2.2)) (ueSteps sendsSm .whole es ++ networkSteps sendsSm .whole es)

def noPtiForCommandAloneCases : List StepCase :=
  [([smKind commandAlone], [], [setsSm ptiField ptiUnassigned])]

/-- A command that answers no request has the PTI value saying that no procedure transaction identity is assigned. -/
abbrev noPtiForCommandAlone : Rule (Step sendsSm) where
  sources := [⟨"24.501", "6.2.1"⟩, ⟨"24.501", "6.3.1.2.1"⟩, ⟨"24.501", "6.3.1.3.1"⟩, ⟨"24.501", "6.3.1A.2"⟩, ⟨"24.501", "6.3.2.2"⟩, ⟨"24.501", "6.3.3.2"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase noPtiForCommandAloneCases
  demands x := x.done = true
  respected := { facts := [(smKind commandAlone, true)], deed := setsSm ptiField ptiUnassigned, done := true }
  broken := { facts := [(smKind commandAlone, true)], deed := setsSm ptiField ptiUnassigned, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPtiForCommandAlone.watch : Watch noPtiForCommandAlone where read := fun es => onlyAbout (noPtiForCommandAloneCases.flatMap (·.2.2)) (ueSteps sendsSm .whole es ++ networkSteps sendsSm .whole es)

def noAddressForEthernetCases : List StepCase :=
  [([sessionType "Ethernet"], [], [allocatesIpAddress])]

/-- The 5GCN allocates the UE neither a MAC address nor an IP address for an Ethernet PDU session. -/
abbrev noAddressForEthernet : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noAddressForEthernetCases
  demands x := x.done = false
  respected := { facts := [(sessionType "Ethernet", true)], deed := allocatesIpAddress, done := false }
  broken := { facts := [(sessionType "Ethernet", true)], deed := allocatesIpAddress, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAddressForEthernet.watch : Watch noAddressForEthernet where read := fun es => onlyAbout (noAddressForEthernetCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def mayKeepOtherAccessSessionCases : List StepCase :=
  [([otherAccessSession], [], [keepsOtherAccessSession])]

/-- The UE that registers, or establishes a PDU session, over one access need not release for that reason its PDU sessions of the other access. -/
abbrev mayKeepOtherAccessSession : Rule (Step startsOnCurrentAccess) where
  sources := [⟨"24.501", "6.2.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayKeepOtherAccessSessionCases
  demands x := x.done = true
  respected := { facts := [(otherAccessSession, true)], deed := keepsOtherAccessSession, done := true }
  broken := { facts := [(otherAccessSession, true)], deed := keepsOtherAccessSession, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayKeepOtherAccessSession.watch : Watch mayKeepOtherAccessSession where read := fun es => onlyAbout (mayKeepOtherAccessSessionCases.flatMap (·.2.2)) (ueSteps startsOnCurrentAccess .whole es)

def srvccReleasesSessionsCases : List StepCase :=
  [([], [], [releases])]

/-- After a 5G-SRVCC handover to UTRAN, the UE and the network release locally every PDU session of the UE. -/
abbrev srvccReleasesSessions : Rule (Step srvccToUtran .session) where
  sources := [⟨"24.501", "6.1.4A"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase srvccReleasesSessionsCases
  demands x := x.done = true
  respected := { facts := [], deed := releases, done := true }
  broken := { facts := [], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srvccReleasesSessions.watch : Watch srvccReleasesSessions where read := fun es => onlyAbout (srvccReleasesSessionsCases.flatMap (·.2.2)) (ueSteps srvccToUtran .session es ++ networkSteps srvccToUtran .session es)

def srvccLeavesMulticastCases : List StepCase :=
  [([inMulticast], [], [leavesMulticast])]

/-- Then for a PDU session with multicast MBS sessions, the UE leaves them locally and the network takes the UE as removed from them. -/
abbrev srvccLeavesMulticast : Rule (Step srvccToUtran .session) where
  sources := [⟨"24.501", "6.1.4A"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase srvccLeavesMulticastCases
  demands x := x.done = true
  respected := { facts := [(inMulticast, true)], deed := leavesMulticast, done := true }
  broken := { facts := [(inMulticast, true)], deed := leavesMulticast, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srvccLeavesMulticast.watch : Watch srvccLeavesMulticast where read := fun es => onlyAbout (srvccLeavesMulticastCases.flatMap (·.2.2)) (ueSteps srvccToUtran .session es ++ networkSteps srvccToUtran .session es)

def epdgConnectionGetsIdCases : List StepCase :=
  [([], [], [allocatesId, indicatesIdInIke])]

/-- For a new PDN connection via an ePDG connected to EPC, the UE allocates a PDU session identity and gives it in the N1_MODE_CAPABILITY Notify payload of IKE_AUTH, so that the connection can later move to N1 mode. -/
abbrev epdgConnectionGetsId : Rule (Step connectsViaEpdg) where
  sources := [⟨"24.501", "6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase epdgConnectionGetsIdCases
  demands x := x.done = true
  respected := { facts := [], deed := allocatesId, done := true }
  broken := { facts := [], deed := allocatesId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epdgConnectionGetsId.watch : Watch epdgConnectionGetsId where read := fun es => onlyAbout (epdgConnectionGetsIdCases.flatMap (·.2.2)) (ueSteps connectsViaEpdg .whole es)

def epdgConnectionGetsSliceCases : List StepCase :=
  [([], [], [givesSliceInIke])]

/-- The network gives the UE an S-NSSAI in the N1_MODE_INFORMATION Notify payload of the IKE_AUTH response. -/
abbrev epdgConnectionGetsSlice : Rule (Step connectsViaEpdg) where
  sources := [⟨"24.501", "6.1.5"⟩]
  strength := .must
  actors := ["ePDG"]
  applies x := x.inCase epdgConnectionGetsSliceCases
  demands x := x.done = true
  respected := { facts := [], deed := givesSliceInIke, done := true }
  broken := { facts := [], deed := givesSliceInIke, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epdgConnectionGetsSlice.watch : Watch epdgConnectionGetsSlice where read := fun es => onlyAbout (epdgConnectionGetsSliceCases.flatMap (·.2.2)) (networkSteps connectsViaEpdg .whole es)

def epdgChoicesAtN1Cases : List StepCase :=
  [([viaEpdg, keepingEpdgSupported], [], [keepsViaEpdg]),
   ([viaEpdg], [], [initiates tunnelDisconnectionProc]),
   ([viaEpdg, idAllocated], [sliceNotAllowedOn3gpp], [initiates establishmentProc])]

/-- At a change to N1 mode over 3GPP access, for a PDN connection via the ePDG, the UE may keep it there if it can, release it with the tunnel disconnection of 24.302, or try to move it to N1 mode with a PDU session establishment, if it gave it a PDU session identity. -/
abbrev epdgChoicesAtN1 : Rule (Step (changesToN1.over .gpp)) where
  sources := [⟨"24.501", "6.1.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase epdgChoicesAtN1Cases
  demands x := x.done = true
  respected := { facts := [(viaEpdg, true), (keepingEpdgSupported, true)], deed := keepsViaEpdg, done := true }
  broken := { facts := [(viaEpdg, true), (keepingEpdgSupported, true)], deed := keepsViaEpdg, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epdgChoicesAtN1.watch : Watch epdgChoicesAtN1 where read := fun es => onlyAbout (epdgChoicesAtN1Cases.flatMap (·.2.2)) (ueSteps (changesToN1.over .gpp) .whole es)

def noEpdgKeepingUnsupportedCases : List StepCase :=
  [([viaEpdg], [keepingEpdgSupported], [keepsViaEpdg])]

/-- A UE that cannot keep the PDN connection via the ePDG does not keep it there. -/
abbrev noEpdgKeepingUnsupported : Rule (Step (changesToN1.over .gpp)) where
  sources := [⟨"24.501", "6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noEpdgKeepingUnsupportedCases
  demands x := x.done = false
  respected := { facts := [(viaEpdg, true), (keepingEpdgSupported, false)], deed := keepsViaEpdg, done := false }
  broken := { facts := [(viaEpdg, true), (keepingEpdgSupported, false)], deed := keepsViaEpdg, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEpdgKeepingUnsupported.watch : Watch noEpdgKeepingUnsupported where read := fun es => onlyAbout (noEpdgKeepingUnsupportedCases.flatMap (·.2.2)) (ueSteps (changesToN1.over .gpp) .whole es)

def noEpdgHandoverOutsideAllowedCases : List StepCase :=
  [([viaEpdg, sliceNotAllowedOn3gpp], [], [initiates establishmentProc])]

/-- The UE does not ask to hand over to N1 mode over 3GPP access a PDN connection whose S-NSSAI is out of the allowed NSSAI for 3GPP access. -/
abbrev noEpdgHandoverOutsideAllowed : Rule (Step (changesToN1.over .gpp)) where
  sources := [⟨"24.501", "6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noEpdgHandoverOutsideAllowedCases
  demands x := x.done = false
  respected := { facts := [(viaEpdg, true), (sliceNotAllowedOn3gpp, true)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(viaEpdg, true), (sliceNotAllowedOn3gpp, true)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEpdgHandoverOutsideAllowed.watch : Watch noEpdgHandoverOutsideAllowed where read := fun es => onlyAbout (noEpdgHandoverOutsideAllowedCases.flatMap (·.2.2)) (ueSteps (changesToN1.over .gpp) .whole es)

def epdgTransferRequestTypeCases : List StepCase :=
  [([viaEpdg, pdnIsForEmergency], [], [setsSm requestItem "existing emergency PDU session"]),
   ([viaEpdg], [pdnIsForEmergency], [setsSm requestItem "existing PDU session"])]

/-- Moving a PDN connection of the ePDG to N1 mode, the request type says an existing emergency PDU session for one of emergency bearer services, an existing PDU session for the others. -/
abbrev epdgTransferRequestType : Rule (Step to5gs) where
  sources := [⟨"24.501", "6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase epdgTransferRequestTypeCases
  demands x := x.done = true
  respected := { facts := [(viaEpdg, true), (pdnIsForEmergency, true)], deed := setsSm requestItem "existing emergency PDU session", done := true }
  broken := { facts := [(viaEpdg, true), (pdnIsForEmergency, true)], deed := setsSm requestItem "existing emergency PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epdgTransferRequestType.watch : Watch epdgTransferRequestType where read := fun es => onlyAbout (epdgTransferRequestTypeCases.flatMap (·.2.2)) (ueSteps to5gs .whole es)

def epdgTransferSessionTypeCases : List StepCase :=
  [([viaEpdg, homeAddress "an IPv4 address only"], [], [setsSm sessionTypeField "IPv4"]),
   ([viaEpdg, homeAddress "an IPv6 prefix only"], [], [setsSm sessionTypeField "IPv6"]),
   ([viaEpdg, homeAddress "an IPv4 address and an IPv6 prefix"], [], [setsSm sessionTypeField "IPv4v6"])]

/-- The PDU session type follows the home address information that the ePDG gave: IPv4 for an IPv4 address only, IPv6 for an IPv6 prefix only, IPv4v6 for both. -/
abbrev epdgTransferSessionType : Rule (Step to5gs) where
  sources := [⟨"24.501", "6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase epdgTransferSessionTypeCases
  demands x := x.done = true
  respected := { facts := [(viaEpdg, true), (homeAddress "an IPv4 address only", true)], deed := setsSm sessionTypeField "IPv4", done := true }
  broken := { facts := [(viaEpdg, true), (homeAddress "an IPv4 address only", true)], deed := setsSm sessionTypeField "IPv4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epdgTransferSessionType.watch : Watch epdgTransferSessionType where read := fun es => onlyAbout (epdgTransferSessionTypeCases.flatMap (·.2.2)) (ueSteps to5gs .whole es)

def epdgTransferParametersCases : List StepCase :=
  [([viaEpdg], [], [mapsApnToDnn, setsSm "PDU session ID" "the identity given in the N1_MODE_CAPABILITY Notify payload", setsSm "SSC mode IE" "SSC mode 1"])]

/-- The DNN is mapped from the APN, the PDU session ID is the identity that the UE gave in IKE_AUTH for the tunnel of the connection, and the SSC mode is SSC mode 1. -/
abbrev epdgTransferParameters : Rule (Step to5gs) where
  sources := [⟨"24.501", "6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase epdgTransferParametersCases
  demands x := x.done = true
  respected := { facts := [(viaEpdg, true)], deed := mapsApnToDnn, done := true }
  broken := { facts := [(viaEpdg, true)], deed := mapsApnToDnn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epdgTransferParameters.watch : Watch epdgTransferParameters where read := fun es => onlyAbout (epdgTransferParametersCases.flatMap (·.2.2)) (ueSteps to5gs .whole es)

def epdgTransferSliceCases : List StepCase :=
  [([viaEpdg], [pdnIsForEmergency], [setsSm "S-NSSAI of the PDU session" "the S-NSSAI associated with the PDN connection"])]

/-- For a PDN connection not of emergency bearer services, the S-NSSAI is the one associated with the connection by 24.302. -/
abbrev epdgTransferSlice : Rule (Step to5gs) where
  sources := [⟨"24.501", "6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase epdgTransferSliceCases
  demands x := x.done = true
  respected := { facts := [(viaEpdg, true), (pdnIsForEmergency, false)], deed := setsSm "S-NSSAI of the PDU session" "the S-NSSAI associated with the PDN connection", done := true }
  broken := { facts := [(viaEpdg, true), (pdnIsForEmergency, false)], deed := setsSm "S-NSSAI of the PDU session" "the S-NSSAI associated with the PDN connection", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epdgTransferSlice.watch : Watch epdgTransferSlice where read := fun es => onlyAbout (epdgTransferSliceCases.flatMap (·.2.2)) (ueSteps to5gs .whole es)

def epdgTransferReportsUrspCases : List StepCase :=
  [([viaEpdg, supportsUrspReporting, reportRequired], [], [includesUrspReports])]

/-- A UE that supports URSP rule enforcement reports, and was told that a report is required for a rule newly enforced while the connection was via the ePDG, includes the reports in the request. -/
abbrev epdgTransferReportsUrsp : Rule (Step to5gs) where
  sources := [⟨"24.501", "6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase epdgTransferReportsUrspCases
  demands x := x.done = true
  respected := { facts := [(viaEpdg, true), (supportsUrspReporting, true), (reportRequired, true)], deed := includesUrspReports, done := true }
  broken := { facts := [(viaEpdg, true), (supportsUrspReporting, true), (reportRequired, true)], deed := includesUrspReports, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epdgTransferReportsUrsp.watch : Watch epdgTransferReportsUrsp where read := fun es => onlyAbout (epdgTransferReportsUrspCases.flatMap (·.2.2)) (ueSteps to5gs .whole es)

/-- A PDU session moved from 3GPP access to the ePDG that had multicast MBS sessions: the UE leaves them locally and the SMF takes the UE as removed from them. -/
abbrev epdgTransferLeavesMulticast : Rule (Step movedToEpdg) where
  sources := [⟨"24.501", "6.1.5"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase srvccLeavesMulticastCases
  demands x := x.done = true
  respected := { facts := [(inMulticast, true)], deed := leavesMulticast, done := true }
  broken := { facts := [(inMulticast, true)], deed := leavesMulticast, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def epdgTransferLeavesMulticast.watch : Watch epdgTransferLeavesMulticast where read := fun es => onlyAbout (srvccLeavesMulticastCases.flatMap (·.2.2)) (ueSteps movedToEpdg .whole es ++ networkSteps movedToEpdg .whole es)

end FiveG.Nas
