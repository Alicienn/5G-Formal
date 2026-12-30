import FiveG.Nas.Session.Basics
import FiveG.Nas.Subjects

/-! The subjects of the overview of 5GS session management, its states, PTI handling, PDU session types and management, the coordination with SM and with the ePDG (24.501 6.1.1 to 6.1.3, 6.1.4A, 6.1.5, 6.2.1 to 6.2.3). -/
namespace FiveG.Nas

def smBasics1aScenario : List Event :=
  story 1000 "B0ar0x0" (know [isUe] ++ lack [hasMmContext] ++ on wantsSm [] [startsSm] ++ ends)
  ++   story 2000 "B0ar1x0" (know [isUe] ++ lack [hasMmContextOnly] ++ on wantsSm [performsMmFirst] ++ ends)
  ++   story 3000 "B0ar2x0" (know [isUe, hasSession] ++ on establishesAnother [initiates establishmentProc] ++ ends)
  ++   story 4000 "B0ar3x0" (know [isNetwork] ++ on acceptsTransaction [answersByNetworkProcedure] ++ ends)
  ++   story 5000 "B0ar4x0" (know [isUe, transactionIn transactionPending] ++ on getsSessionProcedure [completesTransaction] ++ ends)
  ++   story 6000 "B0ar5x0" (know [isUe] ++ on (initiates establishmentProc) [setsSessionState stateActivePending] ++ ends)
  ++   story 7000 "B0ar6x0" (know [isUe] ++ on (initiates ueReleaseProc) [setsSessionState stateInactivePending] ++ ends)
  ++   story 8000 "B0ar7x0" (know [isUe] ++ on (initiates ueModificationProc) [setsSessionState stateModificationPending] ++ ends)
  ++   story 9000 "B0ar8x0" (know [isNetwork] ++ on (initiates nwReleaseProc) [setsSessionState stateInactivePending] ++ ends)
  ++   story 10000 "B0ar9x0" (know [isNetwork] ++ on (initiates nwModificationProc) [setsSessionState stateModificationPending] ++ ends)

def smBasics1aSubject : Subject where
  title := "5GSM: overview, states, PTI, ePDG, part 1"
  members := [⟨smOnlyWithMmContext.watch⟩, ⟨smContextFirst.watch⟩, ⟨mayEstablishSeveral.watch⟩, ⟨answersTransactionByProcedure.watch⟩, ⟨procedureEndsTransaction.watch⟩, ⟨pendingAfterEstablishmentRequest.watch⟩, ⟨pendingAfterReleaseRequest.watch⟩, ⟨pendingAfterModificationRequest.watch⟩, ⟨pendingAfterReleaseCommand.watch⟩, ⟨pendingAfterModificationCommand.watch⟩]
  scenario := smBasics1aScenario
  together := Or.inr (by decide +kernel)

def smBasics1bScenario : List Event :=
  story 1000 "B0br0x0" (know [isUe] ++ on startsTransactionProc [setsTransactionState transactionPending] ++ ends)
  ++   story 2000 "B0br1x0" (know [isUe, smKind startsTransaction] ++ on sendsSm [setsSm ptiField ptiValid] ++ ends)
  ++   story 3000 "B0br2x0" (know [isUe, smKind answersReceived] ++ on sendsSm [setsSm ptiField ptiReceived] ++ ends)
  ++   story 3100 "B0br2x1" (know [isUe, smKind commandForRequest] ++ on sendsSm [setsSm ptiField ptiReceived] ++ ends)
  ++   story 4000 "B0br3x0" (know [isUe, smKind commandAlone] ++ on sendsSm [setsSm ptiField ptiUnassigned] ++ ends)
  ++   story 5000 "B0br4x0" (know [isNetwork, sessionType "Ethernet"] ++ on acceptsSession [] [allocatesIpAddress] ++ ends)
  ++   story 6000 "B0br5x0" (know [isUe, otherAccessSession] ++ on startsOnCurrentAccess [keepsOtherAccessSession] ++ ends)
  ++   story 7000 "B0br6x0" (know [isUe, (sessionOn .gpp).of (session 5)] ++ on srvccToUtran [(releases).of (session 5)] ++ ends)
  ++   story 8000 "B0br7x0" (know [isUe, (sessionOn .gpp).of (session 5), (inMulticast).of (session 5)] ++ on srvccToUtran [(leavesMulticast).of (session 5)] ++ ends)
  ++   story 9000 "B0br8x0" (know [isUe] ++ on connectsViaEpdg [allocatesId, indicatesIdInIke] ++ ends)
  ++   story 10000 "B0br9x0" (know [isNetwork] ++ on connectsViaEpdg [givesSliceInIke] ++ ends)

def smBasics1bSubject : Subject where
  title := "5GSM: overview, states, PTI, ePDG, part 2"
  members := [⟨pendingTransaction.watch⟩, ⟨validPtiInFirstMessage.watch⟩, ⟨ptiOfTheRequest.watch⟩, ⟨noPtiForCommandAlone.watch⟩, ⟨noAddressForEthernet.watch⟩, ⟨mayKeepOtherAccessSession.watch⟩, ⟨srvccReleasesSessions.watch⟩, ⟨srvccLeavesMulticast.watch⟩, ⟨epdgConnectionGetsId.watch⟩, ⟨epdgConnectionGetsSlice.watch⟩]
  scenario := smBasics1bScenario
  together := Or.inr (by decide +kernel)

def smBasics1cScenario : List Event :=
  story 1000 "B0cr0x0" (know [isUe, viaEpdg, keepingEpdgSupported] ++ on (changesToN1.over .gpp) [keepsViaEpdg] ++ ends)
  ++   story 1100 "B0cr0x1" (know [isUe, viaEpdg] ++ on (changesToN1.over .gpp) [initiates tunnelDisconnectionProc] ++ ends)
  ++   story 1200 "B0cr0x2" (know [isUe, viaEpdg, idAllocated] ++ lack [sliceNotAllowedOn3gpp] ++ on (changesToN1.over .gpp) [initiates establishmentProc] ++ ends)
  ++   story 2000 "B0cr1x0" (know [isUe, viaEpdg] ++ lack [keepingEpdgSupported] ++ on (changesToN1.over .gpp) [] [keepsViaEpdg] ++ ends)
  ++   story 3000 "B0cr2x0" (know [isUe, viaEpdg, sliceNotAllowedOn3gpp] ++ on (changesToN1.over .gpp) [] [initiates establishmentProc] ++ ends)
  ++   story 4000 "B0cr3x0" (know [isUe, viaEpdg, pdnIsForEmergency] ++ on to5gs [setsSm requestItem "existing emergency PDU session"] ++ ends)
  ++   story 4100 "B0cr3x1" (know [isUe, viaEpdg] ++ lack [pdnIsForEmergency] ++ on to5gs [setsSm requestItem "existing PDU session"] ++ ends)
  ++   story 5000 "B0cr4x0" (know [isUe, viaEpdg, homeAddress "an IPv4 address only"] ++ on to5gs [setsSm sessionTypeField "IPv4"] ++ ends)
  ++   story 5100 "B0cr4x1" (know [isUe, viaEpdg, homeAddress "an IPv6 prefix only"] ++ on to5gs [setsSm sessionTypeField "IPv6"] ++ ends)
  ++   story 5200 "B0cr4x2" (know [isUe, viaEpdg, homeAddress "an IPv4 address and an IPv6 prefix"] ++ on to5gs [setsSm sessionTypeField "IPv4v6"] ++ ends)
  ++   story 6000 "B0cr5x0" (know [isUe, viaEpdg] ++ on to5gs [mapsApnToDnn, setsSm "PDU session ID" "the identity given in the N1_MODE_CAPABILITY Notify payload", setsSm "SSC mode IE" "SSC mode 1"] ++ ends)
  ++   story 7000 "B0cr6x0" (know [isUe, viaEpdg] ++ lack [pdnIsForEmergency] ++ on to5gs [setsSm "S-NSSAI of the PDU session" "the S-NSSAI associated with the PDN connection"] ++ ends)
  ++   story 8000 "B0cr7x0" (know [isUe, viaEpdg, supportsUrspReporting, reportRequired] ++ on to5gs [includesUrspReports] ++ ends)
  ++   story 9000 "B0cr8x0" (know [isUe, inMulticast] ++ on movedToEpdg [leavesMulticast] ++ ends)

def smBasics1cSubject : Subject where
  title := "5GSM: overview, states, PTI, ePDG, part 3"
  members := [⟨epdgChoicesAtN1.watch⟩, ⟨noEpdgKeepingUnsupported.watch⟩, ⟨noEpdgHandoverOutsideAllowed.watch⟩, ⟨epdgTransferRequestType.watch⟩, ⟨epdgTransferSessionType.watch⟩, ⟨epdgTransferParameters.watch⟩, ⟨epdgTransferSlice.watch⟩, ⟨epdgTransferReportsUrsp.watch⟩, ⟨epdgTransferLeavesMulticast.watch⟩]
  scenario := smBasics1cScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
