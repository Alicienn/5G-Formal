import FiveG.Nas.Session.EstablishmentInitiation
import FiveG.Nas.Story

/-! The subjects of EstablishmentInitiation.lean: 5GSM: which PDU session establishments the UE requests (24.501 6.4.1.2). -/
namespace FiveG.Nas

def establishmentInitiation1Scenario : List Event :=
  story 1000 "Est1r0x0" (know [isUe, emergencyRegisteredHere] ++ lack [forEmergencySession] ++ on wantsEstablishment [] [initiates establishmentProc, establishmentTransfer] ++ ends)
  ++ story 1100 "Est1r0x1" (know [isUe, emergencyRegisteredOther, forEmergencySession] ++ lack [forTransferTo3gpp, movesToNon3gpp] ++ on wantsEstablishment [] [initiates establishmentProc, establishmentTransfer] ++ ends)
  ++ story 1200 "Est1r1x0" (know [isUe, forTransferTo3gpp, forEmergencySession] ++ lack [] ++ on wantsEstablishment [checksEmergencyCell] ++ ends)
  ++ story 1300 "Est1r1x1" (know [isUe, asksUntrustedTransfer, forEmergencySession, requestOver3gpp] ++ lack [] ++ on wantsEstablishment [checksEmergencyCell] ++ ends)
  ++ story 1400 "Est1r2x0" (know [isUe, hasEmergencySession, newEmergency] ++ lack [] ++ on wantsEstablishment [] [initiates establishmentProc] ++ ends)
  ++ story 1500 "Est1r3x0" (know [isUe, forEmergencySession, asksHandover] ++ lack [newEmergency] ++ on wantsEstablishment [transfersEmergency] ++ ends)
  ++ story 1600 "Est1r3x1" (know [isUe, forEmergencySession, asksEpsTransfer] ++ lack [newEmergency] ++ on wantsEstablishment [transfersEmergency] ++ ends)
  ++ story 1700 "Est1r3x2" (know [isUe, forEmergencySession, asksUntrustedTransfer] ++ lack [newEmergency] ++ on wantsEstablishment [transfersEmergency] ++ ends)
  ++ story 1800 "Est1r4x0" (know [isUe, asksHandover, sliceNotAllowedForTarget] ++ lack [forEmergencySession] ++ on wantsEstablishment [] [establishmentTransfer] ++ ends)
  ++ story 1900 "Est1r4x1" (know [isUe, forTransferTo3gpp, sliceNotPartiallyAllowed] ++ lack [forEmergencySession] ++ on wantsEstablishment [] [establishmentTransfer] ++ ends)
  ++ story 2000 "Est1r4x2" (know [isUe, forTransferTo3gpp, outsideSliceTas] ++ lack [forEmergencySession] ++ on wantsEstablishment [] [establishmentTransfer] ++ ends)
  ++ story 2100 "Est1r5x0" (know [isUe, networkSupportsAtsss] ++ lack [] ++ on wantsEstablishment [initiatesMaSession] ++ ends)
  ++ story 2200 "Est1r6x0" (know [isUe] ++ lack [networkSupportsAtsss] ++ on wantsEstablishment [] [initiatesMaSession] ++ ends)
  ++ story 2300 "Est1r6x1" (know [isUe, hasMaOnOneAccess] ++ lack [networkSupportsAtsss] ++ on wantsEstablishment [] [asksMaOtherAccess] ++ ends)
  ++ story 2400 "Est1r7x0" (know [isUe, networkSupportsAtsss, hasMaOnOneAccess, maSliceAllowedOther] ++ lack [] ++ on wantsEstablishment [asksMaOtherAccess] ++ ends)
  ++ story 2500 "Est1r8x0" (know [isUe, supportsUas, sameAsOngoingSla] ++ lack [] ++ on wantsEstablishment [] [initiates establishmentProc, establishmentTransfer] ++ ends)

def establishmentInitiation1Subject : Subject where
  title := "5GSM: which PDU session establishments the UE requests, part 1"
  members := [⟨onlyEmergencyWhenRegisteredForIt.watch⟩, ⟨checksCellBeforeEmergencyTransfer.watch⟩, ⟨noSecondEmergencySession.watch⟩, ⟨mayTransferEmergency.watch⟩, ⟨noHandoverOutsideAllowedSlice.watch⟩, ⟨mayRequestMaSession.watch⟩, ⟨noMaWithoutAtsss.watch⟩, ⟨mayAddOtherAccess.watch⟩, ⟨noRequestWhileSlaOngoing.watch⟩]
  scenario := establishmentInitiation1Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
