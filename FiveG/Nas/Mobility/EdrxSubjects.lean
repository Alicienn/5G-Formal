import FiveG.Nas.Mobility.Edrx
import FiveG.Nas.Story

/-! The subjects of extended DRX cycle, service gap control and restriction on use of enhanced coverage (24.501 5.3.16, 5.3.17, 5.3.18). -/
namespace FiveG.Nas

def mmEdrx0Scenario : List Event :=
  story 1000 "X0r0c0u" (know [isUe, edrxAccepted, inIdleOrInactive] ++ lack [nbN1, hasEmergencySession, releasedEmergencyLocally] ++ on drxMoment [usesEdrxCycle] ++ ends)
  ++ story 1100 "X0r0c1u" (know [isUe, edrxAccepted, nbN1, gmmIdle] ++ lack [hasEmergencySession, releasedEmergencyLocally] ++ on drxMoment [usesEdrxCycle] ++ ends)
  ++ story 1200 "X0r1c0u" (know [isUe] ++ lack [edrxAccepted] ++ on drxMoment [] [usesEdrxCycle] ++ ends)
  ++ story 1300 "X0r1c0n" (know [isNetwork] ++ lack [edrxAccepted] ++ on drxMoment [] [usesEdrxCycle] ++ ends)
  ++ story 1400 "X0r1c2u" (know [isUe, nbN1] ++ lack [gmmIdle] ++ on drxMoment [] [usesEdrxCycle] ++ ends)
  ++ story 1500 "X0r1c2n" (know [isNetwork, nbN1] ++ lack [gmmIdle] ++ on drxMoment [] [usesEdrxCycle] ++ ends)
  ++ story 1600 "X0r1c3u" (know [isUe, releasedEmergencyLocally] ++ on drxMoment [] [usesEdrxCycle] ++ ends)
  ++ story 1700 "X0r1c3n" (know [isNetwork, releasedEmergencyLocally] ++ on drxMoment [] [usesEdrxCycle] ++ ends)
  ++ story 1800 "X0r2c0u" (know [isUe] ++ lack [edrxAccepted] ++ on drxMoment [usesStoredDrx] ++ ends)
  ++ story 1900 "X0r2c0n" (know [isNetwork] ++ lack [edrxAccepted] ++ on drxMoment [usesStoredDrx] ++ ends)
  ++ story 2000 "X0r2c1u" (know [isUe, hasEmergencySession] ++ on drxMoment [usesStoredDrx] ++ ends)
  ++ story 2100 "X0r2c1n" (know [isNetwork, hasEmergencySession] ++ on drxMoment [usesStoredDrx] ++ ends)
  ++ story 2200 "X0r3c0u" (know [isUe] ++ lack [forEmergencyRegistration] ++ on fillsRegistrationRequest [asksEdrx] ++ ends)
  ++ story 2300 "X0r3c1u" (know [isUe, askingEdrx] ++ on fillsRegistrationRequest [usesUsimCycle] ++ ends)
  ++ story 2400 "X0r4c0u" (know [isUe, forEmergencyRegistration] ++ on fillsRegistrationRequest [] [asksEdrx] ++ ends)
  ++ story 2500 "X0r5c0u" (know [isUe, negotiatingRegistration] ++ on fillsRegistrationRequest [negotiatesWithEmergency] ++ ends)
  ++ story 2600 "X0r5c0n" (know [isNetwork, negotiatingRegistration] ++ on fillsRegistrationRequest [negotiatesWithEmergency] ++ ends)
  ++ story 2700 "X0r6c0n" (know [isNetwork, acceptsEdrx] ++ on fillsMessage [putsNegotiatedEdrx] ++ ends)
  ++ story 2800 "X0r7c0u" (know [isUe, edrxAccepted] ++ on emergencyReleased [resumesEdrx] ++ ends)
  ++ story 2900 "X0r7c0n" (know [isNetwork, edrxAccepted] ++ on emergencyReleased [resumesEdrx] ++ ends)

def mmEdrx0Subject : Subject where
  title := "5GMM: eDRX, service gap control and enhanced coverage, part 1"
  members := [⟨edrxWhenAccepted.watch⟩, ⟨edrxOnlyWhenNegotiated.watch⟩, ⟨storedDrxOtherwise.watch⟩, ⟨mayAskEdrx.watch⟩, ⟨noEdrxForEmergency.watch⟩, ⟨mayNegotiateWithEmergency.watch⟩, ⟨negotiatedEdrxOnAccept.watch⟩, ⟨resumesEdrxAfterEmergency.watch⟩]
  scenario := mmEdrx0Scenario
  together := Or.inr (by decide +kernel)

def mmEdrx1Scenario : List Event :=
  story 1000 "X1r0c0n" (know [isNetwork, newGutiWithEdrx, pagesOldGuti] ++ on drxMoment [usesStoredDrx] ++ ends)
  ++ story 1100 "X1r0c1n" (know [isNetwork, newGutiWithEdrx, pagesNewGuti, edrxAccepted, gmmIdle] ++ lack [hasEmergencySession, releasedEmergencyLocally] ++ on drxMoment [usesEdrxCycle] ++ ends)
  ++ story 1200 "X1r1c0u" (know [isUe, sgcOnNon3gpp] ++ on sgcMoment [] [appliesSgc] ++ ends)
  ++ story 1300 "X1r1c0n" (know [isNetwork, sgcOnNon3gpp] ++ on sgcMoment [] [appliesSgc] ++ ends)
  ++ story 1400 "X1r2c0n" (know [isNetwork, sgcSupported, t3447InContext] ++ lack [sgcOnNon3gpp] ++ on sgcMoment [considersSgcActive] ++ ends)
  ++ story 1500 "X1r3c0u" (know [isUe, sgcSupported] ++ on fillsRegistrationRequest [indicatesSgc] ++ ends)
  ++ story 1600 "X1r4c0n" (know [isNetwork, ueSupportsSgc, sgcActive] ++ on fillsMessage [putsT3447] ++ ends)
  ++ story 1700 "X1r5c0u" (know [isUe] ++ lack [fromS1WithT3447] ++ on getsT3447 [storesT3447] ++ ends)
  ++ story 1800 "X1r6c0n" (know [isNetwork] ++ on rejectsForSgc [congestionAs539] ++ ends)
  ++ story 1900 "X1r7c0u" (know [isUe, sgcSupported, t3447NonZero] ++ lack [connectionSpared, runs t3447] ++ on asReleased [starts t3447] ++ ends)

def mmEdrx1Subject : Subject where
  title := "5GMM: eDRX, service gap control and enhanced coverage, part 2"
  members := [⟨drxPerGuti.watch⟩, ⟨sgcOnly3gpp.watch⟩, ⟨sgcActiveWithValue.watch⟩, ⟨indicatesSgcSupport.watch⟩, ⟨givesT3447.watch⟩, ⟨storesT3447Value.watch⟩, ⟨sgcRejectsAs539.watch⟩, ⟨startsT3447OnReleaseUe.watch⟩]
  scenario := mmEdrx1Scenario
  together := Or.inr (by decide +kernel)

def mmEdrx2Scenario : List Event :=
  story 1000 "X2r0c0n" (know [isNetwork, sgcActive, ueSupportsSgc, sentT3447NonZero] ++ lack [connectionSpared, runs t3447] ++ on toIdleFromConnected [startsT3447Minus4] ++ ends)
  ++ story 1100 "X2r0c1n" (know [isNetwork, sgcActive] ++ lack [ueSupportsSgc, connectionSpared, runs t3447] ++ on toIdleFromConnected [startsT3447Full] ++ ends)
  ++ story 1200 "X2r1c0n" (know [isNetwork, runs t3447, sgcAllowedRequest] ++ on getsRequestDuringT3447 [acceptsDuringSgc] ++ ends)
  ++ story 1300 "X2r2c0u" (know [isUe, runs t3447] ++ on toConnectedFromIdle [] [stops t3447] ++ ends)
  ++ story 1400 "X2r2c0n" (know [isNetwork, runs t3447] ++ on toConnectedFromIdle [] [stops t3447] ++ ends)
  ++ story 1500 "X2r3c0u" (know [isUe, runs t3447] ++ on plmnChangeOrDeregistered [] [stops t3447] ++ ends)
  ++ story 1600 "X2r4c0n" (know [isNetwork, runs t3447] ++ on s1ChangeSeen [stops t3447] ++ ends)
  ++ story 1700 "X2r5c0u" (know [isUe, sgcSupported, fromS1WithT3447] ++ on getsT3447 [replacesT3447Value] ++ ends)
  ++ story 1800 "X2r6c0u" (know [isUe, sgcSupported, fromS1WithT3447] ++ on getsT3447 [] [stops t3447] ++ ends)
  ++ story 1900 "X2r7c0u" (know [isUe, t3447Left, elapsedKnown] ++ on switchedOnWithT3447 [restartsT3447Rest] ++ ends)
  ++ story 2000 "X2r7c1u" (know [isUe] ++ lack [elapsedKnown] ++ on switchedOnWithT3447 [restartsT3447Left] ++ ends)

def mmEdrx2Subject : Subject where
  title := "5GMM: eDRX, service gap control and enhanced coverage, part 3"
  members := [⟨networkStartsT3447.watch⟩, ⟨allowsDuringT3447.watch⟩, ⟨t3447KeptWhenConnected.watch⟩, ⟨t3447KeptOnPlmnChange.watch⟩, ⟨amfStopsT3447ToS1.watch⟩, ⟨keepsT3447FromS1.watch⟩, ⟨keepsT3447RunningFromS1.watch⟩, ⟨t3447AfterSwitchOn.watch⟩]
  scenario := mmEdrx2Scenario
  together := Or.inr (by decide +kernel)

def mmEdrx3Scenario : List Event :=
  story 1000 "X3r0c0u" (know [isUe, nbN1] ++ on fillsRegistrationRequest [indicatesCeRestriction] ++ ends)
  ++ story 1100 "X3r0c1u" (know [isUe, wbN1CeCapable] ++ on fillsRegistrationRequest [indicatesCeRestriction] ++ ends)
  ++ story 1200 "X3r1c0n" (know [isNetwork, ueSupportsCeRestriction, inWbN1] ++ on fillsMessage [indicatesCeModes] ++ ends)
  ++ story 1300 "X3r1c1n" (know [isNetwork, ueSupportsCeRestriction] ++ lack [inWbN1] ++ on fillsMessage [indicatesCeUse] ++ ends)
  ++ story 1400 "X3r2c0u" (know [isUe, ceRestricted] ++ on drxMoment [] [usesEnhancedCoverage] ++ ends)
  ++ story 1500 "X3r3c0n" (know [isNetwork, ceModeBCapable] ++ on drxMoment [computesTimersAs419] ++ ends)
  ++ story 1600 "X3r4c0n" (know [isNetwork, noRegistrationOngoing] ++ on ceRestrictionChanges [asksRegistrationNoRelease] ++ ends)
  ++ story 1700 "X3r5c0n" (know [isNetwork] ++ on completesCeUpdate [updatesSmfTimers] ++ ends)

def mmEdrx3Subject : Subject where
  title := "5GMM: eDRX, service gap control and enhanced coverage, part 4"
  members := [⟨indicatesCeSupport.watch⟩, ⟨indicatesCeOutcome.watch⟩, ⟨noEnhancedCoverageWhenRestricted.watch⟩, ⟨ceTimersAs419.watch⟩, ⟨ceChangeAsksRegistration.watch⟩, ⟨ceChangeUpdatesSmf.watch⟩]
  scenario := mmEdrx3Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
