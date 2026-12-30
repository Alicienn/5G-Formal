import FiveG.Nas.Mobility.Ciot
import FiveG.Nas.Story

/-! The subjects of cIoT 5GS optimizations, MICO mode with active time and eDRX, forbidden wireline access area (24.501 5.3.21, 5.3.22, 5.3.23). -/
namespace FiveG.Nas

def mmCiot0Scenario : List Event :=
  story 1000 "O0r0c0u" (know [isUe, supportsCiotOpts] ++ on fillsRegistrationRequest [indicatesCiotSupport] ++ ends)
  ++ story 1100 "O0r1c0u" (know [isUe, nbN1] ++ on fillsRegistrationRequest [indicatesControlPlaneSupport] ++ ends)
  ++ story 1200 "O0r2c0u" (know [isUe] ++ lack [supportsUserPlaneCiot] ++ on fillsRegistrationRequest [] [prefersUserPlane] ++ ends)
  ++ story 1300 "O0r3c0u" (know [isUe, nbN1, askingCiot] ++ on fillsRegistrationRequest [] [asksEmergencyInNbN1] ++ ends)
  ++ story 1400 "O0r4c0u" (know [isUe, nbN1, askingCiot] ++ on smToAsk [] [asksEmergencySession] ++ ends)
  ++ story 1500 "O0r5c0n" (know [isNetwork, acceptsInNbN1] ++ on fillsMessage [] [indicatesEmergencySupport] ++ ends)
  ++ story 1600 "O0r6c0n" (know [isNetwork, nbN1] ++ on networkCapabilities [supportsControlPlaneCiotNw] ++ ends)
  ++ story 1700 "O0r6c1n" (know [isNetwork, networkUserPlaneCiot] ++ on networkCapabilities [supportsN3Transfer] ++ ends)
  ++ story 1800 "O0r7c0u" (know [isUe, supportsUserPlaneCiot] ++ on capabilityMoment [supportsN3Transfer] ++ ends)

def mmCiot0Subject : Subject where
  title := "5GMM: CIoT optimizations and wireline area, part 1"
  members := [⟨mayIndicateCiot.watch⟩, ⟨nbN1IndicatesControlPlane.watch⟩, ⟨noUserPlanePreferenceWithoutSupport.watch⟩, ⟨noEmergencyInNbN1.watch⟩, ⟨noEmergencySessionInNbN1.watch⟩, ⟨noEmergencySupportInNbN1.watch⟩, ⟨networkSupportsControlPlane.watch⟩, ⟨userPlaneNeedsN3.watch⟩]
  scenario := mmCiot0Scenario
  together := Or.inr (by decide +kernel)

def mmCiot1Scenario : List Event :=
  story 1000 "O1r0c0n" (know [isNetwork, acceptsWithCiot] ++ on fillsMessage [indicatesCiotPerArea] ++ ends)
  ++ story 1100 "O1r1c0u" (know [isUe] ++ on getsCiotAcceptance [takesAsAccepted] ++ ends)
  ++ story 1200 "O1r2c0n" (know [isNetwork, acceptsSmsUse] ++ on fillsMessage [setsSmsAllowed] ++ ends)
  ++ story 1300 "O1r3c0n" (know [isNetwork, bothCpAndN3] ++ on getsSessionRequest [decidesNefOrN6] ++ ends)
  ++ story 1400 "O1r3c3n" (know [isNetwork, bothCpAndN3, n6Interworking, existingWithCpOnly] ++ lack [existingWithoutCpOnly] ++ on getsSessionRequest [givesCpOnly] ++ ends)
  ++ story 1500 "O1r3c5n" (know [isNetwork, bothCpAndN3] ++ lack [n6Interworking, nefUnstructured] ++ on getsSessionRequest [decidesCpOnlyByPolicy] ++ ends)
  ++ story 1600 "O1r4c0n" (know [isNetwork, bothCpAndN3, n6Interworking, existingWithoutCpOnly] ++ lack [existingWithCpOnly, nbN1WithoutN3, nefUnstructured] ++ on getsSessionRequest [] [givesCpOnly] ++ ends)
  ++ story 1700 "O1r5c0u" (know [isUe, indicatedUnsupported] ++ on ciotToUse [] [usesCiotFeature] ++ ends)
  ++ story 1800 "O1r6c0u" (know [isUe, nbN1] ++ on userPlaneToAsk [] [exceedsMaxUserPlane] ++ ends)
  ++ story 1900 "O1r6c1u" (know [isUe, nbN1, atMaxUserPlane] ++ on userPlaneToAsk [] [newSessionOrTransfer] ++ ends)
  ++ story 2000 "O1r7c0n" (know [isNetwork, nbN1] ++ on userPlaneActivation [] [activatesBeyondLimit] ++ ends)

def mmCiot1Subject : Subject where
  title := "5GMM: CIoT optimizations and wireline area, part 2"
  members := [⟨indicatesSupportedCiot.watch⟩, ⟨ciotSupportMeansAcceptance.watch⟩, ⟨indicatesSmsAllowed.watch⟩, ⟨decidesSessionKind.watch⟩, ⟨noCpOnlyAfterSessionsWithout.watch⟩, ⟨noUnsupportedCiot.watch⟩, ⟨nbN1UserPlaneLimit.watch⟩, ⟨amfUserPlaneLimit.watch⟩]
  scenario := mmCiot1Scenario
  together := Or.inr (by decide +kernel)

def mmCiot2Scenario : List Event :=
  story 1000 "O2r0c0u" (know [isUe, nbN1] ++ on sessionRulesInNbN1 [] [addsNonDefaultRule] ++ ends)
  ++ story 1100 "O2r0c0n" (know [isNetwork, nbN1] ++ on sessionRulesInNbN1 [] [addsNonDefaultRule] ++ ends)
  ++ story 1200 "O2r1c0u" (know [isUe, nbN1, asksUserPlaneCiot] ++ on asksRrcEstablishment [passesCiotIndication] ++ ends)
  ++ story 1300 "O2r1c1u" (know [isUe, nbN1, asksN3Only] ++ on asksRrcEstablishment [passesUserPlaneIndication] ++ ends)
  ++ story 1400 "O2r1c2u" (know [isUe, wbN1, asksCpOrUp] ++ on asksRrcEstablishment [passesCiotIndication] ++ ends)
  ++ story 1500 "O2r2c0n" (know [isNetwork, acceptsMicoAndEdrx] ++ on fillsMessage [edrxBeforeActiveTimer] ++ ends)
  ++ story 1600 "O2r3c0n" (know [isNetwork] ++ on wirelineForbiddenArea [rejectsWith77] ++ ends)
  ++ story 1700 "O2r4c0u" (know [isUe, is5gRg] ++ on wireline77Moment [] [accessesFiveGcn] ++ ends)
  ++ story 1800 "O2r4c1u" (know [isUe, wagfForCrgOrN5gc] ++ on wireline77Moment [] [accessesFiveGcn] ++ ends)

def mmCiot2Subject : Subject where
  title := "5GMM: CIoT optimizations and wireline area, part 3"
  members := [⟨onlyDefaultQosRuleInNbN1.watch⟩, ⟨passesCiotToLowerLayers.watch⟩, ⟨shouldPageBeforeActiveTimer.watch⟩, ⟨rejectsForbiddenWireline.watch⟩, ⟨noAccessAfter77.watch⟩]
  scenario := mmCiot2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
