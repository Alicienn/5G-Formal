import FiveG.Nas.General.EpcInterworking
import FiveG.Nas.Story

/-! The subjects of interworking with E-UTRAN connected to EPC (24.501 4.8) -/
namespace FiveG.Nas

def genEpcInterworking0Scenario : List Event :=
  story 1000 "Epc0r0c0" (know [isUe, supportsS1] ++ on ueChoosesInterworking [supportsSingleMode] ++ ends)
  ++ story 1100 "Epc0r1c0" (know [isUe, withoutN26Unsupported] ++ on ueChoosesInterworking [singleWithN26] ++ ends)
  ++ story 1200 "Epc0r1c1" (know [isUe, withoutN26Supported] ++ lack [dualCapable] ++ on ueChoosesInterworking [singleWithoutN26] ++ ends)
  ++ story 1300 "Epc0r1c2" (know [isUe, withoutN26Supported, dualCapable, choosesSingle] ++ on ueChoosesInterworking [singleWithoutN26] ++ ends)
  ++ story 1400 "Epc0r1c3" (know [isUe, interworksNon3gpp] ++ on ueChoosesInterworking [followsSingleOrDual] ++ ends)
  ++ story 1500 "Epc0r2c0" (know [isUe, hasTransferableSession, canAttachHandover] ++ lack [transferIsEmergency] ++ on ueToS1Idle [entersDeregNoCell] ++ ends)
  ++ story 1600 "Epc0r2c1" (know [isUe, hasTransferableSession, canAttachHandover, transferIsEmergency] ++ on ueToS1Idle [entersDeregNoCell] ++ ends)
  ++ story 1700 "Epc0r2c2" (know [isUe, hasTransferableSession, canAttachHandover, transferIsMaOver3gpp] ++ lack [transferIsEmergency] ++ on ueToS1Idle [givesAtsssInEsm] ++ ends)
  ++ story 1800 "Epc0r2c3" (know [isUe, hasTransferableSession] ++ lack [canAttachHandover] ++ on ueToS1Idle [entersRegNoCellTau] ++ ends)
  ++ story 1900 "Epc0r2c4" (know [isUe] ++ lack [hasTransferableSession] ++ on ueToS1Idle [entersDeregAttach] ++ ends)
  ++ story 2000 "Epc0r3c0" (know [isUe, attachSucceeded] ++ on ueAttachEnds [resetsCountersAfterAttach] ++ ends)
  ++ story 2100 "Epc0r3c1" (know [isUe, attachSucceeded, otherSessionsToMove] ++ on ueAttachEnds [movesOtherSessionsToEps] ++ ends)
  ++ story 2200 "Epc0r3c2" (know [isUe] ++ lack [attachSucceeded] ++ on ueAttachEnds [entersDeregNoCell] ++ ends)
  ++ story 2300 "Epc0r4c0" (know [isUe] ++ on ueToN1Idle [entersRegNormalEmmNoCell] ++ ends)
  ++ story 2400 "Epc0r5c0" (know [isUe] ++ on ueRegisteredInN1 [resetsCountersAfterN1] ++ ends)
  ++ story 2500 "Epc0r5c1" (know [isUe, canExistingSession, pdnIsEmergency] ++ on ueRegisteredInN1 [transfersExistingEmergency] ++ ends)
  ++ story 2600 "Epc0r5c2" (know [isUe, canExistingSession, pdnIsMaPart] ++ lack [pdnIsEmergency] ++ on ueRegisteredInN1 [transfersMaRequest] ++ ends)
  ++ story 2700 "Epc0r5c3" (know [isUe, canExistingSession] ++ lack [pdnIsMaPart, pdnIsEmergency] ++ on ueRegisteredInN1 [transfersExisting] ++ ends)
  ++ story 2800 "Epc0r5c4" (know [isUe] ++ lack [canExistingSession] ++ on ueRegisteredInN1 [establishesInitial] ++ ends)
  ++ story 2900 "Epc0r6c0" (know [isUe] ++ on ueMovesNon3gppToEps [attachesForNon3gppSession] ++ ends)
  ++ story 3000 "Epc0r7c0" (know [isUe, attachSucceeded, otherSessionsToMove, interworksNon3gpp] ++ lack [attachForEmergency] ++ on ueAttachEnds [movesOtherSessionsToEps] ++ ends)

def genEpcInterworking0Subject : Subject where
  title := "Interworking with E-UTRAN connected to EPC, part 1"
  members := [⟨supportsSingleRegistration.watch⟩, ⟨picksInterworkingMode.watch⟩, ⟨toS1WithoutN26.watch⟩, ⟨afterHandoverAttach.watch⟩, ⟨toN1WithoutN26.watch⟩, ⟨afterN1Registration.watch⟩, ⟨non3gppToEps.watch⟩, ⟨movesRestToEps.watch⟩]
  scenario := genEpcInterworking0Scenario
  together := Or.inr (by decide +kernel)

def genEpcInterworking1Scenario : List Event :=
  story 1000 "Epc1r0c0" (know [isUe] ++ on ueMovesEpsToNon3gpp [registersNon3gppInitial] ++ ends)
  ++ story 1100 "Epc1r1c0" (know [isUe] ++ on ueRegisteredNon3gppForPdn [transfersPdnToNon3gpp] ++ ends)
  ++ story 1200 "Epc1r2c0" (know [isUe] ++ on ueInDualMode [keepsSeparateContexts] ++ ends)
  ++ story 1300 "Epc1r2c1" (know [isUe] ++ on ueInDualMode [tellsLowerDual] ++ ends)
  ++ story 1400 "Epc1r2c2" (know [isUe, n1Only] ++ on ueInDualMode [s1OnSamePlmn] ++ ends)
  ++ story 1500 "Epc1r2c3" (know [isUe, s1Only] ++ on ueInDualMode [n1OnSamePlmn] ++ ends)
  ++ story 1600 "Epc1r2c4" (know [isUe, allPdnMoved] ++ lack [mmeWithoutPdn] ++ on ueInDualMode [entersEmmDeregistered] ++ ends)
  ++ story 1700 "Epc1r3c0" (know [isUe] ++ on ueInDualMode [registersN1OrS1] ++ ends)
  ++ story 1800 "Epc1r3c1" (know [isUe, noSessionNoS1] ++ on ueInDualMode [attachesWithPdn] ++ ends)
  ++ story 1900 "Epc1r3c2" (know [isUe, noSessionNoS1, mmeWithoutPdn] ++ on ueInDualMode [attachesWithoutPdn] ++ ends)
  ++ story 2000 "Epc1r3c3" (know [isUe, sessionNoS1] ++ on ueInDualMode [attachesDual] ++ ends)
  ++ story 2100 "Epc1r3c4" (know [isUe, sessionNoS1] ++ on ueInDualMode [movesMoreToEps] ++ ends)
  ++ story 2200 "Epc1r3c5" (know [isUe, notInN1] ++ on ueInDualMode [registersN1Dual] ++ ends)
  ++ story 2300 "Epc1r3c6" (know [isUe, allPdnMoved, mmeWithoutPdn] ++ on ueInDualMode [staysEmmRegistered] ++ ends)
  ++ story 2400 "Epc1r4c0" (know [isUe] ++ lack [targetEpc, target5gc, usesCiotOpt] ++ on ueSelectsCore [selectsCoreByPlmn] ++ ends)
  ++ story 2500 "Epc1r4c1" (know [isUe, targetEpc] ++ on ueSelectsCore [selectsEpcEmm] ++ ends)
  ++ story 2600 "Epc1r4c2" (know [isUe, target5gc] ++ lack [targetEpc] ++ on ueSelectsCore [selects5gc5gmm] ++ ends)
  ++ story 2700 "Epc1r4c3" (know [isUe, usesCiotOpt] ++ lack [targetEpc, target5gc] ++ on ueSelectsCore [selectsCoreByCiot] ++ ends)
  ++ story 2800 "Epc1r5c0" (know [isUe, emergencyCoreInfo] ++ on ueSelectsCore [selectsEmergencyCore] ++ ends)
  ++ story 2900 "Epc1r6c0" (know [isUe] ++ on ueNeedsEpsFeature [disablesN1ForEps] ++ ends)
  ++ story 3000 "Epc1r7c0" (know [isUe] ++ on ueRedirectedToEpc [disablesN1For31] ++ ends)

def genEpcInterworking1Subject : Subject where
  title := "Interworking with E-UTRAN connected to EPC, part 2"
  members := [⟨epsToNon3gpp.watch⟩, ⟨movesPdnToNon3gpp.watch⟩, ⟨dualModeRules.watch⟩, ⟨dualModeOptions.watch⟩, ⟨selectsCoreNetwork.watch⟩, ⟨selectsEmergencyCoreType.watch⟩, ⟨mayDisableN1ForEps.watch⟩, ⟨disablesN1On31.watch⟩]
  scenario := genEpcInterworking1Scenario
  together := Or.inr (by decide +kernel)

def genEpcInterworking2Scenario : List Event :=
  story 1000 "Epc2r0c0" (know [isNetwork] ++ on nwRedirectsToEpc [commandsRegistrationNoRelease] ++ ends)

def genEpcInterworking2Subject : Subject where
  title := "Interworking with E-UTRAN connected to EPC, part 3"
  members := [⟨redirectsConnectedUe.watch⟩]
  scenario := genEpcInterworking2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
