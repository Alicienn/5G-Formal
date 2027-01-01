import FiveG.Nas.General.ServiceAdditions
import FiveG.Nas.Story

/-! The subjects of: more demands on SNPNs, time sensitive communication, UAS, satellite access and network sharing (24.501 4.14 to 4.29) -/
namespace FiveG.Nas

def generalServiceAdditions0Scenario : List Event :=
  story 1000 "generalServiceAdditions0r0c0" (know [isUe] ++ on ueKeepsSnpnNetworks [forbiddenSnpnsPerAccess, keepsSnpnListsInBothModes] ++ ends)
  ++ story 1100 "generalServiceAdditions0r0c1" (know [isUe, credentialsOrEquivalent] ++ on ueKeepsSnpnNetworks [forbiddenSnpnsPerAccess, keepsSnpnListsInBothModes, forbiddenSnpnsPerEntry] ++ ends)
  ++ story 1200 "generalServiceAdditions0r0c2" (know [isUe, NetworkSelection.supportsOnboarding] ++ on ueKeepsSnpnNetworks [forbiddenSnpnsPerAccess, keepsSnpnListsInBothModes, forbiddenSnpnsForOnboarding] ++ ends)
  ++ story 1300 "generalServiceAdditions0r0c3" (know [isUe, canLocalizedSnpn] ++ on ueKeepsSnpnNetworks [forbiddenSnpnsPerAccess, keepsSnpnListsInBothModes, forbiddenSnpnsForLocalized] ++ ends)
  ++ story 1400 "generalServiceAdditions0r1c0" (know [isUe] ++ on ueKeepsSnpnAreas [areaListsPerSnpn] ++ ends)
  ++ story 1500 "generalServiceAdditions0r1c1" (know [isUe, credentialsOrEquivalent] ++ on ueKeepsSnpnAreas [areaListsPerSnpn, areaListsPerEntry] ++ ends)
  ++ story 1600 "generalServiceAdditions0r2c0" (know [isUe, saidPmicSupported] ++ on portDataToSend [sendsPmicByUe, sendsPmicByNetwork] ++ ends)
  ++ story 1700 "generalServiceAdditions0r3c0" (know [isNetwork, saidPmicSupported] ++ on portDataToSend [sendsPmicByUe, sendsPmicByNetwork] ++ ends)

def generalServiceAdditions0Subject : Subject where
  title := "More demands on SNPNs, time sensitive communication, UAS, satellite access and network sharing (24.501 4.14 to 4.29), part 1"
  members := [⟨managesForbiddenSnpns.watch⟩, ⟨managesForbiddenAreasOfSnpns.watch⟩, ⟨ueSendsPmicByModification.watch⟩, ⟨smfSendsPmicByModification.watch⟩]
  scenario := generalServiceAdditions0Scenario
  together := Or.inr (by decide +kernel)

def generalServiceAdditions1Scenario : List Event :=
  story 1000 "generalServiceAdditions1r0c0" (know [isNetwork] ++ on nwUuaaFeatures [nwSupportsUuaaSm] ++ ends)
  ++ story 1100 "generalServiceAdditions1r1c0" (know [isNetwork] ++ lack [uuaaDoneWithUss] ++ on nwOpensUasConnectivity [] [opensUasConnectivity] ++ ends)
  ++ story 1200 "generalServiceAdditions1r2c0" (know [isNetwork] ++ lack [pairingAuthorized] ++ on nwOpensC2 [] [opensC2Plane] ++ ends)
  ++ story 1300 "generalServiceAdditions1r3c0" (know [isNetwork] ++ on satelliteTimerInUse [] [calculatesItAgain] ++ ends)

def generalServiceAdditions1Subject : Subject where
  title := "More demands on SNPNs, time sensitive communication, UAS, satellite access and network sharing (24.501 4.14 to 4.29), part 2"
  members := [⟨networkSupportsUuaaSm.watch⟩, ⟨noUasBeforeUuaa.watch⟩, ⟨noC2BeforePairing.watch⟩, ⟨networkKeepsSatelliteTimer.watch⟩]
  scenario := generalServiceAdditions1Scenario
  together := Or.inr (by decide +kernel)

def generalServiceAdditions2Scenario : List Event :=
  story 1000 "generalServiceAdditions2r0c0" (know [isNetwork, servingIsHome] ++ on hostingAmfWantsSmf [selectsSmfByBothSlices] ++ ends)

def generalServiceAdditions2Subject : Subject where
  title := "More demands on SNPNs, time sensitive communication, UAS, satellite access and network sharing (24.501 4.14 to 4.29), part 3"
  members := [⟨hostingAmfSelectsSmf.watch⟩]
  scenario := generalServiceAdditions2Scenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
