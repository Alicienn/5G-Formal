import FiveG.NetworkSelection.Events
import FiveG.Nas.Registration.Vocabulary
import FiveG.Nas.General.Vocabulary

/-! More demands on SNPNs, time sensitive communication, UAS, satellite access and network sharing (24.501 4.14 to 4.29) -/
namespace FiveG.Nas

def ueKeepsSnpnNetworks := genCause "the UE in SNPN access operation mode manages its lists of forbidden SNPNs"
def credentialsOrEquivalent := fact "supporting access to an SNPN using credentials from a credentials holder, equivalent SNPNs, or both"
def forbiddenSnpnsPerAccess := genDeed "manages, instead of the forbidden PLMN lists, a list of permanently and a list of temporarily forbidden SNPNs for each access type apart"
def forbiddenSnpnsPerEntry := genDeed "manages these two lists for each entry of the list of subscriber data and, if it supports credentials from a credentials holder, for the PLMN subscription"
def forbiddenSnpnsForOnboarding := genDeed "manages two additional lists, of permanently and of temporarily forbidden SNPNs, for onboarding services"
def forbiddenSnpnsForLocalized := genDeed "manages two additional lists, of permanently and of temporarily forbidden SNPNs, for access for localized services, for each entry of the list of subscriber data and for the PLMN subscription, for 3GPP access only"
def keepsSnpnListsInBothModes := genDeed "maintains these lists when the SNPN access operation mode is activated and when it is deactivated"
def ueKeepsSnpnAreas := genCause "the UE in SNPN access operation mode manages its lists of 5GS forbidden tracking areas"
def areaListsPerSnpn := genDeed "manages a list for roaming and one for regional provision of service for each SNPN"
def areaListsPerEntry := genDeed "manages these two lists of areas for each entry of the list of subscriber data and, if it supports credentials from a credentials holder, for the PLMN subscription"
def portDataToSend := genCause "a port management information container is to be sent for an established PDU session"
def saidPmicSupported := fact "on a PDU session at whose establishment the UE said that it supports the transfer of port management information containers"
def sendsPmicByUe := genDeed "sends the container by a UE-requested PDU session modification"
def sendsPmicByNetwork := genDeed "sends the container by a network-requested PDU session modification"
def nwUuaaFeatures := genCause "a network offers UAS services"
def nwSupportsUuaaSm := genDeed "supports the UUAA-SM procedure"
def nwOpensUasConnectivity := genCause "the network is asked for the connectivity of UAS services"
def uuaaDoneWithUss := fact "one where the UUAA of this UE with the USS succeeded"
def opensUasConnectivity := genDeed "establishes the connectivity for UAS services"
def nwOpensC2 := genCause "the network is asked for user plane connectivity for C2 communication"
def pairingAuthorized := fact "one where the USS authorized the pairing of UAV and UAV-C"
def opensC2Plane := genDeed "enables the user plane connectivity for C2 communication"
def satelliteTimerInUse := genCause "the network uses a NAS timer value that it calculated, at the start of a NAS procedure, for access via a satellite NG-RAN cell"
def calculatesItAgain := genDeed "calculates this value again before the procedure is completed, restarted or aborted"
def hostingAmfWantsSmf := genCause "the AMF of the hosting operator, in indirect network sharing, handles a UE-requested PDU session establishment"
def servingIsHome := fact "one whose serving PLMN is the HPLMN or an EHPLMN of the UE"
def selectsSmfByBothSlices := genDeed "selects the SMF with the S-NSSAI of the hosting operator that it determined and the corresponding S-NSSAI of the participating operator"

def managesForbiddenSnpnsCases : List StepCase :=
  [([], [], [forbiddenSnpnsPerAccess, keepsSnpnListsInBothModes]),
   ([credentialsOrEquivalent], [], [forbiddenSnpnsPerEntry]),
   ([NetworkSelection.supportsOnboarding], [], [forbiddenSnpnsForOnboarding]),
   ([canLocalizedSnpn], [], [forbiddenSnpnsForLocalized])]

/-- In SNPN access operation mode, the UE manages permanently and temporarily forbidden SNPNs in lists of their own for each access type, instead of forbidden PLMNs; for each entry of the list of subscriber data or PLMN subscription, if it supports credentials from a credentials holder or equivalent SNPNs; with additional lists for onboarding services and for localized services, if it supports these. It keeps the lists across activation and deactivation of the mode. -/
abbrev managesForbiddenSnpns : Rule (Step ueKeepsSnpnNetworks) where
  sources := [⟨"24.501", "4.14.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase managesForbiddenSnpnsCases
  demands x := x.done = true
  respected := { facts := [], deed := forbiddenSnpnsPerAccess, done := true }
  broken := { facts := [], deed := forbiddenSnpnsPerAccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def managesForbiddenSnpns.watch : Watch managesForbiddenSnpns where read := fun es => onlyAbout (managesForbiddenSnpnsCases.flatMap (·.2.2)) (ueSteps ueKeepsSnpnNetworks .whole es)

def managesForbiddenAreasOfSnpnsCases : List StepCase :=
  [([], [], [areaListsPerSnpn]),
   ([credentialsOrEquivalent], [], [areaListsPerEntry])]

/-- In SNPN access operation mode, the UE manages its lists of 5GS forbidden tracking areas for roaming and for regional provision of service for each SNPN and, if it supports credentials from a credentials holder or equivalent SNPNs, for each entry of the list of subscriber data or PLMN subscription. -/
abbrev managesForbiddenAreasOfSnpns : Rule (Step ueKeepsSnpnAreas) where
  sources := [⟨"24.501", "4.14.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase managesForbiddenAreasOfSnpnsCases
  demands x := x.done = true
  respected := { facts := [], deed := areaListsPerSnpn, done := true }
  broken := { facts := [], deed := areaListsPerSnpn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def managesForbiddenAreasOfSnpns.watch : Watch managesForbiddenAreasOfSnpns where read := fun es => onlyAbout (managesForbiddenAreasOfSnpnsCases.flatMap (·.2.2)) (ueSteps ueKeepsSnpnAreas .whole es)

def ueSendsPmicByModificationCases : List StepCase :=
  [([saidPmicSupported], [], [sendsPmicByUe])]

/-- On a PDU session at whose establishment it said that it supports the transfer of port management information containers, the UE sends them by UE-requested PDU session modifications. -/
abbrev ueSendsPmicByModification : Rule (Step portDataToSend) where
  sources := [⟨"24.501", "4.15.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueSendsPmicByModificationCases
  demands x := x.done = true
  respected := { facts := [(saidPmicSupported, true)], deed := sendsPmicByUe, done := true }
  broken := { facts := [(saidPmicSupported, true)], deed := sendsPmicByUe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueSendsPmicByModification.watch : Watch ueSendsPmicByModification where read := fun es => onlyAbout (ueSendsPmicByModificationCases.flatMap (·.2.2)) (ueSteps portDataToSend .whole es)

def smfSendsPmicByModificationCases : List StepCase :=
  [([saidPmicSupported], [], [sendsPmicByNetwork])]

/-- On such a PDU session, the SMF sends port management information containers by network-requested PDU session modifications. -/
abbrev smfSendsPmicByModification : Rule (Step portDataToSend) where
  sources := [⟨"24.501", "4.15.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfSendsPmicByModificationCases
  demands x := x.done = true
  respected := { facts := [(saidPmicSupported, true)], deed := sendsPmicByNetwork, done := true }
  broken := { facts := [(saidPmicSupported, true)], deed := sendsPmicByNetwork, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfSendsPmicByModification.watch : Watch smfSendsPmicByModification where read := fun es => onlyAbout (smfSendsPmicByModificationCases.flatMap (·.2.2)) (networkSteps portDataToSend .whole es)

def networkSupportsUuaaSmCases : List StepCase :=
  [([], [], [nwSupportsUuaaSm])]

/-- A network that offers UAS services supports UUAA-SM. -/
abbrev networkSupportsUuaaSm : Rule (Step nwUuaaFeatures) where
  sources := [⟨"24.501", "4.22.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.inCase networkSupportsUuaaSmCases
  demands x := x.done = true
  respected := { facts := [], deed := nwSupportsUuaaSm, done := true }
  broken := { facts := [], deed := nwSupportsUuaaSm, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkSupportsUuaaSm.watch : Watch networkSupportsUuaaSm where read := fun es => onlyAbout (networkSupportsUuaaSmCases.flatMap (·.2.2)) (networkSteps nwUuaaFeatures .whole es)

def noUasBeforeUuaaCases : List StepCase :=
  [([], [uuaaDoneWithUss], [opensUasConnectivity])]

/-- The network establishes no connectivity for UAS services before the UUAA of the UE with the USS has succeeded. -/
abbrev noUasBeforeUuaa : Rule (Step nwOpensUasConnectivity) where
  sources := [⟨"24.501", "4.22.2"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.inCase noUasBeforeUuaaCases
  demands x := x.done = false
  respected := { facts := [(uuaaDoneWithUss, false)], deed := opensUasConnectivity, done := false }
  broken := { facts := [(uuaaDoneWithUss, false)], deed := opensUasConnectivity, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUasBeforeUuaa.watch : Watch noUasBeforeUuaa where read := fun es => onlyAbout (noUasBeforeUuaaCases.flatMap (·.2.2)) (networkSteps nwOpensUasConnectivity .whole es)

def noC2BeforePairingCases : List StepCase :=
  [([], [pairingAuthorized], [opensC2Plane])]

/-- The network does not enable the user plane connectivity for C2 communication before the USS has authorized the pairing of UAV and UAV-C. -/
abbrev noC2BeforePairing : Rule (Step nwOpensC2) where
  sources := [⟨"24.501", "4.22.3"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.inCase noC2BeforePairingCases
  demands x := x.done = false
  respected := { facts := [(pairingAuthorized, false)], deed := opensC2Plane, done := false }
  broken := { facts := [(pairingAuthorized, false)], deed := opensC2Plane, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noC2BeforePairing.watch : Watch noC2BeforePairing where read := fun es => onlyAbout (noC2BeforePairingCases.flatMap (·.2.2)) (networkSteps nwOpensC2 .whole es)

def networkKeepsSatelliteTimerCases : List StepCase :=
  [([], [], [calculatesItAgain])]

/-- The AMF and the SMF do not calculate again, before the procedure is completed, restarted or aborted, the NAS timer value that they calculated at its start for access via a satellite NG-RAN cell. -/
abbrev networkKeepsSatelliteTimer : Rule (Step satelliteTimerInUse) where
  sources := [⟨"24.501", "4.23.3"⟩, ⟨"24.501", "4.23.4"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.inCase networkKeepsSatelliteTimerCases
  demands x := x.done = false
  respected := { facts := [], deed := calculatesItAgain, done := false }
  broken := { facts := [], deed := calculatesItAgain, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkKeepsSatelliteTimer.watch : Watch networkKeepsSatelliteTimer where read := fun es => onlyAbout (networkKeepsSatelliteTimerCases.flatMap (·.2.2)) (networkSteps satelliteTimerInUse .whole es)

def hostingAmfSelectsSmfCases : List StepCase :=
  [([servingIsHome], [], [selectsSmfByBothSlices])]

/-- When the serving PLMN is the HPLMN or an EHPLMN of the UE, the AMF of the hosting operator selects the SMF with the hosting S-NSSAI that it determined and the corresponding participating S-NSSAI. -/
abbrev hostingAmfSelectsSmf : Rule (Step hostingAmfWantsSmf) where
  sources := [⟨"24.501", "4.29"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase hostingAmfSelectsSmfCases
  demands x := x.done = true
  respected := { facts := [(servingIsHome, true)], deed := selectsSmfByBothSlices, done := true }
  broken := { facts := [(servingIsHome, true)], deed := selectsSmfByBothSlices, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hostingAmfSelectsSmf.watch : Watch hostingAmfSelectsSmf where read := fun es => onlyAbout (hostingAmfSelectsSmfCases.flatMap (·.2.2)) (networkSteps hostingAmfWantsSmf .whole es)

end FiveG.Nas
