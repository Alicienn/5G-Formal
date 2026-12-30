import FiveG.NrIdle.Reading

/-! What the UE does in RRC_IDLE and RRC_INACTIVE beside choosing a cell: networks, registration, RNA update, sidelink, MICO mode, access restrictions (38.304 4, 5.3.0, 5.3.2, 5.4, 5.5). -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Nas

/-! ## Networks and registration -/

/-- When the UE is switched on, NAS selects a PLMN or an SNPN. -/
abbrev networkSelectedAtSwitchOn : Rule (IdleDeed [selectsNetwork]) where
  sources := [⟨"38.304", "4.1"⟩, ⟨"23.122", "2"⟩]
  strength := .must
  actors := ["NAS"]
  applies x := x.is switchedOn
  demands x := x.done = true
  respected := { deed := selectsNetwork, known := [switchedOn] }
  broken := { deed := selectsNetwork, done := false, known := [switchedOn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkSelectedAtSwitchOn.watch : Watch networkSelectedAtSwitchOn where read := occasions [selectsNetwork]

/-- A UE in RRC_INACTIVE goes to RRC_IDLE when it selects a new PLMN or SNPN, and when it reselects a cell of another RAT. -/
abbrev newNetworkOrRatMeansIdle : Rule (IdleDeed [entersRrcIdle]) where
  sources := [⟨"38.304", "4.1"⟩, ⟨"38.304", "5.2.4.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is inactive ∧ (x.is networkSelectedAnew ∨ x.is ratReselected)
  demands x := x.done = true
  respected := { deed := entersRrcIdle, known := [networkSelectedAnew, inactive] }
  broken := { deed := entersRrcIdle, done := false, known := [networkSelectedAnew, inactive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newNetworkOrRatMeansIdle.watch : Watch newNetworkOrRatMeansIdle where read := occasions [entersRrcIdle]

/-- NAS provides to AS the list of equivalent PLMNs, or of equivalent SNPNs, if it has one. -/
abbrev equivalentsProvided : Rule (IdleDeed [providesEquivalents]) where
  sources := [⟨"38.304", "4.1"⟩, ⟨"38.304", "4.2"⟩]
  strength := .must
  actors := ["NAS"]
  applies x := x.is hasEquivalents
  demands x := x.done = true
  respected := { deed := providesEquivalents, known := [hasEquivalents] }
  broken := { deed := providesEquivalents, done := false, known := [hasEquivalents] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equivalentsProvided.watch : Watch equivalentsProvided where read := occasions [providesEquivalents]

/-- NAS may set the RATs associated with the PLMN or SNPN that it has selected, and control so in which RATs the cell is selected. -/
abbrev ratsMayBeSet : Rule (IdleDeed [setsAssociatedRats]) where
  sources := [⟨"38.304", "4.1"⟩, ⟨"38.304", "4.2"⟩, ⟨"38.304", "5.2.1"⟩]
  strength := .may
  actors := ["NAS"]
  applies x := x.is networkSelectedAnew
  demands x := x.done = true
  respected := { deed := setsAssociatedRats, known := [networkSelectedAnew] }
  broken := { deed := setsAssociatedRats, done := false, known := [networkSelectedAnew] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ratsMayBeSet.watch : Watch ratsMayBeSet where read := occasions [setsAssociatedRats]

/-- If necessary, the UE registers its presence in the tracking area of the chosen cell by a NAS registration procedure. In eCall inactive state it does not. -/
abbrev registersInChosenCell : Rule (IdleDeed [registers]) where
  sources := [⟨"38.304", "4.1"⟩, ⟨"23.122", "2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is cellChosen ∧ x.is registrationNecessary ∧ ¬ x.is onlyServicesWithoutRegistration ∧ ¬ x.is eCallInactive
  demands x := x.done = true
  respected := { deed := registers, known := [cellChosen, registrationNecessary] }
  broken := { deed := registers, done := false, known := [cellChosen, registrationNecessary] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersInChosenCell.watch : Watch registersInChosenCell where read := occasions [registers]

/-- The UE performs location registration when it has reselected onto a cell that does not belong to a tracking area to which it is registered. In eCall inactive state it does not. -/
abbrev registersOutsideAreas : Rule (IdleDeed [registers]) where
  sources := [⟨"38.304", "4.1"⟩, ⟨"23.122", "2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is cellReselected ∧ ¬ x.is inTaiList ∧ ¬ x.is onlyServicesWithoutRegistration ∧ ¬ x.is eCallInactive
  demands x := x.done = true
  respected := { deed := registers, known := [cellReselected] }
  broken := { deed := registers, done := false, known := [cellReselected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersOutsideAreas.watch : Watch registersOutsideAreas where read := occasions [registers]

/-- A UE that is only capable of services that need no registration does not register. -/
abbrev noRegistrationWithoutNeed : Rule (IdleDeed [registers]) where
  sources := [⟨"38.304", "4.1"⟩, ⟨"23.122", "2"⟩, ⟨"23.122", "4.4.3.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is onlyServicesWithoutRegistration
  demands x := x.done = false
  respected := { deed := registers, done := false, known := [onlyServicesWithoutRegistration] }
  broken := { deed := registers, known := [onlyServicesWithoutRegistration] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRegistrationWithoutNeed.watch : Watch noRegistrationWithoutNeed where read := occasions [registers]

/-- When the location registration succeeds, the selected PLMN or SNPN becomes the registered one. -/
abbrev selectedBecomesRegistered : Rule (IdleDeed [takesSelectedAsRegistered]) where
  sources := [⟨"38.304", "4.1"⟩, ⟨"23.122", "4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (registrationSucceeds .gpp)
  demands x := x.done = true
  respected := { deed := takesSelectedAsRegistered, known := [(registrationSucceeds .gpp)] }
  broken := { deed := takesSelectedAsRegistered, done := false, known := [(registrationSucceeds .gpp)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectedBecomesRegistered.watch : Watch selectedBecomesRegistered where read := occasions [takesSelectedAsRegistered]

/-- In RRC_INACTIVE, the UE performs an RNA update periodically, and when the cell that it selects or reselects does not belong to the configured RNA. An L2 U2N Remote UE does so when the new serving cell of its L2 U2N Relay UE does not belong to its RNA. -/
abbrev rnaUpdateWhenDue : Rule (IdleDeed [rnaUpdate]) where
  sources := [⟨"38.304", "4.1"⟩, ⟨"38.304", "4.2"⟩, ⟨"38.304", "5.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is inactive ∧ (x.is rnauPeriod ∨ (¬ x.is inConfiguredRna ∧ ((¬ x.is l2RemoteUe ∧ (x.is cellChosen ∨ x.is cellReselected)) ∨ (x.is l2RemoteUe ∧ x.is relayCellChanges))))
  demands x := x.done = true
  respected := { deed := rnaUpdate, known := [rnauPeriod, inactive] }
  broken := { deed := rnaUpdate, done := false, known := [rnauPeriod, inactive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rnaUpdateWhenDue.watch : Watch rnaUpdateWhenDue where read := occasions [rnaUpdate]

/-- The RNA update is only applicable in RRC_INACTIVE. -/
abbrev rnaUpdateOnlyInactive : Rule (IdleDeed [rnaUpdate]) where
  sources := [⟨"38.304", "4.1"⟩, ⟨"38.304", "5.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.is inactive
  respected := { deed := rnaUpdate, known := [inactive] }
  broken := { deed := rnaUpdate }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rnaUpdateOnlyInactive.watch : Watch rnaUpdateOnlyInactive where read := occasions [rnaUpdate]

/-- If necessary, the UE searches for higher priority PLMNs at the regular intervals of 23.122. -/
abbrev searchesHigherPriorityNetworks : Rule (IdleDeed [searchesHigherPriorityPlmn]) where
  sources := [⟨"38.304", "4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is higherPrioritySearchDue
  demands x := x.done = true
  respected := { deed := searchesHigherPriorityPlmn, known := [higherPrioritySearchDue] }
  broken := { deed := searchesHigherPriorityPlmn, done := false, known := [higherPrioritySearchDue] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchesHigherPriorityNetworks.watch : Watch searchesHigherPriorityNetworks where read := occasions [searchesHigherPriorityPlmn]

/-- For a UE that does not operate in SNPN access mode, NAS may trigger a search of available CAGs, to support a manual CAG selection. -/
abbrev nasMayAskForCags : Rule (IdleDeed [triggersCagSearch]) where
  sources := [⟨"38.304", "4.1"⟩]
  strength := .may
  actors := ["NAS"]
  applies x := ¬ x.is snpnMode
  demands x := x.done = true
  respected := { deed := triggersCagSearch }
  broken := { deed := triggersCagSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasMayAskForCags.watch : Watch nasMayAskForCags where read := occasions [triggersCagSearch]

/-- The search for CAGs serves a phone that selects PLMNs: NAS does not trigger it for a UE that operates in SNPN access mode. -/
abbrev cagSearchOutsideSnpnMode : Rule (IdleDeed [triggersCagSearch]) where
  sources := [⟨"38.304", "4.1"⟩, ⟨"38.304", "4.2"⟩]
  strength := .must
  actors := ["NAS"]
  applies x := x.done = true
  demands x := ¬ x.is snpnMode
  respected := { deed := triggersCagSearch }
  broken := { deed := triggersCagSearch, known := [snpnMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagSearchOutsideSnpnMode.watch : Watch cagSearchOutsideSnpnMode where read := occasions [triggersCagSearch]

/-- NAS may provide the network slices and the NSAG information to be considered during cell reselection. -/
abbrev nasMayGiveSlices : Rule (IdleDeed [providesSlices]) where
  sources := [⟨"38.304", "4.1"⟩]
  strength := .may
  actors := ["NAS"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := providesSlices }
  broken := { deed := providesSlices, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasMayGiveSlices.watch : Watch nasMayGiveSlices where read := occasions [providesSlices]

/-- When the UE loses coverage of the registered PLMN or SNPN: in automatic mode, a new one is selected automatically; in manual mode, the available ones are indicated to the user. -/
abbrev afterLossOfCoverage : Rule (IdleDeed [selectsNetworkAutomatically, indicatesNetworksToUser]) where
  sources := [⟨"38.304", "4.1"⟩, ⟨"23.122", "2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is coverageLost ∧ (((x.deed = selectsNetworkAutomatically) ∧ x.is automaticMode) ∨ ((x.deed = indicatesNetworksToUser) ∧ x.is manualMode))
  demands x := x.done = true
  respected := { deed := selectsNetworkAutomatically, known := [coverageLost, automaticMode] }
  broken := { deed := selectsNetworkAutomatically, done := false, known := [coverageLost, automaticMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def afterLossOfCoverage.watch : Watch afterLossOfCoverage where read := occasions [selectsNetworkAutomatically, indicatesNetworksToUser]

/-- The PLMN or SNPN may be selected automatically or manually. -/
abbrev automaticOrManual : Rule (IdleDeed [selectsNetworkAutomatically, selectsNetworkManually]) where
  sources := [⟨"38.304", "5.1"⟩, ⟨"23.122", "2"⟩, ⟨"23.122", "3.1"⟩, ⟨"23.122", "4.4.1"⟩]
  strength := .may
  actors := ["UE"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := selectsNetworkAutomatically }
  broken := { deed := selectsNetworkAutomatically, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def automaticOrManual.watch : Watch automaticOrManual where read := occasions [selectsNetworkAutomatically, selectsNetworkManually]

/-- The AS reports tracking area information to NAS, here for the cell that it has just selected or reselected. -/
abbrev reportsAreaInformation : Rule (IdleDeed [reportsTrackingArea]) where
  sources := [⟨"38.304", "5.4"⟩, ⟨"38.304", "4.2"⟩]
  strength := .must
  actors := ["AS"]
  applies x := x.is cellChosen ∨ x.is cellReselected
  demands x := x.done = true
  respected := { deed := reportsTrackingArea, known := [cellChosen] }
  broken := { deed := reportsTrackingArea, done := false, known := [cellChosen] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsAreaInformation.watch : Watch reportsAreaInformation where read := occasions [reportsTrackingArea]

/-! ## Sidelink and relays -/

/-- In coverage and out of coverage, the UE may perform NR sidelink communication, V2X sidelink communication, NR sidelink discovery for non-relay operations, and ranging/sidelink positioning. -/
abbrev sidelinkInAndOutOfCoverage : Rule (IdleDeed [nrSidelinkCommunication, v2xSidelinkCommunication, nonRelayDiscovery, rangingPositioning]) where
  sources := [⟨"38.304", "4.1"⟩]
  strength := .may
  actors := ["UE"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := nrSidelinkCommunication }
  broken := { deed := nrSidelinkCommunication, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkInAndOutOfCoverage.watch : Watch sidelinkInAndOutOfCoverage where read := occasions [nrSidelinkCommunication, v2xSidelinkCommunication, nonRelayDiscovery, rangingPositioning]

/-- For relay operations, U2N and U2U Remote UEs and U2U Relay UEs may perform sidelink discovery transmissions in and out of coverage, a U2N Relay UE in coverage. -/
abbrev relayDiscoveryAllowed : Rule (IdleDeed [relayDiscovery]) where
  sources := [⟨"38.304", "4.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is u2nRemoteUe ∨ x.is u2uRemoteUe ∨ x.is u2uRelayUe ∨ (x.is u2nRelayUe ∧ x.is inSidelinkCoverage)
  demands x := x.done = true
  respected := { deed := relayDiscovery, known := [u2nRemoteUe] }
  broken := { deed := relayDiscovery, done := false, known := [u2nRemoteUe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayDiscoveryAllowed.watch : Watch relayDiscoveryAllowed where read := occasions [relayDiscovery]

/-- A U2N Relay UE that is none of the other three makes these transmissions only in coverage. -/
abbrev relayDiscoversInCoverage : Rule (IdleDeed [relayDiscovery]) where
  sources := [⟨"38.304", "4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ x.is u2nRelayUe ∧ ¬ (x.is u2nRemoteUe ∨ x.is u2uRemoteUe ∨ x.is u2uRelayUe)
  demands x := x.is inSidelinkCoverage
  respected := { deed := relayDiscovery, known := [u2nRelayUe, inSidelinkCoverage] }
  broken := { deed := relayDiscovery, known := [u2nRelayUe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayDiscoversInCoverage.watch : Watch relayDiscoversInCoverage where read := occasions [relayDiscovery]

/-- An L2 U2N Remote UE in RRC_IDLE or RRC_INACTIVE may perform all the relevant procedures via the L2 U2N Relay UE, and report to NAS the tracking area information received from its L2 Parent UE. An L2 U2N Remote UE may choose not to perform cell selection and reselection. -/
abbrev remoteUeMayUseItsRelay : Rule (IdleDeed [proceduresViaRelay, areaFromParentUe, skipsCellSelection]) where
  sources := [⟨"38.304", "4.1"⟩, ⟨"38.304", "5.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is l2RemoteUe ∧ ((x.deed = skipsCellSelection) ∨ x.is rrcIdle ∨ x.is inactive)
  demands x := x.done = true
  respected := { deed := skipsCellSelection, known := [l2RemoteUe] }
  broken := { deed := skipsCellSelection, done := false, known := [l2RemoteUe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def remoteUeMayUseItsRelay.watch : Watch remoteUeMayUseItsRelay where read := occasions [proceduresViaRelay, areaFromParentUe, skipsCellSelection]

/-- Leaving out cell selection and reselection is a choice of an L2 U2N Remote UE only; another UE may leave them out only while MICO mode is activated, when it need not perform any idle mode task. Every other UE performs them. -/
abbrev onlyRemoteUeSkipsCellSelection : Rule (IdleDeed [skipsCellSelection]) where
  sources := [⟨"38.304", "4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.is l2RemoteUe = true ∨ x.is Nas.micoMode = true
  respected := { deed := skipsCellSelection, known := [l2RemoteUe] }
  broken := { deed := skipsCellSelection, known := [rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyRemoteUeSkipsCellSelection.watch : Watch onlyRemoteUeSkipsCellSelection where read := occasions [skipsCellSelection]

/-- A UE in RRC_IDLE that fulfils the conditions of 23.287 5.7 to support them in limited service state may perform NR sidelink communication and discovery, and V2X sidelink communication. -/
abbrev sidelinkInLimitedService : Rule (IdleDeed [nrSidelinkCommunication, nrSidelinkDiscovery, v2xSidelinkCommunication]) where
  sources := [⟨"38.304", "4.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is rrcIdle ∧ x.is meetsLimitedSidelink
  demands x := x.done = true
  respected := { deed := nrSidelinkCommunication, known := [meetsLimitedSidelink, rrcIdle] }
  broken := { deed := nrSidelinkCommunication, done := false, known := [meetsLimitedSidelink, rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkInLimitedService.watch : Watch sidelinkInLimitedService where read := occasions [nrSidelinkCommunication, nrSidelinkDiscovery, v2xSidelinkCommunication]

/-! ## MICO mode -/

/-- In RRC_IDLE, upper layers may deactivate the AS layer when MICO mode is activated. -/
abbrev micoMayStopAs : Rule (IdleDeed [deactivatesAs]) where
  sources := [⟨"38.304", "4.1"⟩]
  strength := .may
  actors := ["upper layers"]
  applies x := x.is rrcIdle ∧ x.is Nas.micoMode
  demands x := x.done = true
  respected := { deed := deactivatesAs, known := [Nas.micoMode, rrcIdle] }
  broken := { deed := deactivatesAs, done := false, known := [Nas.micoMode, rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def micoMayStopAs.watch : Watch micoMayStopAs where read := occasions [deactivatesAs]

/-- While MICO mode is activated, the AS configuration is kept, and all running timers continue to run. -/
abbrev micoKeeps : Rule (IdleDeed [keepsAsConfiguration, keepsTimersRunning]) where
  sources := [⟨"38.304", "4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is Nas.micoMode
  demands x := x.done = true
  respected := { deed := keepsAsConfiguration, known := [Nas.micoMode] }
  broken := { deed := keepsAsConfiguration, done := false, known := [Nas.micoMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def micoKeeps.watch : Watch micoKeeps where read := occasions [keepsAsConfiguration, keepsTimersRunning]

/-- While MICO mode is activated, the UE need not perform any idle mode task. -/
abbrev micoMaySkipTasks : Rule (IdleDeed [skipsIdleTasks]) where
  sources := [⟨"38.304", "4.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is Nas.micoMode
  demands x := x.done = true
  respected := { deed := skipsIdleTasks, known := [Nas.micoMode] }
  broken := { deed := skipsIdleTasks, done := false, known := [Nas.micoMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def micoMaySkipTasks.watch : Watch micoMaySkipTasks where read := occasions [skipsIdleTasks]

/-- If a timer expires while MICO mode is activated, the UE may perform the corresponding action immediately. -/
abbrev micoMayActAtOnce : Rule (IdleDeed [expiryAction]) where
  sources := [⟨"38.304", "4.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is Nas.micoMode ∧ x.is expiredDuringMico
  demands x := x.done = true
  respected := { deed := expiryAction, known := [Nas.micoMode, expiredDuringMico] }
  broken := { deed := expiryAction, done := false, known := [Nas.micoMode, expiredDuringMico] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def micoMayActAtOnce.watch : Watch micoMayActAtOnce where read := occasions [expiryAction]

/-- If a timer has expired while MICO mode was activated and the corresponding action is still to be done, the UE performs it at the latest when MICO mode is deactivated. -/
abbrev micoActsAtTheEnd : Rule (IdleDeed [expiryAction]) where
  sources := [⟨"38.304", "4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is micoEnds ∧ x.is expiredDuringMico
  demands x := x.done = true
  respected := { deed := expiryAction, known := [micoEnds, expiredDuringMico] }
  broken := { deed := expiryAction, done := false, known := [micoEnds, expiredDuringMico] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def micoActsAtTheEnd.watch : Watch micoActsAtTheEnd where read := occasions [expiryAction]

/-- When MICO mode is deactivated, the UE performs all idle mode tasks. -/
abbrev micoEndsAndTasksResume : Rule (IdleDeed [allIdleTasks]) where
  sources := [⟨"38.304", "4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is micoEnds
  demands x := x.done = true
  respected := { deed := allIdleTasks, known := [micoEnds] }
  broken := { deed := allIdleTasks, done := false, known := [micoEnds] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def micoEndsAndTasksResume.watch : Watch micoEndsAndTasksResume where read := occasions [allIdleTasks]

/-! ## Access restrictions -/

/-- Unified Access Control does not apply to IAB-MTs and NCR-MTs. -/
abbrev noAccessControlForIabAndNcr : Rule (IdleDeed [accessControl, appliesAccessControl]) where
  sources := [⟨"38.304", "5.3.0"⟩]
  strength := .must
  actors := ["IAB-MT", "NCR-MT"]
  applies x := x.is iabNode ∨ x.is ncrMt
  demands x := x.done = false
  respected := { deed := accessControl, done := false, known := [iabNode] }
  broken := { deed := accessControl, known := [iabNode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAccessControlForIabAndNcr.watch : Watch noAccessControlForIabAndNcr where read := occasions [accessControl, appliesAccessControl]

/-- Unified Access Control allows to prevent selected access categories or identities from sending initial access messages, for load control. -/
abbrev loadControlAllowed : Rule (IdleDeed [preventsInitialAccess]) where
  sources := [⟨"38.304", "5.3.0"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := preventsInitialAccess }
  broken := { deed := preventsInitialAccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def loadControlAllowed.watch : Watch loadControlAllowed where read := occasions [preventsInitialAccess]

/-- The UE ignores the access restrictions of Access Categories and Identities for cell reselection, and a change of them does not trigger a reselection. -/
abbrev restrictionsDoNotReselect : Rule (IdleDeed [restrictionInReselection, reselectionForRestriction]) where
  sources := [⟨"38.304", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.done = false
  respected := { deed := restrictionInReselection, done := false }
  broken := { deed := restrictionInReselection }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictionsDoNotReselect.watch : Watch restrictionsDoNotReselect where read := occasions [restrictionInReselection, reselectionForRestriction]

/-- The UE considers the access restrictions of Access Categories and Identities for access attempts initiated by NAS and for RNA updates. -/
abbrev restrictionsForAccess : Rule (IdleDeed [appliesAccessControl]) where
  sources := [⟨"38.304", "5.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is accessAttempt ∧ ¬ x.is iabNode ∧ ¬ x.is ncrMt
  demands x := x.done = true
  respected := { deed := appliesAccessControl, known := [accessAttempt] }
  broken := { deed := appliesAccessControl, done := false, known := [accessAttempt] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictionsForAccess.watch : Watch restrictionsForAccess where read := occasions [appliesAccessControl]

/-- An L2 U2N Relay UE need not perform Unified Access Control because of an access attempt of its U2N Remote UE. -/
abbrev relayNeedNotControl : Rule (IdleDeed [accessControl]) where
  sources := [⟨"38.304", "5.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is l2RelayUe ∧ x.is relayedAccessAttempt
  demands x := x.done = false
  respected := { deed := accessControl, done := false, known := [relayedAccessAttempt, l2RelayUe] }
  broken := { deed := accessControl, known := [relayedAccessAttempt, l2RelayUe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayNeedNotControl.watch : Watch relayNeedNotControl where read := occasions [accessControl]

/-! ## What another document says -/

/-- PLMN selection, cell selection criteria and procedures in E-UTRA are as 36.304 says; measurements for cell selection and reselection as 38.133 says; the NAS part of location registration as 23.122 says; and what a UE in RRC_INACTIVE does when it reselects to another RAT as 38.331 says. -/
abbrev elsewhereSpecified : Rule (IdleDeed [follows plmnSelectionEutra "36.304", follows cellSelectionEutra "36.304", follows reselectionMeasurements "38.133", follows nasLocationRegistration "23.122", follows otherRatFromInactive "38.331"]) where
  sources := [⟨"38.304", "5.1.1.3"⟩, ⟨"38.304", "5.2.3.3"⟩, ⟨"38.304", "5.2.1"⟩, ⟨"38.304", "5.4"⟩, ⟨"38.304", "5.2.4.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.deed = (follows otherRatFromInactive "38.331")) ∨ (x.is inactive ∧ x.is ratReselected)
  demands x := x.done = true
  respected := { deed := follows plmnSelectionEutra "36.304" }
  broken := { deed := follows plmnSelectionEutra "36.304", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elsewhereSpecified.watch : Watch elsewhereSpecified where read := occasions [follows plmnSelectionEutra "36.304", follows cellSelectionEutra "36.304", follows reselectionMeasurements "38.133", follows nasLocationRegistration "23.122", follows otherRatFromInactive "38.331"]

/-- One UE for each rule above, in the same order: an occasion for the rule, and what the UE makes of it. -/
def overviewScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.cause, switchedOn), (.deed, selectsNetwork)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, inactive), (.cause, networkSelectedAnew), (.deed, entersRrcIdle)] ++
  story 8 "ue 3" [(.fact, isUe), (.fact, hasEquivalents), (.deed, providesEquivalents)] ++
  story 11 "ue 4" [(.fact, isUe), (.cause, networkSelectedAnew), (.deed, setsAssociatedRats)] ++
  story 14 "ue 5" [(.fact, isUe), (.fact, registrationNecessary), (.cause, cellChosen), (.deed, registers)] ++
  story 18 "ue 6" [(.fact, isUe), (.cause, cellReselected), (.deed, registers)] ++
  story 21 "ue 7" [(.fact, isUe), (.fact, onlyServicesWithoutRegistration), (.omission, registers)] ++
  story 24 "ue 8" [(.fact, isUe), (.cause, registrationSucceeds .gpp), (.deed, takesSelectedAsRegistered)] ++
  story 27 "ue 9" [(.fact, isUe), (.fact, inactive), (.cause, rnauPeriod), (.deed, rnaUpdate)] ++
  story 31 "ue 10" [(.fact, isUe), (.fact, inactive), (.deed, rnaUpdate)] ++
  story 34 "ue 11" [(.fact, isUe), (.cause, higherPrioritySearchDue), (.deed, searchesHigherPriorityPlmn)] ++
  story 37 "ue 12" [(.fact, isUe), (.deed, triggersCagSearch)] ++
  story 39 "ue 13" [(.fact, isUe), (.deed, providesSlices)] ++
  story 41 "ue 14" [(.fact, isUe), (.fact, automaticMode), (.cause, coverageLost), (.deed, selectsNetworkAutomatically)] ++
  story 45 "ue 15" [(.fact, isUe), (.deed, selectsNetworkAutomatically)] ++
  story 47 "ue 16" [(.fact, isUe), (.cause, cellChosen), (.deed, reportsTrackingArea)] ++
  story 50 "ue 17" [(.fact, isUe), (.deed, nrSidelinkCommunication)] ++
  story 52 "ue 18" [(.fact, isUe), (.fact, u2nRemoteUe), (.deed, relayDiscovery)] ++
  story 9000 "ue 90" [(.fact, isUe), (.fact, u2nRelayUe), (.fact, inSidelinkCoverage), (.deed, relayDiscovery)] ++
  story 55 "ue 19" [(.fact, isUe), (.fact, l2RemoteUe), (.deed, skipsCellSelection)] ++
  story 58 "ue 20" [(.fact, isUe), (.fact, meetsLimitedSidelink), (.fact, rrcIdle), (.deed, nrSidelinkCommunication)] ++
  story 62 "ue 21" [(.fact, isUe), (.fact, Nas.micoMode), (.fact, rrcIdle), (.deed, deactivatesAs)] ++
  story 66 "ue 22" [(.fact, isUe), (.fact, Nas.micoMode), (.deed, keepsAsConfiguration)] ++
  story 69 "ue 23" [(.fact, isUe), (.fact, Nas.micoMode), (.deed, skipsIdleTasks)] ++
  story 72 "ue 24" [(.fact, isUe), (.fact, Nas.micoMode), (.fact, expiredDuringMico), (.deed, expiryAction)] ++
  story 76 "ue 25" [(.fact, isUe), (.fact, expiredDuringMico), (.cause, micoEnds), (.deed, expiryAction)] ++
  story 80 "ue 26" [(.fact, isUe), (.cause, micoEnds), (.deed, allIdleTasks)] ++
  story 83 "ue 27" [(.fact, isUe), (.fact, iabNode), (.omission, accessControl)] ++
  story 86 "ue 28" [(.fact, isUe), (.deed, preventsInitialAccess)] ++
  story 88 "ue 29" [(.fact, isUe), (.omission, restrictionInReselection)] ++
  story 90 "ue 30" [(.fact, isUe), (.cause, accessAttempt), (.deed, appliesAccessControl)] ++
  story 93 "ue 31" [(.fact, isUe), (.fact, l2RelayUe), (.cause, relayedAccessAttempt), (.omission, accessControl)] ++
  story 97 "ue 32" [(.fact, isUe), (.deed, follows plmnSelectionEutra "36.304")]

def overviewSubject : Subject where
  title := "38.304: networks, registration and what goes on beside the choice of a cell"
  members := [⟨networkSelectedAtSwitchOn.watch⟩, ⟨newNetworkOrRatMeansIdle.watch⟩, ⟨equivalentsProvided.watch⟩, ⟨ratsMayBeSet.watch⟩,
    ⟨registersInChosenCell.watch⟩, ⟨registersOutsideAreas.watch⟩, ⟨noRegistrationWithoutNeed.watch⟩, ⟨selectedBecomesRegistered.watch⟩,
    ⟨rnaUpdateWhenDue.watch⟩, ⟨rnaUpdateOnlyInactive.watch⟩, ⟨searchesHigherPriorityNetworks.watch⟩, ⟨nasMayAskForCags.watch⟩, ⟨cagSearchOutsideSnpnMode.watch⟩,
    ⟨nasMayGiveSlices.watch⟩, ⟨afterLossOfCoverage.watch⟩, ⟨automaticOrManual.watch⟩, ⟨reportsAreaInformation.watch⟩,
    ⟨sidelinkInAndOutOfCoverage.watch⟩, ⟨relayDiscoveryAllowed.watch⟩, ⟨relayDiscoversInCoverage.watch⟩, ⟨remoteUeMayUseItsRelay.watch⟩, ⟨onlyRemoteUeSkipsCellSelection.watch⟩, ⟨sidelinkInLimitedService.watch⟩,
    ⟨micoMayStopAs.watch⟩, ⟨micoKeeps.watch⟩, ⟨micoMaySkipTasks.watch⟩, ⟨micoMayActAtOnce.watch⟩,
    ⟨micoActsAtTheEnd.watch⟩, ⟨micoEndsAndTasksResume.watch⟩, ⟨noAccessControlForIabAndNcr.watch⟩, ⟨loadControlAllowed.watch⟩,
    ⟨restrictionsDoNotReselect.watch⟩, ⟨restrictionsForAccess.watch⟩, ⟨relayNeedNotControl.watch⟩, ⟨elsewhereSpecified.watch⟩]
  scenario := overviewScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
