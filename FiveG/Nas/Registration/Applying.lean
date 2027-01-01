import FiveG.Nas.Registration.UpdateVocabulary

/-! What the UE does with the slicing, steering of roaming, interworking and access information of the REGISTRATION ACCEPT of an initial registration (24.501 5.5.1.2.4) -/
namespace FiveG.Nas

def storesSlicesGivenCases : List StepCase :=
  [([acceptHas "a partially rejected NSSAI"], [], [storesPartlyRejected]),
   ([acceptHas "a partially allowed NSSAI"], [], [storesPartlyAllowed]),
   ([acceptHas "NSAG information"], [], [storesNsagGiven]),
   ([acceptHas "an alternative NSSAI"], [], [storesAlternativeGiven]),
   ([acceptHas "an allowed NSSAI"], [], [storesAllowedGiven]),
   ([acceptHas "an allowed NSSAI", areaAcrossPlmns], [], [storesAllowedForEach]),
   ([acceptHas "a new configured NSSAI"], [], [storesConfiguredGiven])]

/-- The UE stores as 4.6.2.2 says the partially rejected, partially allowed, alternative, allowed and configured NSSAI and the NSAG information received; if the registration area has TAIs of different, equivalent PLMNs, the allowed NSSAI for each of them. -/
abbrev storesSlicesGiven : Rule (Step takesAcceptSlices) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesSlicesGivenCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "a partially rejected NSSAI", true)], deed := storesPartlyRejected, done := true }
  broken := { facts := [(acceptHas "a partially rejected NSSAI", true)], deed := storesPartlyRejected, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesSlicesGiven.watch : Watch storesSlicesGiven where read := fun es => onlyAbout (storesSlicesGivenCases.flatMap (·.2.2)) (ueSteps takesAcceptSlices .whole es)

def takesWithConfiguredCases : List StepCase :=
  [([acceptHas "a new configured NSSAI", acceptHas "new NSSRG information"], [], [storesNssrgGiven]),
   ([acceptHas "a new configured NSSAI"], [acceptHas "new NSSRG information"], [deletesNssrgStored]),
   ([acceptHas "a new configured NSSAI", acceptHas "new S-NSSAI location validity information"], [], [storesLocationsGiven]),
   ([acceptHas "a new configured NSSAI"], [acceptHas "new S-NSSAI location validity information"], [deletesLocationsStored]),
   ([acceptHas "a new configured NSSAI", acceptHas "new S-NSSAI time validity information"], [], [storesTimesGiven]),
   ([acceptHas "a new configured NSSAI"], [acceptHas "new S-NSSAI time validity information"], [deletesTimesStored]),
   ([acceptHas "a new configured NSSAI", acceptHas "an on-demand NSSAI"], [], [storesOnDemandGiven]),
   ([acceptHas "a new configured NSSAI"], [acceptHas "an on-demand NSSAI"], [deletesOnDemandStored]),
   ([runsInactivityOfDeleted], [], [stopsSliceInactivityHere])]

/-- With a new configured NSSAI, the UE stores the NSSRG, location validity and time validity information and the on-demand NSSAI that come with it, and deletes what it had stored of each that does not come. It stops the slice deregistration inactivity timer, if it runs, of an S-NSSAI deleted from the on-demand NSSAI. -/
abbrev takesWithConfigured : Rule (Step takesAcceptSlices) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesWithConfiguredCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "a new configured NSSAI", true), (acceptHas "new NSSRG information", true)], deed := storesNssrgGiven, done := true }
  broken := { facts := [(acceptHas "a new configured NSSAI", true), (acceptHas "new NSSRG information", true)], deed := storesNssrgGiven, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesWithConfigured.watch : Watch takesWithConfigured where read := fun es => onlyAbout (takesWithConfiguredCases.flatMap (·.2.2)) (ueSteps takesAcceptSlices .whole es)

def takesSubscriptionNewsCases : List StepCase :=
  [([acceptHas "the network slicing subscription change"], [], [deletesSlicesElsewhere, removesAreasOfRejected])]

/-- Told that the network slicing subscription changed, the UE deletes the slicing information and the NSSAI inclusion mode of all networks but the current one, and takes out of the forbidden tracking areas for roaming those that are there for an S-NSSAI rejected in the registration area. -/
abbrev takesSubscriptionNews : Rule (Step takesAcceptSlices) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesSubscriptionNewsCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "the network slicing subscription change", true)], deed := deletesSlicesElsewhere, done := true }
  broken := { facts := [(acceptHas "the network slicing subscription change", true)], deed := deletesSlicesElsewhere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesSubscriptionNews.watch : Watch takesSubscriptionNews where read := fun es => onlyAbout (takesSubscriptionNewsCases.flatMap (·.2.2)) (ueSteps takesAcceptSlices .whole es)

def dropsAllowedForNssaaCases : List StepCase :=
  [([acceptHas "the NSSAA to be performed indicator", acceptHas "a pending NSSAI"], [acceptHas "an allowed NSSAI", acceptHas "a partially allowed NSSAI"], [deletesAllowedStored]),
   ([forUpdate, acceptHas "the NSSAA to be performed indicator", acceptHas "a pending NSSAI"], [], [deletesAllowedStored])]

/-- Told that slice-specific authentication and authorization is to be performed, with a pending NSSAI and neither an allowed nor a partially allowed one, the UE deletes its stored allowed NSSAI. -/
abbrev dropsAllowedForNssaa : Rule (Step takesAcceptSlices) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsAllowedForNssaaCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "the NSSAA to be performed indicator", true), (acceptHas "a pending NSSAI", true), (acceptHas "an allowed NSSAI", false), (acceptHas "a partially allowed NSSAI", false)], deed := deletesAllowedStored, done := true }
  broken := { facts := [(acceptHas "the NSSAA to be performed indicator", true), (acceptHas "a pending NSSAI", true), (acceptHas "an allowed NSSAI", false), (acceptHas "a partially allowed NSSAI", false)], deed := deletesAllowedStored, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsAllowedForNssaa.watch : Watch dropsAllowedForNssaa where read := fun es => onlyAbout (dropsAllowedForNssaaCases.flatMap (·.2.2)) (ueSteps takesAcceptSlices .whole es)

def waitsForSlicesCases : List StepCase :=
  [([], [sessionIsEmergency, forUpdate], [startsSessionProcedure]),
   ([], [serviceCaseAllowed, forUpdate], [startsServiceRequest]),
   ([], [transportAllowed, forUpdate], [startsNasTransport])]

/-- With a pending NSSAI but neither an allowed nor a partially allowed one after a REGISTRATION ACCEPT that announced network slice-specific authentication and authorization, the UE waits for one of these two: until then it starts no 5GSM procedure except for emergency services, no service request except for four cases of 5.6.1.1, and no NAS transport except for the payloads that the clause names, which are neither N1 SM information nor service-level-AA information. -/
abbrev waitsForSlices : Rule (Step waitsForAllowedNssai) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase waitsForSlicesCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, false), (sessionIsEmergency, false)], deed := startsSessionProcedure, done := false }
  broken := { facts := [(forUpdate, false), (sessionIsEmergency, false)], deed := startsSessionProcedure, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitsForSlices.watch : Watch waitsForSlices where read := fun es => onlyAbout (waitsForSlicesCases.flatMap (·.2.2)) (ueSteps waitsForAllowedNssai .whole es)

def settlesInclusionModeCases : List StepCase :=
  [([acceptHas "an NSSAI inclusion mode"], [], [usesModeGiven]),
   ([modeStored], [acceptHas "an NSSAI inclusion mode"], [usesModeStored]),
   ([over .gpp], [acceptHas "an NSSAI inclusion mode", modeStored], [usesModeD]),
   ([overUntrusted], [acceptHas "an NSSAI inclusion mode", modeStored, forUpdate], [usesModeB]),
   ([overTrusted], [acceptHas "an NSSAI inclusion mode", modeStored], [usesModeD]),
   ([forUpdate, overUntrusted], [acceptHas "an NSSAI inclusion mode", modeStored], [usesModeC])]

/-- The UE operates in the NSSAI inclusion mode received; without one, in the mode stored for the network and access type; without either, in mode D over 3GPP access and trusted non-3GPP access, and over untrusted non-3GPP access in mode B at an initial registration (5.5.1.2.4) and in mode C at a registration for mobility and periodic registration update (5.5.1.3.4). -/
abbrev settlesInclusionMode : Rule (Step takesAcceptMode) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase settlesInclusionModeCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "an NSSAI inclusion mode", true)], deed := usesModeGiven, done := true }
  broken := { facts := [(acceptHas "an NSSAI inclusion mode", true)], deed := usesModeGiven, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def settlesInclusionMode.watch : Watch settlesInclusionMode where read := fun es => onlyAbout (settlesInclusionModeCases.flatMap (·.2.2)) (ueSteps takesAcceptMode .whole es)

def settlesWirelineModeCases : List StepCase :=
  [([registersOverWireline], [acceptHas "an NSSAI inclusion mode", modeStored], [usesModeB])]

/-- A 5G-RG that registers over wireline access, with neither, operates in mode B. -/
abbrev settlesWirelineMode : Rule (Step takesAcceptMode) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase settlesWirelineModeCases
  demands x := x.done = true
  respected := { facts := [(registersOverWireline, true), (acceptHas "an NSSAI inclusion mode", false), (modeStored, false)], deed := usesModeB, done := true }
  broken := { facts := [(registersOverWireline, true), (acceptHas "an NSSAI inclusion mode", false), (modeStored, false)], deed := usesModeB, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def settlesWirelineMode.watch : Watch settlesWirelineMode where read := fun es => onlyAbout (settlesWirelineModeCases.flatMap (·.2.2)) (ueSteps takesAcceptMode .whole es)

def settlesCategoriesCases : List StepCase :=
  [([acceptHas "operator-defined access category definitions"], [], [deletesDefinitions]),
   ([acceptHas "operator-defined access category definitions", definitionsNotEmpty], [], [storesDefinitions])]

/-- With the Operator-defined access category definitions IE, the UE deletes the definitions stored for the registered PLMN and stores those received, if there are some. -/
abbrev settlesCategories : Rule (Step takesAcceptCategories) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase settlesCategoriesCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "operator-defined access category definitions", true)], deed := deletesDefinitions, done := true }
  broken := { facts := [(acceptHas "operator-defined access category definitions", true)], deed := deletesDefinitions, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def settlesCategories.watch : Watch settlesCategories where read := fun es => onlyAbout (settlesCategoriesCases.flatMap (·.2.2)) (ueSteps takesAcceptCategories .whole es)

def keepsCategoriesCases : List StepCase :=
  [([], [acceptHas "operator-defined access category definitions"], [deletesDefinitions])]

/-- Without the Operator-defined access category definitions IE, the UE does not delete the definitions that it has stored for the registered PLMN. -/
abbrev keepsCategories : Rule (Step takesAcceptCategories) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsCategoriesCases
  demands x := x.done = false
  respected := { facts := [(acceptHas "operator-defined access category definitions", false)], deed := deletesDefinitions, done := false }
  broken := { facts := [(acceptHas "operator-defined access category definitions", false)], deed := deletesDefinitions, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsCategories.watch : Watch keepsCategories where read := fun es => onlyAbout (keepsCategoriesCases.flatMap (·.2.2)) (ueSteps takesAcceptCategories .whole es)

def choosesRegistrationModeCases : List StepCase :=
  [([supportsS1, acceptHas "interworking without N26 not supported"], [], [worksSingle]),
   ([supportsS1, acceptHas "interworking without N26 supported"], [dualCapable], [worksSingle]),
   ([acceptHas "interworking without N26 not supported"], [], [storesInterworking]),
   ([acceptHas "interworking without N26 supported"], [], [storesInterworking])]

/-- A UE that supports S1 mode operates in single-registration mode if interworking without N26 is not supported, or if it is and the UE supports only this mode. It stores the indicator as valid in the PLMN and its equivalents. -/
abbrev choosesRegistrationMode : Rule (Step takesAcceptInterworking) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase choosesRegistrationModeCases
  demands x := x.done = true
  respected := { facts := [(supportsS1, true), (acceptHas "interworking without N26 not supported", true)], deed := worksSingle, done := true }
  broken := { facts := [(supportsS1, true), (acceptHas "interworking without N26 not supported", true)], deed := worksSingle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def choosesRegistrationMode.watch : Watch choosesRegistrationMode where read := fun es => onlyAbout (choosesRegistrationModeCases.flatMap (·.2.2)) (ueSteps takesAcceptInterworking .whole es)

def mayWorkDualCases : List StepCase :=
  [([supportsS1, acceptHas "interworking without N26 supported", dualCapable], [], [worksDual])]

/-- If interworking without N26 is supported, a UE that supports S1 mode and dual-registration mode may operate in dual-registration mode. -/
abbrev mayWorkDual : Rule (Step takesAcceptInterworking) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayWorkDualCases
  demands x := x.done = true
  respected := { facts := [(supportsS1, true), (acceptHas "interworking without N26 supported", true), (dualCapable, true)], deed := worksDual, done := true }
  broken := { facts := [(supportsS1, true), (acceptHas "interworking without N26 supported", true), (dualCapable, true)], deed := worksDual, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayWorkDual.watch : Watch mayWorkDual where read := fun es => onlyAbout (mayWorkDualCases.flatMap (·.2.2)) (ueSteps takesAcceptInterworking .whole es)

def tellsUpperLayersAtAcceptCases : List StepCase :=
  [([canImsVoice], [], [tellsImsAndEmergency]),
   ([canLcs], [], [tellsLcs]),
   ([canAtsss], [], [tellsAtsss]),
   ([supportsPathSwitching], [], [tellsPathSwitching]),
   ([acceptHas "ATSSS not supported", hasMaSession], [], [releasesMaLocally])]

/-- The UE gives the upper layers the indicators received for what it is capable of: IMS voice over PS session, with emergency services support and fallback; location services; ATSSS; non-3GPP access path switching. If the network does not support ATSSS, it releases locally its MA PDU session. -/
abbrev tellsUpperLayersAtAccept : Rule (Step takesAcceptInterworking) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase tellsUpperLayersAtAcceptCases
  demands x := x.done = true
  respected := { facts := [(canImsVoice, true)], deed := tellsImsAndEmergency, done := true }
  broken := { facts := [(canImsVoice, true)], deed := tellsImsAndEmergency, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsUpperLayersAtAccept.watch : Watch tellsUpperLayersAtAccept where read := fun es => onlyAbout (tellsUpperLayersAtAcceptCases.flatMap (·.2.2)) (ueSteps takesAcceptInterworking .whole es)

def noPathSwitchingCases : List StepCase :=
  [([acceptHas "non-3GPP access path switching not supported"], [], [switchesPath])]

/-- If the network does not support non-3GPP access path switching, the UE does not register for it. -/
abbrev noPathSwitching : Rule (Step takesAcceptInterworking) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noPathSwitchingCases
  demands x := x.done = false
  respected := { facts := [(acceptHas "non-3GPP access path switching not supported", true)], deed := switchesPath, done := false }
  broken := { facts := [(acceptHas "non-3GPP access path switching not supported", true)], deed := switchesPath, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPathSwitching.watch : Watch noPathSwitching where read := fun es => onlyAbout (noPathSwitchingCases.flatMap (·.2.2)) (ueSteps takesAcceptInterworking .whole es)

def releasesForSteeringCases : List StepCase :=
  [([expectsSor, acceptHas "a SOR transparent container", triesOtherPlmn], [sorPassesIntegrity, forUpdate], [releasesAfterComplete]),
   ([expectsSor, triesOtherPlmn], [acceptHas "a SOR transparent container", forUpdate], [releasesWithoutComplete]),
   ([expectsSorInSnpn, acceptHas "a SOR transparent container", triesOtherSnpn], [sorPassesIntegrity, forUpdate], [releasesAfterComplete]),
   ([expectsSorInSnpn, triesOtherSnpn], [acceptHas "a SOR transparent container", forUpdate], [releasesWithoutComplete])]

/-- A UE that is to receive the steering of roaming information, by its USIM or, in SNPN access operation mode, by the configuration of the ME, and that attempts to obtain service on another PLMN, or SNPN, because the container failed the integrity check or did not come, releases locally the N1 NAS signalling connection: after REGISTRATION COMPLETE in the first case. -/
abbrev releasesForSteering : Rule (Step takesAcceptSteering) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesForSteeringCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (expectsSor, true), (acceptHas "a SOR transparent container", true), (triesOtherPlmn, true), (sorPassesIntegrity, false)], deed := releasesAfterComplete, done := true }
  broken := { facts := [(forUpdate, false), (expectsSor, true), (acceptHas "a SOR transparent container", true), (triesOtherPlmn, true), (sorPassesIntegrity, false)], deed := releasesAfterComplete, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesForSteering.watch : Watch releasesForSteering where read := fun es => onlyAbout (releasesForSteeringCases.flatMap (·.2.2)) (ueSteps takesAcceptSteering .whole es)

def takesSteeringCases : List StepCase :=
  [([acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter], [forUpdate], [storesSorCounterHere, followsSteering, sendsCompleteForSor]),
   ([forUpdate, acceptHas "a SOR transparent container", sorPassesIntegrity], [], [storesSorCounterHere, followsSteering, sendsCompleteForSor]),
   ([acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter, sorAsksAck], [forUpdate], [includesSorAck, saysCmciSupported]),
   ([acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter, sorAsksAck, canLocalizedSnpn], [forUpdate], [saysSnpnLsSupported])]

/-- A container that passes the integrity check and the SOR counter check: the ME stores the SOR counter, the UE goes on as 23.122 annex C says and sends REGISTRATION COMPLETE, with its acknowledgement if one is requested. The acknowledgement says that the ME supports SOR-CMCI and, where the UE supports such access, SOR-SNPN-SI-LS. -/
abbrev takesSteering : Rule (Step takesAcceptSteering) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesSteeringCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (acceptHas "a SOR transparent container", true), (sorPassesIntegrity, true), (sorPassesCounter, true)], deed := storesSorCounterHere, done := true }
  broken := { facts := [(forUpdate, false), (acceptHas "a SOR transparent container", true), (sorPassesIntegrity, true), (sorPassesCounter, true)], deed := storesSorCounterHere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesSteering.watch : Watch takesSteering where read := fun es => onlyAbout (takesSteeringCases.flatMap (·.2.2)) (ueSteps takesAcceptSteering .whole es)

def mayReleaseForSteeringCases : List StepCase :=
  [([acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter, over .gpp, triesOtherPlmn], [forUpdate], [releasesAfterComplete]),
   ([forUpdate, acceptHas "a SOR transparent container", sorPassesIntegrity, over .gpp, triesOtherPlmn], [], [releasesAfterComplete]),
   ([acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter, over .gpp, triesOtherSnpn], [forUpdate], [releasesAfterComplete]),
   ([forUpdate, acceptHas "a SOR transparent container", sorPassesIntegrity, over .gpp, triesOtherSnpn], [], [releasesAfterComplete]),
   ([acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter, sorAsksAck, supportsCredentialsHolder], [snpnMode, forUpdate], [saysSnpnSiSupported])]

/-- After a steering of roaming container that passes the integrity and the counter check, over 3GPP access and attempting to obtain service on another PLMN or SNPN, the UE may release locally the N1 NAS signalling connection after REGISTRATION COMPLETE. Outside SNPN access operation mode, a UE that supports access with credentials from a credentials holder may say in the acknowledgement that the ME supports SOR-SNPN-SI. -/
abbrev mayReleaseForSteering : Rule (Step takesAcceptSteering) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayReleaseForSteeringCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (acceptHas "a SOR transparent container", true), (sorPassesIntegrity, true), (sorPassesCounter, true), (over .gpp, true), (triesOtherPlmn, true)], deed := releasesAfterComplete, done := true }
  broken := { facts := [(forUpdate, false), (acceptHas "a SOR transparent container", true), (sorPassesIntegrity, true), (sorPassesCounter, true), (over .gpp, true), (triesOtherPlmn, true)], deed := releasesAfterComplete, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReleaseForSteering.watch : Watch mayReleaseForSteering where read := fun es => onlyAbout (mayReleaseForSteeringCases.flatMap (·.2.2)) (ueSteps takesAcceptSteering .whole es)

def keepsConnectionAfterSorCases : List StepCase :=
  [([acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter], [over .gpp, forUpdate], [releasesAfterComplete, releasesWithoutComplete]),
   ([forUpdate, acceptHas "a SOR transparent container", sorPassesIntegrity], [over .gpp], [releasesAfterComplete, releasesWithoutComplete]),
   ([acceptHas "a SOR transparent container", sorPassesIntegrity, sorPassesCounter], [triesOtherPlmn, triesOtherSnpn, forUpdate], [releasesAfterComplete, releasesWithoutComplete]),
   ([forUpdate, acceptHas "a SOR transparent container", sorPassesIntegrity], [triesOtherPlmn, triesOtherSnpn], [releasesAfterComplete, releasesWithoutComplete])]

/-- After a steering of roaming container that passes the integrity and the counter check, the UE does not release the connection locally over non-3GPP access, or if it does not attempt to obtain service on another PLMN or SNPN. -/
abbrev keepsConnectionAfterSor : Rule (Step takesAcceptSteering) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsConnectionAfterSorCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, false), (acceptHas "a SOR transparent container", true), (sorPassesIntegrity, true), (sorPassesCounter, true), (over .gpp, false)], deed := releasesAfterComplete, done := false }
  broken := { facts := [(forUpdate, false), (acceptHas "a SOR transparent container", true), (sorPassesIntegrity, true), (sorPassesCounter, true), (over .gpp, false)], deed := releasesAfterComplete, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsConnectionAfterSor.watch : Watch keepsConnectionAfterSor where read := fun es => onlyAbout (keepsConnectionAfterSorCases.flatMap (·.2.2)) (ueSteps takesAcceptSteering .whole es)

def appliesSteeringCases : List StepCase :=
  [([acceptHas "a SOR transparent container", sorPassesIntegrity], [], [followsSteering]),
   ([acceptHas "a SOR transparent container", sorPassesIntegrity, sorPreferredList], [], [replacesPreferred]),
   ([acceptHas "a SOR transparent container", sorPassesIntegrity, sorSecuredPacket], [], [actsAsSmsReceived]),
   ([acceptHas "a SOR transparent container", sorPassesIntegrity, sorNoChange, snpnMode, sorHasSnpnInfo], [], [replacesSnpnSi]),
   ([acceptHas "a SOR transparent container", sorPassesIntegrity, sorNoChange, snpnMode, sorHasSnpnInfo, sorHasSnpnLs], [], [replacesSnpnSiLs]),
   ([acceptHas "a SOR transparent container", sorPassesIntegrity, sorStoresCmci], [], [settlesCmci])]

/-- From a container that passes the integrity check, the ME takes a list of preferred combinations in place of its highest priority entries; for a secured packet, behaves as for an SMS for the UICC; without such a list, in SNPN access operation mode, takes the SOR-SNPN-SI, and the SOR-SNPN-SI-LS that comes with it; and settles the SOR-CMCI that it is to store. It then goes on as 23.122 annex C says. -/
abbrev appliesSteering : Rule (Step takesAcceptSteering) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase appliesSteeringCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "a SOR transparent container", true), (sorPassesIntegrity, true)], deed := followsSteering, done := true }
  broken := { facts := [(acceptHas "a SOR transparent container", true), (sorPassesIntegrity, true)], deed := followsSteering, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def appliesSteering.watch : Watch appliesSteering where read := fun es => onlyAbout (appliesSteeringCases.flatMap (·.2.2)) (ueSteps takesAcceptSteering .whole es)

def discardsBadSteeringCases : List StepCase :=
  [([acceptHas "a SOR transparent container"], [sorPassesIntegrity], [discardsSor])]

/-- The UE discards the content of a container that fails the integrity check. -/
abbrev discardsBadSteering : Rule (Step takesAcceptSteering) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase discardsBadSteeringCases
  demands x := x.done = true
  respected := { facts := [(acceptHas "a SOR transparent container", true), (sorPassesIntegrity, false)], deed := discardsSor, done := true }
  broken := { facts := [(acceptHas "a SOR transparent container", true), (sorPassesIntegrity, false)], deed := discardsSor, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsBadSteering.watch : Watch discardsBadSteering where read := fun es => onlyAbout (discardsBadSteeringCases.flatMap (·.2.2)) (ueSteps takesAcceptSteering .whole es)

end FiveG.Nas
