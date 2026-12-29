import FiveG.Nas.ServiceSubjects
import FiveG.Nas.ConfigurationAccepted

/-! The subjects of the generic UE configuration update in the UE (24.501 5.4.4.3, 5.4.4.5, 8.2.20): rules that hold together, and a course of events where all are at work. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-- The causes of these stories: a CONFIGURATION UPDATE COMMAND received over 3GPP access; an item that the AMF is to update. `ackIe`: "acknowledgement requested"; `registerIe`: "registration requested"; `bothIe`: the two. -/
def getsCommand (ies : Octets) : Act := receives .gpp (configurationCommand ies)
def ackIe : Octets := configurationIndication true false
def registerIe : Octets := configurationIndication false true
def bothIe : Octets := configurationIndication true true
def newGutiIe : Octets := tlvE 0x77 gutiExample
def newTaiListIe : Octets := tlv 0x54 [0, 0, 0xf1, 0x10, 0, 0, 2]

/-- A UE that gets a new 5G-GUTI, lists of areas and an allowed NSSAI; the same UE paged. -/
def configurationTakenScenario : List Event :=
  story 1000 "UE1" (know [isUe, areaOfSeveralPlmns, hasStored allowedNssai, hasStored forArea, hasStored forNssaa, hasStored forMaximum, hasStored pendingNssai, operatesAsMbsr, supportsLpWusDisabling]
    ++ [(.deed, starts t3346), (.deed, starts t3519)]
    ++ on (getsCommand (ackIe ++ newGutiIe ++ newTaiListIe ++ tlv 0x1b [0x11] ++ tlv 0x27 [0, 0, 0xf1, 0x10, 0, 0, 1] ++ tlv 0x49 [1] ++ tlv 0x15 [1, 1] ++ tlv 0x5c [1] ++ [0x80])) [stops t3346, stops t3519, deletes suciItem, considersNewValid guti5g, considersOldInvalid guti5g, considersNewValid taiList, considersOldInvalid taiList, considersNewValid truncatedTmsi, considersOldInvalid truncatedTmsi, considersNewValid serviceAreaList, considersOldInvalid serviceAreaList, considersNewValid nitzInformation, considersOldInvalid nitzInformation, considersNewValid allowedNssai, considersOldInvalid allowedNssai, stores allowedNssai, storesForEach allowedNssai, storesForEach forArea, storesForEach forNssaa, storesForEach forMaximum, storesForEach pendingNssai, tellsLower mbsrStatus, tellsLower wusEnabledStatus, sends .gpp configurationComplete]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ [(.deed, starts t3346)]
    ++ on (isPagedFor .gpp) [stops t3346]
    ++ ends)

def configurationTakenSubject : Subject where
  title := "NAS: configuration update, what becomes valid in the UE"
  members := [⟨stopsT3346WhenReached.watch⟩, ⟨completesConfiguration.watch⟩, ⟨considersReceivedValid.watch⟩, ⟨storesReceived.watch⟩, ⟨deletesOutdated.watch⟩,
    ⟨storesForEachPlmn.watch⟩, ⟨adaptsTimers.watch⟩, ⟨tellsLowerLayers.watch⟩, ⟨configurationCompleteDirection.watch⟩, ⟨configurationCompleteContent.watch⟩]
  scenario := configurationTakenScenario
  together := Or.inr (by decide +kernel)

/-- A UE that gets a new configured NSSAI and most of the other IEs, then others that end what it had. -/
def configurationReplacedScenario : List Event :=
  story 1000 "UE1" (know [isUe, supportsServiceGap, supportsRacs, supportsMint, supportsUtilizationControl, supportsPeips, supportsLpWusps, supportsUas, supportsRanTiming]
    ++ lack [nbN1, snpnMode, registeredForUas, registeredForEmergency]
    ++ know ([runs sliceTimer].map (·.of [1, 7, 7, 7]))
    ++ on (getsCommand (ackIe ++ tlv 0x31 [1, 1] ++ tlvE 0x79 [1, 2] ++ tlvE 0x78 [1, 2] ++ tlvE 0x76 [1, 2] ++ tlvE 0x75 [] ++ tlv 0x6c [0x21] ++ tlv 0x67 [1] ++ tlv 0x14 [1, 2] ++ tlv 0x2c [1, 2] ++ tlv 0x13 [0, 0xf1, 0x10] ++ tlv 0x4f [0x21] ++ tlv 0x63 [1] ++ tlv 0x1f [1] ++ tlv 0x64 [1] ++ [0x91] ++ tlv 0x4b [1])) [considersNewValid configuredNssai, considersOldInvalid configuredNssai, considersNewValid ladnInformation, considersOldInvalid ladnInformation, considersNewValid extendedLadn, considersOldInvalid extendedLadn, stores configuredNssai, stores accessCategories, stores cagInformation, stores t3447Value, stores radioCapabilityId, stores roamingWaitRange, stores waitRange, stores disasterPlmns, stores coverageOffset, stores utilizationWithPlmn, deletes nssrgInformation, deletes locationValidity, deletes timeValidity, deletes onDemandNssai, deletes otherSlicing, deletes sliceTais, deletes accessCategories, deletes disasterPlmns, deletes roamingWaitRange, deletes waitRange, usesNext t3447, uses peipsInformation, uses lpWuspsInformation, performs ranTimingHandling, (stops sliceTimer).of [1, 7, 7, 7], sends .gpp configurationComplete]
    ++ ends
    ++ [(.deed, starts t3447)]
    ++ on (getsCommand (ackIe ++ tlv 0x6c [0] ++ [0xa1] ++ tlv 0x63 [] ++ tlv 0x64 [] ++ [0xf0] ++ tlv 0x44 [0x21])) [stores t3447Value, stops t3447, deletes assignedRadioIds, deletes utilizationInformation, deletes lpWuspsInformation, considersNoSms, considersEmergency, sends .gpp configurationComplete] [uses lpWuspsInformation]
    ++ ends)

def configurationReplacedSubject : Subject where
  title := "NAS: configuration update, what the UE replaces"
  members := [⟨mayStoreDisasterPlmns.watch⟩, ⟨stopsSliceTimer.watch⟩, ⟨usesAssistance.watch⟩, ⟨stopsUsingLpWusps.watch⟩, ⟨followsStatus.watch⟩]
  scenario := configurationReplacedScenario
  together := Or.inr (by decide +kernel)

/-- A UE that gets nothing for most of what it has; one with rejected S-NSSAIs; one in SNPN access operation mode. -/
def configurationKeptScenario : List Event :=
  story 1000 "UE1" (know [isUe, hasStored lpWuspsInformation, hasStored serviceAreaList]
    ++ on (getsCommand (tlv 0x73 [0, 0, 0, 0, 0, 0])) [considersOldValid guti5g, considersOldValid taiList, considersOldValid truncatedTmsi, considersOldValid allowedNssai, considersOldValid configuredNssai, considersOldValid nitzInformation, considersOldValid ladnInformation, considersOldValid extendedLadn, considersOldValid serviceAreaList, uses lpWuspsInformation, stores nsagInformation] [deletes accessCategories, deletes utilizationInformation, sends .gpp configurationComplete]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, supportsLpWusDisabling, registered .gpp, registered .non, samePlmnOnBoth]
    ++ on (receives .non (configurationCommand (ackIe ++ newGutiIe ++ [0x81, 0xf1] ++ tlv 0x68 [0x00, 0x10, 1, 0x10, 0x21, 0x13, 2]))) [tellsLower gutiFor3gpp, tellsLower wusDisabledStatus, (storesRejected forPlmn).of [1], (storesRejected forMaximum).of [2], (startsAsReceived t3526).of [2], sends .non configurationComplete, sends .gpp (registrationRequest 2 gutiExample)]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, snpnMode]
    ++ on (getsCommand (tlvE 0x75 [] ++ tlvE 0x72 [0x10, 1, 0x41])) [ignores cagListContent, tellsUpper serviceLevelContainer]
    ++ ends)

def configurationKeptSubject : Subject where
  title := "NAS: configuration update, what the UE keeps, and is told"
  members := [⟨completesOnlyIfAsked.watch⟩, ⟨considersOldStillValid.watch⟩, ⟨keepsWithoutIe.watch⟩, ⟨tellsUpperLayers.watch⟩, ⟨mayRegisterForSms.watch⟩,
    ⟨ignoresCagInSnpn.watch⟩, ⟨storesRejectedForPlmn.watch⟩, ⟨storesRejectedForMaximum.watch⟩, ⟨startsT3526AsReceived.watch⟩]
  scenario := configurationKeptScenario
  together := Or.inr (by decide +kernel)

/-- A CAG cell that the new "CAG information list" leaves out, or not; a UE with an emergency PDU session. -/
def configurationCagScenario : List Event :=
  story 1000 "UE1" (know [isUe, supportsCag, hasUpdatedCagEntry, cagCell, inHomePlmn]
    ++ lack [snpnMode, cellCagAuthorized, onlyViaCag]
    ++ on (getsCommand (ackIe ++ tlvE 0x75 [])) [updatesCag wholeList, enters registeredLimited, performs cellSearchCag, sends .gpp configurationComplete]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, supportsCag, hasUpdatedCagEntry, cagCell, cellCagAuthorized, cagListHasServingEntry]
    ++ lack [snpnMode, inHomePlmn]
    ++ on (getsCommand (ackIe ++ tlvE 0x75 [])) [updatesCag servingEntry, sends .gpp configurationComplete] [performs cellSearchCag, performs plmnSelectionCag]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe, supportsCag, hasUpdatedCagEntry, onlyViaCag]
    ++ lack [snpnMode, cagCell, someCagAuthorized, inHomePlmn, cagListHasServingEntry]
    ++ on (getsCommand (ackIe ++ tlvE 0x71 [])) [updatesCag servingEntryRemoved, enters registeredPlmnSearch, performs plmnSelectionCag, sends .gpp configurationComplete]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe, supportsCag, hasUpdatedCagEntry, onlyViaCag]
    ++ lack [snpnMode, cagCell, someCagAuthorized]
    ++ know ([emergencySession, sessionOn .gpp].map (·.of (session 5)))
    ++ know ([sessionOn .gpp].map (·.of (session 6)))
    ++ lack ([emergencySession].map (·.of (session 6)))
    ++ on (getsCommand (ackIe ++ tlvE 0x75 [])) [enters registeredLimited, (releases).of (session 6), sends .gpp configurationComplete] [(releases).of (session 5)]
    ++ ends)

def configurationCagSubject : Subject where
  title := "NAS: configuration update, the CAG cell of the UE"
  members := [⟨leavesCellForCag.watch⟩, ⟨staysInCellForCag.watch⟩, ⟨releasesForEmergencyOnly.watch⟩, ⟨leavesEmergencySession.watch⟩, ⟨noCagReplaces.watch⟩,
    ⟨noCagReplacesEntry.watch⟩, ⟨noCagRemovesEntry.watch⟩]
  scenario := configurationCagScenario
  together := Or.inr (by decide +kernel)

/-- A registration requested after the release, after Tsor-cm timers, and over the existing connection. -/
def configurationRegistersScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ lack [tsorTimersStopped]
    ++ on (getsCommand bothIe) [sends .gpp configurationComplete]
    ++ ends
    ++ on (n1Released) [sends .gpp (registrationRequest 2 gutiExample)]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe, tsorTimersStopped]
    ++ on (getsCommand (registerIe ++ tlv 0x15 [1, 1])) []
    ++ ends
    ++ on (n1Released) [performs higherPriorityPlmn]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe]
    ++ on (getsCommand (bothIe ++ [0xb0])) [sends .gpp configurationComplete, sends .gpp (registrationRequest 2 gutiExample)]
    ++ ends)

def configurationRegistersSubject : Subject where
  title := "NAS: configuration update, the registration requested"
  members := [⟨registersAfterRelease.watch⟩, ⟨registersOverExisting.watch⟩, ⟨registersOnceCompleted.watch⟩, ⟨registersOnceReleased.watch⟩, ⟨registersWithoutRelease.watch⟩]
  scenario := configurationRegistersScenario
  together := Or.inr (by decide +kernel)

/-- Access identity 1, valid and no longer; a completion that is not transmitted; the service request and the de-registration that the message meets. -/
def configurationCollidesScenario : List Event :=
  story 1000 "UE1" (know [isUe]
    ++ lack [identityOfItsOwn 1, outsideN1]
    ++ on (getsCommand [0xe1]) [(actsWithIdentity 1).over .gpp]
    ++ on (getsCommand [0xe0]) [] [(actsWithIdentity 1).over .gpp]
    ++ ends)
  ++ story 2000 "UE2" (know [isUe]
    ++ lack [inTaiList]
    ++ on (getsCommand ackIe) [sends .gpp configurationComplete]
    ++ on (completeNotTransmitted) [aborts configurationUpdate, sends .gpp (registrationRequest 2 gutiExample)]
    ++ ends)
  ++ story 3000 "UE3" (know [isUe]
    ++ on (isToRequestService caseC) [sends .gpp (serviceRequest 0)]
    ++ on (getsCommand ackIe) [continues serviceProcedure, continues commonProcedure, sends .gpp configurationComplete]
    ++ ends)
  ++ story 4000 "UE4" (know [isUe]
    ++ on (isToRequestService caseM) [sends .gpp (serviceRequest 0 (tlv 0x29 [1]))]
    ++ on (getsCommand ackIe) [ignores theMessage, continues serviceProcedure]
    ++ ends)
  ++ story 5000 "UE5" (know [isUe]
    ++ on (isToDeregister usimRemoval) [sends .gpp (ueRequest false [.gpp] 0 gutiExample)]
    ++ on (getsCommand ackIe) [ignores theMessage, continues ueDeregistration]
    ++ ends)

def configurationCollidesSubject : Subject where
  title := "NAS: configuration update, access identities and abnormal cases in the UE"
  members := [⟨actsWithIdentityGiven.watch⟩, ⟨actsWithIdentityNoLonger.watch⟩, ⟨abortsUpdateOutsideArea.watch⟩, ⟨proceedsWithUpdate.watch⟩, ⟨doesNotIgnoreUpdate.watch⟩,
    ⟨ignoresUpdateForRelease.watch⟩, ⟨ignoresConfigurationUpdate.watch⟩]
  scenario := configurationCollidesScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
