import FiveG.Nas.Session.Interworking
import FiveG.Nas.Subjects

/-! The subjects of the coordination of 5GSM with ESM with the N26 interface, from N1 mode to S1 mode: mapped EPS bearer contexts, EPS bearer contexts made from PDU sessions, what is kept, and what follows the EPS attach or tracking area update; PDN connections made in S1 mode; changes of mapped EPS bearer contexts and QoS flows (24.501 6.1.4.1). -/
namespace FiveG.Nas

def smToS11aScenario : List Event :=
  story 1000 "I0ar0x0" (know [isNetwork] ++ lack [networkSupportsN26] ++ on givesSessionParameters [] [givesMapped] ++ ends)
  ++   story 1100 "I0ar0x1" (know [isNetwork, ladnSession] ++ on givesSessionParameters [] [givesMapped] ++ ends)
  ++   story 1200 "I0ar0x2" (know [isNetwork, multiHomed] ++ on givesSessionParameters [] [givesMapped] ++ ends)
  ++   story 1300 "I0ar0x3" (know [isNetwork, sscMode 2] ++ on givesSessionParameters [] [givesMapped] ++ ends)
  ++   story 1400 "I0ar0x4" (know [isNetwork, sscMode 3] ++ on givesSessionParameters [] [givesMapped] ++ ends)
  ++   story 2000 "I0ar1x0" (know [isUe, mappedGiven, ladnSession] ++ on getsSessionQos [deletesMapped] ++ ends)
  ++   story 2100 "I0ar1x1" (know [isUe, mappedGiven, multiHomed] ++ on getsSessionQos [deletesMapped] ++ ends)
  ++   story 2200 "I0ar1x2" (know [isUe, mappedGiven, sscMode 2] ++ on getsSessionQos [deletesMapped] ++ ends)
  ++   story 2300 "I0ar1x3" (know [isUe, mappedGiven, sscMode 3] ++ on getsSessionQos [deletesMapped] ++ ends)
  ++   story 3000 "I0ar2x0" (know [isUe, maSession, mappedGiven] ++ on getsSessionQos [keepsOneMappedSet] ++ ends)
  ++   story 4000 "I0ar3x0" (know [isNetwork, maSession] ++ on givesSessionParameters [givesMappedViaEither] ++ ends)
  ++   story 5000 "I0ar4x0" (know [isUe] ++ on getsMappedInCommand [processesMappedInOrder] ++ ends)
  ++   story 6000 "I0ar5x0" (know [isUe, newMappedValue] ++ on getsMappedInCommand [replacesMappedValue] ++ ends)
  ++   story 7000 "I0ar6x0" (know [isUe, newTft] ++ on getsMappedInCommand [checksTft] ++ ends)
  ++   story 8000 "I0ar7x0" (know [isUe] ++ lack [otherFlowOnBearer] ++ on flowDeleted [deletesBearerInfo] ++ ends)
  ++   story 9000 "I0ar8x0" (know [isUe] ++ lack [otherFlowOnBearer] ++ on ebiDeleted [deletesBearerInfo] ++ ends)
  ++   story 10000 "I0ar9x0" (know [isUe] ++ on bearerReleased [deletesFromBearer] ++ ends)

def smToS11aSubject : Subject where
  title := "5GSM and ESM with N26: mapped EPS bearer contexts, part 1"
  members := [⟨noMappedForSomeSessions.watch⟩, ⟨mayDropUnwantedMapped.watch⟩, ⟨oneMappedSetInMaSession.watch⟩, ⟨mayGiveMappedOverEitherAccess.watch⟩, ⟨processesMappedInCommand.watch⟩, ⟨replacesMappedValues.watch⟩, ⟨checksNewTft.watch⟩, ⟨deletesBearerOfDeletedFlow.watch⟩, ⟨deletesBearerOfDeletedEbi.watch⟩, ⟨deletesFlowsOfReleasedBearer.watch⟩]
  scenario := smToS11aScenario
  together := Or.inr (by decide +kernel)

def smToS11bScenario : List Event :=
  story 1000 "I0br0x0" (know [isUe] ++ on handoverToNon3gppAccepted [deletesEbis] ++ ends)
  ++   story 2000 "I0br1x0" (know [isNetwork] ++ on handoverToNon3gppDone [deletesEbis] ++ ends)

def smToS11bSubject : Subject where
  title := "5GSM and ESM with N26: mapped EPS bearer contexts, part 2"
  members := [⟨dropsEbisAtHandover.watch⟩, ⟨networkDropsEbisAtHandover.watch⟩]
  scenario := smToS11bScenario
  together := Or.inr (by decide +kernel)

def smToS12aScenario : List Event :=
  story 1000 "I1ar0x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5)] ++ on changesToS1 [(createsDefaultBearer).of (session 5)] ++ ends)
  ++   story 1100 "I1ar0x1" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (dedicatedMapped).of (session 5)] ++ on changesToS1 [(createsDedicatedBearers).of (session 5)] ++ ends)
  ++   story 2000 "I1ar1x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5)] ++ lack [(noDefaultEbi).of (session 5), (noDefaultMapped).of (session 5)] ++ on changesToS1 [(defaultBearerEbi).of (session 5)] ++ ends)
  ++   story 3000 "I1ar2x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (sessionOn .gpp).of (session 5), (noDefaultEbi).of (session 5)] ++ lack [(maOverBoth).of (session 5)] ++ on changesToS1 [(releases).of (session 5)] ++ ends)
  ++   story 3100 "I1ar2x1" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (sessionOn .gpp).of (session 5), (noDefaultMapped).of (session 5)] ++ lack [(maOverBoth).of (session 5)] ++ on changesToS1 [(releases).of (session 5)] ++ ends)
  ++   story 3200 "I1ar2x2" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (sessionOn .gpp).of (session 5), (noDefaultEbi).of (session 5), (maOverBoth).of (session 5)] ++ on changesToS1 [(releasesUserPlane .gpp).of (session 5), (considersOnlyOverNon3gpp).of (session 5)] ++ ends)
  ++   story 3300 "I1ar2x3" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (sessionOn .gpp).of (session 5), (noDefaultMapped).of (session 5), (maOverBoth).of (session 5)] ++ on changesToS1 [(releasesUserPlane .gpp).of (session 5), (considersOnlyOverNon3gpp).of (session 5)] ++ ends)
  ++   story 4000 "I1ar3x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (sessionOn .gpp).of (session 5), (flowWithoutEbi).of (session 5)] ++ lack [(maOverBoth).of (session 5)] ++ on changesToS1 [(deletesFlowRules).of (session 5)] ++ ends)
  ++   story 4100 "I1ar3x1" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (sessionOn .gpp).of (session 5), (flowWithoutMapped).of (session 5)] ++ lack [(maOverBoth).of (session 5)] ++ on changesToS1 [(deletesFlowRules).of (session 5)] ++ ends)
  ++   story 5000 "I1ar4x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionType "Unstructured").of (session 5)] ++ on changesToS1 [(setsSm pdnTypeField "non-IP").of (session 5)] ++ ends)
  ++   story 5100 "I1ar4x1" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionType "IPv4").of (session 5)] ++ on changesToS1 [(setsSm pdnTypeField "IPv4").of (session 5)] ++ ends)
  ++   story 5200 "I1ar4x2" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionType "IPv6").of (session 5)] ++ on changesToS1 [(setsSm pdnTypeField "IPv6").of (session 5)] ++ ends)
  ++   story 5300 "I1ar4x3" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionType "IPv4v6").of (session 5)] ++ on changesToS1 [(setsSm pdnTypeField "IPv4v6").of (session 5)] ++ ends)
  ++   story 5400 "I1ar4x4" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionType "Ethernet").of (session 5)] ++ lack [ueEthernetS1] ++ on changesToS1 [(setsSm pdnTypeField "non-IP").of (session 5)] ++ ends)
  ++   story 5500 "I1ar4x5" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionType "Ethernet").of (session 5)] ++ lack [nwEthernetS1] ++ on changesToS1 [(setsSm pdnTypeField "non-IP").of (session 5)] ++ ends)
  ++   story 5600 "I1ar4x6" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, ueEthernetS1, nwEthernetS1, (interworks).of (session 5), (sessionType "Ethernet").of (session 5)] ++ on changesToS1 [(setsSm pdnTypeField "Ethernet").of (session 5)] ++ ends)
  ++   story 6000 "I1ar5x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionType "IPv4").of (session 5)] ++ on changesToS1 [(mapsAddress).of (session 5)] ++ ends)
  ++   story 6100 "I1ar5x1" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionType "IPv6").of (session 5)] ++ on changesToS1 [(mapsAddress).of (session 5)] ++ ends)
  ++   story 6200 "I1ar5x2" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionType "IPv4v6").of (session 5)] ++ on changesToS1 [(mapsAddress).of (session 5)] ++ ends)
  ++   story 6300 "I1ar5x3" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionType "Ethernet").of (session 5)] ++ on changesToS1 [(pdnAddressZero).of (session 5)] ++ ends)
  ++   story 6400 "I1ar5x4" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionType "Unstructured").of (session 5)] ++ on changesToS1 [(pdnAddressZero).of (session 5)] ++ ends)
  ++   story 7000 "I1ar6x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5)] ++ lack [(emergencySession).of (session 5)] ++ on changesToS1 [(mapsDnnToApn).of (session 5)] ++ ends)
  ++   story 8000 "I1ar7x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5)] ++ on changesToS1 [(mapsApnAmbr).of (session 5)] ++ ends)
  ++   story 9000 "I1ar8x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionState stateActive).of (session 5)] ++ lack [towardsNbS1] ++ on changesToS1 [(setsMappedState allMappedBearers bearerActive).of (session 5)] ++ ends)
  ++   story 9100 "I1ar8x1" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionState stateModificationPending).of (session 5)] ++ lack [towardsNbS1] ++ on changesToS1 [(setsMappedState allMappedBearers bearerActive).of (session 5)] ++ ends)
  ++   story 9200 "I1ar8x2" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionState stateInactivePending).of (session 5)] ++ lack [towardsNbS1] ++ on changesToS1 [(setsMappedState allMappedBearers bearerActive).of (session 5)] ++ ends)
  ++   story 9300 "I1ar8x3" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, towardsNbS1, (interworks).of (session 5), (sessionState stateActive).of (session 5)] ++ on changesToS1 [(setsMappedState defaultMapped bearerActive).of (session 5)] ++ ends)
  ++   story 9400 "I1ar8x4" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, towardsNbS1, (interworks).of (session 5), (sessionState stateModificationPending).of (session 5)] ++ on changesToS1 [(setsMappedState defaultMapped bearerActive).of (session 5)] ++ ends)
  ++   story 9500 "I1ar8x5" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, towardsNbS1, (interworks).of (session 5), (sessionState stateInactivePending).of (session 5)] ++ on changesToS1 [(setsMappedState defaultMapped bearerActive).of (session 5)] ++ ends)
  ++   story 9600 "I1ar8x6" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, towardsNbS1, fromWbN1, (interworks).of (session 5), (sessionState stateActive).of (session 5)] ++ on changesToS1 [(setsMappedState dedicatedMappedOnes bearerInactive).of (session 5)] ++ ends)
  ++   story 9700 "I1ar8x7" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, towardsNbS1, fromWbN1, (interworks).of (session 5), (sessionState stateModificationPending).of (session 5)] ++ on changesToS1 [(setsMappedState dedicatedMappedOnes bearerInactive).of (session 5)] ++ ends)
  ++   story 9800 "I1ar8x8" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, towardsNbS1, fromWbN1, (interworks).of (session 5), (sessionState stateInactivePending).of (session 5)] ++ on changesToS1 [(setsMappedState dedicatedMappedOnes bearerInactive).of (session 5)] ++ ends)
  ++   story 9900 "I1ar8x9" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionState stateActivePending).of (session 5)] ++ on changesToS1 [(setsMappedState allMappedBearers bearerInactive).of (session 5)] ++ ends)
  ++   story 10000 "I1ar8x10" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (sessionState stateInactive).of (session 5)] ++ on changesToS1 [(setsMappedState allMappedBearers bearerInactive).of (session 5)] ++ ends)
  ++   story 10000 "I1ar9x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5)] ++ on changesToS1 [(bearerGets "EPS bearer identity received, or associated with the QoS flow").of (session 5), (bearerGets "EPS QoS parameters received, or associated with the QoS flow").of (session 5), (bearerGets "extended EPS QoS parameters received, or associated with the QoS flow").of (session 5), (bearerGets "traffic flow template received, or stored for the QoS flow if any").of (session 5)] ++ ends)

def smToS12aSubject : Subject where
  title := "5GSM and ESM with N26: EPS bearer contexts made at the change to S1 mode"
  members := [⟨createsBearersFromSession.watch⟩, ⟨defaultBearerTakesDefaultEbi.watch⟩, ⟨releasesWithoutDefaultEbi.watch⟩, ⟨deletesRulesWithoutEbi.watch⟩, ⟨pdnTypeFromSessionType.watch⟩, ⟨pdnAddressFromPduAddress.watch⟩, ⟨apnFromDnn.watch⟩, ⟨apnAmbrFromMapped.watch⟩, ⟨mappedBearerStates.watch⟩, ⟨bearerValuesFromMapped.watch⟩]
  scenario := smToS12aScenario
  together := Or.inr (by decide +kernel)

def smToS13aScenario : List Event :=
  story 1000 "I2ar0x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5)] ++ on changesToS1 [(associatesWith toDefaultBearer "the PDU session identity, the S-NSSAI and the session-AMBR").of (session 5), (associatesWith toBearer "the QoS rules and QoS flow descriptions of its QoS flows").of (session 5)] ++ ends)
  ++   story 2000 "I2ar1x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (controlPlaneOnly).of (session 5)] ++ on changesToS1 [(associatesWith toBearers "the control plane only indication").of (session 5)] ++ ends)
  ++   story 3000 "I2ar2x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (pairIdSession).of (session 5)] ++ on changesToS1 [(associatesWith toDefaultBearer "the PDU session pair ID").of (session 5)] ++ ends)
  ++   story 3100 "I2ar2x1" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (rsnSession).of (session 5)] ++ on changesToS1 [(associatesWith toDefaultBearer "the RSN").of (session 5)] ++ ends)
  ++   story 4000 "I2ar3x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (urspIndicatorExchanged).of (session 5)] ++ on changesToS1 [(associatesWith toDefaultBearer "the URSP provisioning in EPS support indicators").of (session 5)] ++ ends)
  ++   story 4100 "I2ar3x1" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (urspIndicatorsSession).of (session 5)] ++ on changesToS1 [(associatesWith toDefaultBearer "the URSP provisioning in EPS support indicators").of (session 5)] ++ ends)
  ++   story 5000 "I2ar4x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, ueNonIpS1, (interworks).of (session 5), (sessionType "Ethernet").of (session 5)] ++ on changesToS1 [(maintains "the PDU session type").of (session 5)] ++ ends)
  ++   story 5100 "I2ar4x1" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, ueNonIpS1, (interworks).of (session 5), (sessionType "Unstructured").of (session 5)] ++ on changesToS1 [(maintains "the PDU session type").of (session 5)] ++ ends)
  ++   story 6000 "I2ar5x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5)] ++ on changesToS1 [(maintains "the always-on PDU session indication").of (session 5), (maintains "the maximum number of supported packet filters").of (session 5), (maintains "the support of reflective QoS").of (session 5), (maintains "the maximum data rates per UE for user-plane integrity protection").of (session 5), (maintains "the support of multi-homed IPv6 PDU session").of (session 5)] ++ ends)
  ++   story 7000 "I2ar6x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (maOver .gpp).of (session 5)] ++ on changesToS1 [(pdnLegOfMa).of (session 5)] ++ ends)
  ++   story 8000 "I2ar7x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, singleRegistration, (interworks).of (session 5)] ++ on changesToS1 [(deemsSupported "PS data off").of (session 5), (deemsSupported "Local address in TFT").of (session 5)] ++ ends)
  ++   story 9000 "I2ar8x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (interworks).of (session 5), (imsSignallingFlow).of (session 5)] ++ on changesToS1 [(bearerForIms).of (session 5)] ++ ends)
  ++   story 10000 "I2ar9x0" (know [isUe, (sessionOn .gpp).of (session 5), (inMulticast).of (session 5)] ++ on changesToS1 [(leavesMulticast).of (session 5)] ++ ends)

def smToS13aSubject : Subject where
  title := "5GSM and ESM with N26: what the PDN connection keeps in S1 mode"
  members := [⟨associatesSessionWithBearers.watch⟩, ⟨controlPlaneOnlyToBearers.watch⟩, ⟨pairIdAndRsnToBearer.watch⟩, ⟨urspIndicatorsToBearer.watch⟩, ⟨keepsSessionTypeInS1.watch⟩, ⟨keepsAttributesInS1.watch⟩, ⟨maLegInS1.watch⟩, ⟨deemsFeaturesInS1.watch⟩, ⟨imsBearerInS1.watch⟩, ⟨leavesMulticastInS1.watch⟩]
  scenario := smToS13aScenario
  together := Or.inr (by decide +kernel)

def smToS14aScenario : List Event :=
  story 1000 "I3ar0x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (movedToEps).of (session 5)] ++ lack [(maOverBoth).of (session 5)] ++ on epsRegistrationDone [(deletesDerivedRules).of (session 5)] ++ ends)
  ++   story 2000 "I3ar1x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (sessionOn .gpp).of (session 5)] ++ lack [(movedToEps).of (session 5), (maOverBoth).of (session 5)] ++ on epsRegistrationDone [(releases).of (session 5)] ++ ends)
  ++   story 3000 "I3ar2x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (movedToEps).of (session 5), (flowLeftBehind).of (session 5)] ++ lack [(maOverBoth).of (session 5)] ++ on epsRegistrationDone [(releasesFlowsLeft).of (session 5)] ++ ends)
  ++   story 3100 "I3ar2x1" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (movedToEps).of (session 5), (descriptionAlone).of (session 5)] ++ lack [(maOverBoth).of (session 5)] ++ on epsRegistrationDone [(releasesDescriptionsAlone).of (session 5)] ++ ends)
  ++   story 4000 "I3ar3x0" (know [isUe, (sessionOn .gpp).of (session 5), networkSupportsN26, (movedToEps).of (session 5), (descriptionOfActiveBearer).of (session 5)] ++ lack [(maOverBoth).of (session 5)] ++ on epsRegistrationDone [(associatesDescription).of (session 5)] ++ ends)
  ++   story 5000 "I3ar4x0" (know [isUe, (sessionOn .gpp).of (session 5), (sessionOn .non).of (session 5), (keepingSupported).of (session 5)] ++ on changesToS1 [(keepsOnNon3gpp).of (session 5)] ++ ends)
  ++   story 5100 "I3ar4x1" (know [isUe, (sessionOn .gpp).of (session 5), (sessionOn .non).of (session 5)] ++ on changesToS1 [(initiates ueReleaseProc).of (session 5), (initiates pdnConnectivityProc).of (session 5)] ++ ends)
  ++   story 6000 "I3ar5x0" (know [isUe, (sessionOn .gpp).of (session 5), (sessionOn .non).of (session 5)] ++ lack [(keepingSupported).of (session 5)] ++ on changesToS1 [] [(keepsOnNon3gpp).of (session 5)] ++ ends)
  ++   story 7000 "I3ar6x0" (know [isUe, emergencySession] ++ on toEps [setsSm requestItem "handover of emergency bearer services"] ++ ends)
  ++   story 7100 "I3ar6x1" (know [isUe] ++ lack [emergencySession] ++ on toEps [setsSm requestItem "handover"] ++ ends)
  ++   story 8000 "I3ar7x0" (know [isUe, sessionType "Unstructured"] ++ on toEps [setsSm pdnTypeField "non-IP"] ++ ends)
  ++   story 8100 "I3ar7x1" (know [isUe, sessionType "IPv4"] ++ on toEps [setsSm pdnTypeField "IPv4"] ++ ends)
  ++   story 8200 "I3ar7x2" (know [isUe, sessionType "IPv6"] ++ on toEps [setsSm pdnTypeField "IPv6"] ++ ends)
  ++   story 8300 "I3ar7x3" (know [isUe, sessionType "IPv4v6"] ++ on toEps [setsSm pdnTypeField "IPv4v6"] ++ ends)
  ++   story 8400 "I3ar7x4" (know [isUe, sessionType "Ethernet"] ++ lack [ueEthernetS1] ++ on toEps [setsSm pdnTypeField "non-IP"] ++ ends)
  ++   story 8500 "I3ar7x5" (know [isUe, sessionType "Ethernet"] ++ lack [nwEthernetS1] ++ on toEps [setsSm pdnTypeField "non-IP"] ++ ends)
  ++   story 8600 "I3ar7x6" (know [isUe, sessionType "Ethernet", ueEthernetS1, nwEthernetS1] ++ on toEps [setsSm pdnTypeField "Ethernet"] ++ ends)
  ++   story 9000 "I3ar8x0" (know [isUe] ++ lack [emergencySession] ++ on toEps [mapsDnnToApn] ++ ends)
  ++   story 9100 "I3ar8x1" (know [isUe] ++ on toEps [givesSessionIdParameter] ++ ends)
  ++   story 10000 "I3ar9x0" (know [isUe, networkSupportsN26, sessionOn .non] ++ on sessionMovedToEps [associatesWith toDefaultBearer "the PDU session identity", deletesDerivedRules] ++ ends)
  ++   story 10100 "I3ar9x1" (know [isUe] ++ lack [networkSupportsN26] ++ on sessionMovedToEps [associatesWith toDefaultBearer "the PDU session identity"] ++ ends)
  ++   story 10200 "I3ar9x2" (know [isUe] ++ lack [networkSupportsN26, emergencySession] ++ on sessionMovedToEps [associatesWith toDefaultBearer "the S-NSSAI and the PLMN ID of the current PLMN"] ++ ends)

def smToS14aSubject : Subject where
  title := "5GSM and ESM with N26: after the EPS attach or tracking area update"
  members := [⟨deletesDerivedAfterEps.watch⟩, ⟨releasesSessionsLeftIn5gs.watch⟩, ⟨releasesFlowsLeftIn5gs.watch⟩, ⟨associatesDescriptionWithActiveBearer.watch⟩, ⟨non3gppSessionChoices.watch⟩, ⟨noKeepingWithoutSupport.watch⟩, ⟨handoverRequestType.watch⟩, ⟨handoverPdnType.watch⟩, ⟨handoverApnAndId.watch⟩, ⟨sessionInEpsGetsId.watch⟩]
  scenario := smToS14aScenario
  together := Or.inr (by decide +kernel)

def smToS15aScenario : List Event :=
  story 1000 "I4ar0x0" (know [isUe] ++ on connectsInS1 [allocatesId, indicatesIdInPco, associatesIdWithBearer] ++ ends)
  ++   story 2000 "I4ar1x0" (know [isUe, n5cwDevice] ++ on connectsInS1 [] [allocatesId15] ++ ends)
  ++   story 3000 "I4ar2x0" (know [isNetwork, establishedInS1] ++ lack [higherFilterNumber] ++ on assignsQosRules [considers16Filters] ++ ends)

def smToS15aSubject : Subject where
  title := "5GSM and ESM with N26: PDN connections made in S1 mode"
  members := [⟨s1ConnectionGetsId.watch⟩, ⟨noId15ForN5cw.watch⟩, ⟨sixteenFiltersUntilTold.watch⟩]
  scenario := smToS15aScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
