import FiveG.Nas.Session.InterworkingN1
import FiveG.Nas.Subjects

/-! The subjects of the coordination of 5GSM with ESM with the N26 interface, from S1 mode to N1 mode: the PDU sessions made from PDN connections, their QoS flows and QoS rules, and what is released (24.501 6.1.4.1). -/
namespace FiveG.Nas

def smToN11aScenario : List Event :=
  story 1000 "J0ar0x0" (know [isUe, networkSupportsN26, interworksTo5gs, pdnOn3gpp] ++ lack [pdnIsMaResource] ++ on changesToN1 [createsSession] ++ ends)
  ++   story 2000 "J0ar1x0" (know [isUe, networkSupportsN26, interworksTo5gs, pdnType "non-IP", localInfo "Ethernet"] ++ lack [pdnIsMaResource] ++ on changesToN1 [setsSm sessionTypeField "Ethernet"] ++ ends)
  ++   story 2100 "J0ar1x1" (know [isUe, networkSupportsN26, interworksTo5gs, pdnType "non-IP", localInfo "Unstructured"] ++ lack [pdnIsMaResource] ++ on changesToN1 [setsSm sessionTypeField "Unstructured"] ++ ends)
  ++   story 2200 "J0ar1x2" (know [isUe, networkSupportsN26, interworksTo5gs, pdnType "non-IP"] ++ lack [pdnIsMaResource, localInfo "Ethernet", localInfo "Unstructured"] ++ on changesToN1 [setsSm sessionTypeField "Unstructured"] ++ ends)
  ++   story 2300 "J0ar1x3" (know [isUe, networkSupportsN26, interworksTo5gs, pdnType "IPv4"] ++ lack [pdnIsMaResource] ++ on changesToN1 [setsSm sessionTypeField "IPv4"] ++ ends)
  ++   story 2400 "J0ar1x4" (know [isUe, networkSupportsN26, interworksTo5gs, pdnType "IPv6"] ++ lack [pdnIsMaResource] ++ on changesToN1 [setsSm sessionTypeField "IPv6"] ++ ends)
  ++   story 2500 "J0ar1x5" (know [isUe, networkSupportsN26, interworksTo5gs, pdnType "IPv4v6"] ++ lack [pdnIsMaResource] ++ on changesToN1 [setsSm sessionTypeField "IPv4v6"] ++ ends)
  ++   story 2600 "J0ar1x6" (know [isUe, networkSupportsN26, interworksTo5gs, pdnType "Ethernet"] ++ lack [pdnIsMaResource] ++ on changesToN1 [setsSm sessionTypeField "Ethernet"] ++ ends)
  ++   story 3000 "J0ar2x0" (know [isUe, networkSupportsN26, interworksTo5gs, pdnType "IPv4"] ++ lack [pdnIsMaResource] ++ on changesToN1 [mapsPdnAddress] ++ ends)
  ++   story 3100 "J0ar2x1" (know [isUe, networkSupportsN26, interworksTo5gs, pdnType "IPv6"] ++ lack [pdnIsMaResource] ++ on changesToN1 [mapsPdnAddress] ++ ends)
  ++   story 3200 "J0ar2x2" (know [isUe, networkSupportsN26, interworksTo5gs, pdnType "IPv4v6"] ++ lack [pdnIsMaResource] ++ on changesToN1 [mapsPdnAddress] ++ ends)
  ++   story 4000 "J0ar3x0" (know [isUe, networkSupportsN26, interworksTo5gs] ++ lack [pdnIsMaResource, pdnIsForEmergency] ++ on changesToN1 [mapsApnToDnn] ++ ends)
  ++   story 5000 "J0ar4x0" (know [isUe, networkSupportsN26, interworksTo5gs, defaultBearerActive] ++ lack [pdnIsMaResource] ++ on changesToN1 [setsSessionState stateActive] ++ ends)
  ++   story 5100 "J0ar4x1" (know [isUe, networkSupportsN26, interworksTo5gs] ++ lack [pdnIsMaResource, defaultBearerActive] ++ on changesToN1 [setsSessionState stateInactive] ++ ends)
  ++   story 6000 "J0ar5x0" (know [isUe, networkSupportsN26, interworksTo5gs] ++ lack [pdnIsMaResource] ++ on changesToN1 [sessionGets "PDU session identity given in the PDN CONNECTIVITY REQUEST, or the one of the default EPS bearer context", sessionGets "session-AMBR from the ACTIVATE DEFAULT or MODIFY EPS BEARER CONTEXT REQUEST, or the one of the default EPS bearer context", sessionGets "SSC mode 1", sessionGets "always-on PDU session indication kept in the UE, if any"] ++ ends)
  ++   story 7000 "J0ar6x0" (know [isUe, networkSupportsN26, interworksTo5gs] ++ lack [pdnIsMaResource, pdnIsForEmergency] ++ on changesToN1 [sessionGets "S-NSSAI given in the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST, or the one of the default EPS bearer context"] ++ ends)
  ++   story 8000 "J0ar7x0" (know [isUe, networkSupportsN26] ++ lack [interworksTo5gs] ++ on changesToN1 [releasesPdnLocally] ++ ends)
  ++   story 9000 "J0ar8x0" (know [isUe, networkSupportsN26, interworksTo5gs, pdnIsMaResource] ++ on changesToN1 [considersMaOver3gpp] ++ ends)
  ++   story 9100 "J0ar8x1" (know [isUe, networkSupportsN26, interworksTo5gs, pdnIsMaResource] ++ lack [maOver .non] ++ on changesToN1 [sessionGets "session-AMBR from the ACTIVATE DEFAULT or MODIFY EPS BEARER CONTEXT REQUEST, or the one of the default EPS bearer context"] ++ ends)
  ++   story 10000 "J0ar9x0" (know [isUe, networkSupportsN26, interworksTo5gs, urspIndicatorExchanged] ++ on changesToN1 [associatesWith toSession "the URSP provisioning in EPS support indicators"] ++ ends)
  ++   story 10100 "J0ar9x1" (know [isUe, networkSupportsN26, interworksTo5gs, pdnUrspIndicators] ++ on changesToN1 [associatesWith toSession "the URSP provisioning in EPS support indicators"] ++ ends)

def smToN11aSubject : Subject where
  title := "5GSM and ESM with N26: PDU sessions made at the change to N1 mode"
  members := [⟨createsSessionFromPdn.watch⟩, ⟨sessionTypeFromPdnType.watch⟩, ⟨pduAddressFromPdn.watch⟩, ⟨dnnFromApn.watch⟩, ⟨sessionStateFromBearer.watch⟩, ⟨sessionValuesFromPdn.watch⟩, ⟨sliceFromPdn.watch⟩, ⟨releasesPdnWithoutInterworking.watch⟩, ⟨maResourceAtN1.watch⟩, ⟨urspIndicatorsToSession.watch⟩]
  scenario := smToN11aScenario
  together := Or.inr (by decide +kernel)

def smToN12aScenario : List Event :=
  story 1000 "J1ar0x0" (know [isUe, networkSupportsN26, interworksTo5gs] ++ lack [pdnIsMaResource] ++ on changesToN1 [createsFlows] ++ ends)
  ++   story 1100 "J1ar0x1" (know [isUe, networkSupportsN26, interworksTo5gs, pdnIsMaResource] ++ lack [maOver .non] ++ on changesToN1 [createsFlows] ++ ends)
  ++   story 1200 "J1ar0x2" (know [isUe, networkSupportsN26, interworksTo5gs, pdnIsMaResource, maOver .non] ++ lack [flowExistsOnNon3gpp] ++ on changesToN1 [createsFlows] ++ ends)
  ++   story 2000 "J1ar1x0" (know [isUe, networkSupportsN26, interworksTo5gs] ++ lack [pdnIsMaResource] ++ on changesToN1 [createsRules] ++ ends)
  ++   story 2100 "J1ar1x1" (know [isUe, networkSupportsN26, interworksTo5gs, pdnIsMaResource] ++ lack [maOver .non] ++ on changesToN1 [createsRules] ++ ends)
  ++   story 2200 "J1ar1x2" (know [isUe, networkSupportsN26, interworksTo5gs, pdnIsMaResource, maOver .non] ++ lack [ruleExistsOnNon3gpp] ++ on changesToN1 [createsRules] ++ ends)
  ++   story 3000 "J1ar2x0" (know [isUe, networkSupportsN26, interworksTo5gs, pdnIsMaResource, maOver .non, flowExistsOnNon3gpp] ++ on changesToN1 [] [createsFlows] ++ ends)
  ++   story 4000 "J1ar3x0" (know [isUe, networkSupportsN26, interworksTo5gs, pdnIsMaResource, maOver .non, ruleExistsOnNon3gpp] ++ on changesToN1 [] [createsRules] ++ ends)
  ++   story 5000 "J1ar4x0" (know [isUe, networkSupportsN26, interworksTo5gs, pdnType "Ethernet"] ++ on changesToN1 [ethernetSupported] ++ ends)
  ++   story 6000 "J1ar5x0" (know [isUe, networkSupportsN26, pdnOn3gpp] ++ lack [transferredTo5gs] ++ on changesToN1 [releasesPdnLocally] ++ ends)
  ++   story 7000 "J1ar6x0" (know [isUe, networkSupportsN26, interworksTo5gs] ++ on changesToN1 [associatesWith toFlow "the EPS bearer identity, EPS QoS parameters, extended EPS QoS parameters and traffic flow template, if any, of its EPS bearer context"] ++ ends)
  ++   story 7100 "J1ar6x1" (know [isUe, networkSupportsN26, pdnIsMaResource, maOver .non] ++ on changesToN1 [associatesWith toFlow "the EPS bearer identity, EPS QoS parameters, extended EPS QoS parameters and traffic flow template, if any, of its EPS bearer context"] ++ ends)
  ++   story 8000 "J1ar7x0" (know [isUe, networkSupportsN26, interworksTo5gs, bearersControlPlaneOnly] ++ on changesToN1 [associatesWith toSession "the control plane only indication"] ++ ends)
  ++   story 9000 "J1ar8x0" (know [isUe, networkSupportsN26, interworksTo5gs, pdnPairId] ++ on changesToN1 [associatesWith toSession "the PDU session pair ID"] ++ ends)
  ++   story 9100 "J1ar8x1" (know [isUe, networkSupportsN26, interworksTo5gs, pdnRsn] ++ on changesToN1 [associatesWith toSession "the RSN"] ++ ends)
  ++   story 10000 "J1ar9x0" (know [isUe, networkSupportsN26, interworksTo5gs, imsBearer] ++ on changesToN1 [flowForIms] ++ ends)

def smToN12aSubject : Subject where
  title := "5GSM and ESM with N26: QoS flows and what the PDU session keeps in N1 mode"
  members := [⟨createsFlowsAtN1.watch⟩, ⟨createsRulesAtN1.watch⟩, ⟨noFlowTwiceOverNon3gpp.watch⟩, ⟨noRuleTwiceOverNon3gpp.watch⟩, ⟨ethernetSupportedAfterN1.watch⟩, ⟨releasesPdnLeftInEps.watch⟩, ⟨flowValuesFromBearer.watch⟩, ⟨controlPlaneOnlyToSession.watch⟩, ⟨pairIdAndRsnToSession.watch⟩, ⟨imsFlowAtN1.watch⟩]
  scenario := smToN12aScenario
  together := Or.inr (by decide +kernel)

def smToN13aScenario : List Event :=
  story 1000 "J2ar0x0" (know [isNetwork, networkSupportsN26, establishedInS1] ++ lack [modificationDone] ++ on changesToN1 [determinesAlwaysOn] ++ ends)

def smToN13aSubject : Subject where
  title := "5GSM and ESM with N26: the SMF at the change to N1 mode"
  members := [⟨determinesAlwaysOnAtN1.watch⟩]
  scenario := smToN13aScenario
  together := Or.inr (by decide +kernel)

end FiveG.Nas
