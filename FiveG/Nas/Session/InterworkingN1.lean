import FiveG.Nas.Session.Vocabulary

/-! The coordination of 5GSM with ESM with the N26 interface, from S1 mode to N1 mode: the PDU sessions made from PDN connections, their QoS flows and QoS rules, and what is released (24.501 6.1.4.1). -/
namespace FiveG.Nas

def createsSessionFromPdnCases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs, pdnOn3gpp], [pdnIsMaResource], [createsSession])]

/-- At a change from S1 mode to N1 mode with N26, the UE makes a PDU session of 3GPP access from the default EPS bearer context of each PDN connection that supports interworking to 5GS, unless the connection is a user-plane resource of an MA PDU session. -/
abbrev createsSessionFromPdn : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase createsSessionFromPdnCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnOn3gpp, true), (pdnIsMaResource, false)], deed := createsSession, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnOn3gpp, true), (pdnIsMaResource, false)], deed := createsSession, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createsSessionFromPdn.watch : Watch createsSessionFromPdn where read := fun es => onlyAbout (createsSessionFromPdnCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def sessionTypeFromPdnTypeCases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs, pdnType "non-IP", localInfo "Ethernet"], [pdnIsMaResource], [setsSm sessionTypeField "Ethernet"]),
   ([networkSupportsN26, interworksTo5gs, pdnType "non-IP", localInfo "Unstructured"], [pdnIsMaResource], [setsSm sessionTypeField "Unstructured"]),
   ([networkSupportsN26, interworksTo5gs, pdnType "non-IP"], [pdnIsMaResource, localInfo "Ethernet", localInfo "Unstructured"], [setsSm sessionTypeField "Unstructured"]),
   ([networkSupportsN26, interworksTo5gs, pdnType "IPv4"], [pdnIsMaResource], [setsSm sessionTypeField "IPv4"]),
   ([networkSupportsN26, interworksTo5gs, pdnType "IPv6"], [pdnIsMaResource], [setsSm sessionTypeField "IPv6"]),
   ([networkSupportsN26, interworksTo5gs, pdnType "IPv4v6"], [pdnIsMaResource], [setsSm sessionTypeField "IPv4v6"]),
   ([networkSupportsN26, interworksTo5gs, pdnType "Ethernet"], [pdnIsMaResource], [setsSm sessionTypeField "Ethernet"])]

/-- The PDU session type is, for a non-IP PDN type, the Ethernet or Unstructured that the UE has locally for the connection, or Unstructured; the same as the PDN type for IPv4, IPv6, IPv4v6 and Ethernet. -/
abbrev sessionTypeFromPdnType : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sessionTypeFromPdnTypeCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnType "non-IP", true), (localInfo "Ethernet", true), (pdnIsMaResource, false)], deed := setsSm sessionTypeField "Ethernet", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnType "non-IP", true), (localInfo "Ethernet", true), (pdnIsMaResource, false)], deed := setsSm sessionTypeField "Ethernet", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionTypeFromPdnType.watch : Watch sessionTypeFromPdnType where read := fun es => onlyAbout (sessionTypeFromPdnTypeCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def pduAddressFromPdnCases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs, pdnType "IPv4"], [pdnIsMaResource], [mapsPdnAddress]),
   ([networkSupportsN26, interworksTo5gs, pdnType "IPv6"], [pdnIsMaResource], [mapsPdnAddress]),
   ([networkSupportsN26, interworksTo5gs, pdnType "IPv4v6"], [pdnIsMaResource], [mapsPdnAddress])]

/-- The PDU address is the PDN address for an IPv4, IPv6 or IPv4v6 PDN type. -/
abbrev pduAddressFromPdn : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase pduAddressFromPdnCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnType "IPv4", true), (pdnIsMaResource, false)], deed := mapsPdnAddress, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnType "IPv4", true), (pdnIsMaResource, false)], deed := mapsPdnAddress, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pduAddressFromPdn.watch : Watch pduAddressFromPdn where read := fun es => onlyAbout (pduAddressFromPdnCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def dnnFromApnCases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs], [pdnIsMaResource, pdnIsForEmergency], [mapsApnToDnn])]

/-- The DNN is mapped from the APN, unless the PDN connection is for emergency bearer services. -/
abbrev dnnFromApn : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dnnFromApnCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, false), (pdnIsForEmergency, false)], deed := mapsApnToDnn, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, false), (pdnIsForEmergency, false)], deed := mapsApnToDnn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnnFromApn.watch : Watch dnnFromApn where read := fun es => onlyAbout (dnnFromApnCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def sessionStateFromBearerCases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs, defaultBearerActive], [pdnIsMaResource], [setsSessionState stateActive]),
   ([networkSupportsN26, interworksTo5gs], [pdnIsMaResource, defaultBearerActive], [setsSessionState stateInactive])]

/-- The PDU session is in PDU SESSION ACTIVE if the default EPS bearer context is in BEARER CONTEXT ACTIVE, in PDU SESSION INACTIVE otherwise. -/
abbrev sessionStateFromBearer : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sessionStateFromBearerCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (defaultBearerActive, true), (pdnIsMaResource, false)], deed := setsSessionState stateActive, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (defaultBearerActive, true), (pdnIsMaResource, false)], deed := setsSessionState stateActive, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionStateFromBearer.watch : Watch sessionStateFromBearer where read := fun es => onlyAbout (sessionStateFromBearerCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def sessionValuesFromPdnCases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs], [pdnIsMaResource], [sessionGets "PDU session identity given in the PDN CONNECTIVITY REQUEST, or the one of the default EPS bearer context", sessionGets "session-AMBR from the ACTIVATE DEFAULT or MODIFY EPS BEARER CONTEXT REQUEST, or the one of the default EPS bearer context", sessionGets "SSC mode 1", sessionGets "always-on PDU session indication kept in the UE, if any"])]

/-- The PDU session identity is the one that the UE gave in the PCO of the PDN CONNECTIVITY REQUEST or the one tied to the default EPS bearer context; the session-AMBR is the one that the network gave in an ACTIVATE DEFAULT or MODIFY EPS BEARER CONTEXT REQUEST or the one tied to the context; the SSC mode is SSC mode 1; the always-on PDU session indication is the one the UE kept, if any. -/
abbrev sessionValuesFromPdn : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sessionValuesFromPdnCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, false)], deed := sessionGets "PDU session identity given in the PDN CONNECTIVITY REQUEST, or the one of the default EPS bearer context", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, false)], deed := sessionGets "PDU session identity given in the PDN CONNECTIVITY REQUEST, or the one of the default EPS bearer context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionValuesFromPdn.watch : Watch sessionValuesFromPdn where read := fun es => onlyAbout (sessionValuesFromPdnCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def sliceFromPdnCases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs], [pdnIsMaResource, pdnIsForEmergency], [sessionGets "S-NSSAI given in the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST, or the one of the default EPS bearer context"])]

/-- For a PDN connection not for emergency bearer services, the S-NSSAI is the one that the network gave in the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST or the one tied to the context. -/
abbrev sliceFromPdn : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sliceFromPdnCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, false), (pdnIsForEmergency, false)], deed := sessionGets "S-NSSAI given in the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST, or the one of the default EPS bearer context", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, false), (pdnIsForEmergency, false)], deed := sessionGets "S-NSSAI given in the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST, or the one of the default EPS bearer context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceFromPdn.watch : Watch sliceFromPdn where read := fun es => onlyAbout (sliceFromPdnCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def releasesPdnWithoutInterworkingCases : List StepCase :=
  [([networkSupportsN26], [interworksTo5gs], [releasesPdnLocally])]

/-- The UE releases locally a PDN connection that does not support interworking to 5GS. -/
abbrev releasesPdnWithoutInterworking : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesPdnWithoutInterworkingCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, false)], deed := releasesPdnLocally, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, false)], deed := releasesPdnLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesPdnWithoutInterworking.watch : Watch releasesPdnWithoutInterworking where read := fun es => onlyAbout (releasesPdnWithoutInterworkingCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def maResourceAtN1Cases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs, pdnIsMaResource], [], [considersMaOver3gpp]),
   ([networkSupportsN26, interworksTo5gs, pdnIsMaResource], [maOver .non], [sessionGets "session-AMBR from the ACTIVATE DEFAULT or MODIFY EPS BEARER CONTEXT REQUEST, or the one of the default EPS bearer context"])]

/-- For a PDN connection that is a user-plane resource of an MA PDU session and supports interworking to 5GS, the MA PDU session is over 3GPP access, and, unless it is also over non-3GPP access, it takes the session-AMBR as above. -/
abbrev maResourceAtN1 : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase maResourceAtN1Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, true)], deed := considersMaOver3gpp, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, true)], deed := considersMaOver3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maResourceAtN1.watch : Watch maResourceAtN1 where read := fun es => onlyAbout (maResourceAtN1Cases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def urspIndicatorsToSessionCases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs, urspIndicatorExchanged], [], [associatesWith toSession "the URSP provisioning in EPS support indicators"]),
   ([networkSupportsN26, interworksTo5gs, pdnUrspIndicators], [], [associatesWith toSession "the URSP provisioning in EPS support indicators"])]

/-- The PDU session gets the URSP provisioning in EPS support indicators if the UE sent and received this indicator in the PDN connection, or if its default EPS bearer context has them. -/
abbrev urspIndicatorsToSession : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase urspIndicatorsToSessionCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (urspIndicatorExchanged, true)], deed := associatesWith toSession "the URSP provisioning in EPS support indicators", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (urspIndicatorExchanged, true)], deed := associatesWith toSession "the URSP provisioning in EPS support indicators", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urspIndicatorsToSession.watch : Watch urspIndicatorsToSession where read := fun es => onlyAbout (urspIndicatorsToSessionCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def createsFlowsAtN1Cases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs], [pdnIsMaResource], [createsFlows]),
   ([networkSupportsN26, interworksTo5gs, pdnIsMaResource], [maOver .non], [createsFlows]),
   ([networkSupportsN26, interworksTo5gs, pdnIsMaResource, maOver .non], [flowExistsOnNon3gpp], [createsFlows])]

/-- For each EPS bearer context, the UE makes the QoS flows of the QoS flow descriptions received in the PCO or ePCO of an ACTIVATE DEFAULT, ACTIVATE DEDICATED or MODIFY EPS BEARER CONTEXT REQUEST, or tied to the context; for an MA PDU session over non-3GPP access with this PDN connection as user-plane resource, not those that exist over non-3GPP access. -/
abbrev createsFlowsAtN1 : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase createsFlowsAtN1Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, false)], deed := createsFlows, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, false)], deed := createsFlows, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createsFlowsAtN1.watch : Watch createsFlowsAtN1 where read := fun es => onlyAbout (createsFlowsAtN1Cases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def createsRulesAtN1Cases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs], [pdnIsMaResource], [createsRules]),
   ([networkSupportsN26, interworksTo5gs, pdnIsMaResource], [maOver .non], [createsRules]),
   ([networkSupportsN26, interworksTo5gs, pdnIsMaResource, maOver .non], [ruleExistsOnNon3gpp], [createsRules])]

/-- It makes likewise the QoS rules received or tied to the context, if any; for such an MA PDU session, not those that exist over non-3GPP access. -/
abbrev createsRulesAtN1 : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase createsRulesAtN1Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, false)], deed := createsRules, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, false)], deed := createsRules, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createsRulesAtN1.watch : Watch createsRulesAtN1 where read := fun es => onlyAbout (createsRulesAtN1Cases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def noFlowTwiceOverNon3gppCases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs, pdnIsMaResource, maOver .non, flowExistsOnNon3gpp], [], [createsFlows])]

/-- A QoS flow that exists over non-3GPP access in such an MA PDU session is not made again. -/
abbrev noFlowTwiceOverNon3gpp : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noFlowTwiceOverNon3gppCases
  demands x := x.done = false
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, true), (maOver .non, true), (flowExistsOnNon3gpp, true)], deed := createsFlows, done := false }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, true), (maOver .non, true), (flowExistsOnNon3gpp, true)], deed := createsFlows, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFlowTwiceOverNon3gpp.watch : Watch noFlowTwiceOverNon3gpp where read := fun es => onlyAbout (noFlowTwiceOverNon3gppCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def noRuleTwiceOverNon3gppCases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs, pdnIsMaResource, maOver .non, ruleExistsOnNon3gpp], [], [createsRules])]

/-- Nor a QoS rule that exists there. -/
abbrev noRuleTwiceOverNon3gpp : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRuleTwiceOverNon3gppCases
  demands x := x.done = false
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, true), (maOver .non, true), (ruleExistsOnNon3gpp, true)], deed := createsRules, done := false }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnIsMaResource, true), (maOver .non, true), (ruleExistsOnNon3gpp, true)], deed := createsRules, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRuleTwiceOverNon3gpp.watch : Watch noRuleTwiceOverNon3gpp where read := fun es => onlyAbout (noRuleTwiceOverNon3gppCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def ethernetSupportedAfterN1Cases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs, pdnType "Ethernet"], [], [ethernetSupported])]

/-- For a PDU session made from a PDN connection of the Ethernet PDN type, the UE takes the Ethernet PDN type in S1 mode as supported by the network, and the SMF as supported by the UE. -/
abbrev ethernetSupportedAfterN1 : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase ethernetSupportedAfterN1Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnType "Ethernet", true)], deed := ethernetSupported, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnType "Ethernet", true)], deed := ethernetSupported, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ethernetSupportedAfterN1.watch : Watch ethernetSupportedAfterN1 where read := fun es => onlyAbout (ethernetSupportedAfterN1Cases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es ++ networkSteps changesToN1 .whole es)

def releasesPdnLeftInEpsCases : List StepCase :=
  [([networkSupportsN26, pdnOn3gpp], [transferredTo5gs], [releasesPdnLocally])]

/-- The UE and the network release locally the PDN connections and EPS bearer contexts of 3GPP access not moved to 5GS. -/
abbrev releasesPdnLeftInEps : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase releasesPdnLeftInEpsCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (pdnOn3gpp, true), (transferredTo5gs, false)], deed := releasesPdnLocally, done := true }
  broken := { facts := [(networkSupportsN26, true), (pdnOn3gpp, true), (transferredTo5gs, false)], deed := releasesPdnLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesPdnLeftInEps.watch : Watch releasesPdnLeftInEps where read := fun es => onlyAbout (releasesPdnLeftInEpsCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es ++ networkSteps changesToN1 .whole es)

def flowValuesFromBearerCases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs], [], [associatesWith toFlow "the EPS bearer identity, EPS QoS parameters, extended EPS QoS parameters and traffic flow template, if any, of its EPS bearer context"]),
   ([networkSupportsN26, pdnIsMaResource, maOver .non], [], [associatesWith toFlow "the EPS bearer identity, EPS QoS parameters, extended EPS QoS parameters and traffic flow template, if any, of its EPS bearer context"])]

/-- Each QoS flow mapped from an EPS bearer context, and each QoS flow of an MA PDU session over non-3GPP access with a PDN connection as user-plane resource received in the ESM messages or tied to an EPS bearer context, gets the EPS bearer identity, the EPS QoS parameters, the extended ones and the traffic flow template, if any, of this context. -/
abbrev flowValuesFromBearer : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase flowValuesFromBearerCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true)], deed := associatesWith toFlow "the EPS bearer identity, EPS QoS parameters, extended EPS QoS parameters and traffic flow template, if any, of its EPS bearer context", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true)], deed := associatesWith toFlow "the EPS bearer identity, EPS QoS parameters, extended EPS QoS parameters and traffic flow template, if any, of its EPS bearer context", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowValuesFromBearer.watch : Watch flowValuesFromBearer where read := fun es => onlyAbout (flowValuesFromBearerCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def controlPlaneOnlyToSessionCases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs, bearersControlPlaneOnly], [], [associatesWith toSession "the control plane only indication"])]

/-- The PDU session gets the control plane only indication of the EPS bearer contexts of its PDN connection. -/
abbrev controlPlaneOnlyToSession : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase controlPlaneOnlyToSessionCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (bearersControlPlaneOnly, true)], deed := associatesWith toSession "the control plane only indication", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (bearersControlPlaneOnly, true)], deed := associatesWith toSession "the control plane only indication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlPlaneOnlyToSession.watch : Watch controlPlaneOnlyToSession where read := fun es => onlyAbout (controlPlaneOnlyToSessionCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def pairIdAndRsnToSessionCases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs, pdnPairId], [], [associatesWith toSession "the PDU session pair ID"]),
   ([networkSupportsN26, interworksTo5gs, pdnRsn], [], [associatesWith toSession "the RSN"])]

/-- It gets the PDU session pair ID, and the RSN, of the default EPS bearer context. -/
abbrev pairIdAndRsnToSession : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase pairIdAndRsnToSessionCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnPairId, true)], deed := associatesWith toSession "the PDU session pair ID", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (pdnPairId, true)], deed := associatesWith toSession "the PDU session pair ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pairIdAndRsnToSession.watch : Watch pairIdAndRsnToSession where read := fun es => onlyAbout (pairIdAndRsnToSessionCases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def imsFlowAtN1Cases : List StepCase :=
  [([networkSupportsN26, interworksTo5gs, imsBearer], [], [flowForIms])]

/-- If an EPS bearer is used for IMS signalling, the QoS flow of the default QoS rule of the PDU session is. -/
abbrev imsFlowAtN1 : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase imsFlowAtN1Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (imsBearer, true)], deed := flowForIms, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworksTo5gs, true), (imsBearer, true)], deed := flowForIms, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsFlowAtN1.watch : Watch imsFlowAtN1 where read := fun es => onlyAbout (imsFlowAtN1Cases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def determinesAlwaysOnAtN1Cases : List StepCase :=
  [([networkSupportsN26, establishedInS1], [modificationDone], [determinesAlwaysOn])]

/-- For a PDN connection made in S1 mode, until a UE-requested PDU session modification succeeds, the SMF decides the always-on PDU session indication as 6.3.2.2 says. -/
abbrev determinesAlwaysOnAtN1 : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase determinesAlwaysOnAtN1Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (establishedInS1, true), (modificationDone, false)], deed := determinesAlwaysOn, done := true }
  broken := { facts := [(networkSupportsN26, true), (establishedInS1, true), (modificationDone, false)], deed := determinesAlwaysOn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def determinesAlwaysOnAtN1.watch : Watch determinesAlwaysOnAtN1 where read := fun es => onlyAbout (determinesAlwaysOnAtN1Cases.flatMap (·.2.2)) (networkSteps changesToN1 .whole es)

end FiveG.Nas
