import FiveG.Nas.Session.Vocabulary

/-! The coordination of 5GSM with ESM without the N26 interface: what the UE moves between N1 mode and S1 mode in idle mode, the requests that it builds, and what it releases (24.501 6.1.4.2). -/
namespace FiveG.Nas

def noIdleTransferOfSomeCases : List StepCase :=
  [([emmIdle, ladnSession], [networkSupportsN26], [transfersToEps]),
   ([emmIdle, multiHomed], [networkSupportsN26], [transfersToEps]),
   ([emmIdle, sscMode 2], [networkSupportsN26], [transfersToEps]),
   ([emmIdle, sscMode 3], [networkSupportsN26], [transfersToEps])]

/-- Without N26, at a change from N1 mode to S1 mode in EMM-IDLE mode, the UE moves to EPS no PDU session for LADN, no multi-homed IPv6 PDU session, and none with SSC mode 2 or 3. -/
abbrev noIdleTransferOfSome : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noIdleTransferOfSomeCases
  demands x := x.done = false
  respected := { facts := [(emmIdle, true), (ladnSession, true), (networkSupportsN26, false)], deed := transfersToEps, done := false }
  broken := { facts := [(emmIdle, true), (ladnSession, true), (networkSupportsN26, false)], deed := transfersToEps, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIdleTransferOfSome.watch : Watch noIdleTransferOfSome where read := fun es => onlyAbout (noIdleTransferOfSomeCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def atsssInHandoverCases : List StepCase :=
  [([maOver .gpp], [networkSupportsN26], [includesAtsss])]

/-- Without N26, the PDN CONNECTIVITY REQUEST that moves an MA PDU session over 3GPP access has the ATSSS request parameter in the PCO or ePCO. -/
abbrev atsssInHandover : Rule (Step toEps) where
  sources := [⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase atsssInHandoverCases
  demands x := x.done = true
  respected := { facts := [(maOver .gpp, true), (networkSupportsN26, false)], deed := includesAtsss, done := true }
  broken := { facts := [(maOver .gpp, true), (networkSupportsN26, false)], deed := includesAtsss, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atsssInHandover.watch : Watch atsssInHandover where read := fun es => onlyAbout (atsssInHandoverCases.flatMap (·.2.2)) (ueSteps toEps .whole es)

def deletesDerivedAfterAttachCases : List StepCase :=
  [([byAttach], [networkSupportsN26, maOverBoth], [deletesDerivedRules])]

/-- Without N26, when the EPS attach after the change succeeds, the UE deletes the derived QoS rules, except those of an MA PDU session over both accesses connected to the 5GCN. -/
abbrev deletesDerivedAfterAttach : Rule (Step epsRegistrationDone .session) where
  sources := [⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deletesDerivedAfterAttachCases
  demands x := x.done = true
  respected := { facts := [(byAttach, true), (networkSupportsN26, false), (maOverBoth, false)], deed := deletesDerivedRules, done := true }
  broken := { facts := [(byAttach, true), (networkSupportsN26, false), (maOverBoth, false)], deed := deletesDerivedRules, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletesDerivedAfterAttach.watch : Watch deletesDerivedAfterAttach where read := fun es => onlyAbout (deletesDerivedAfterAttachCases.flatMap (·.2.2)) (ueSteps epsRegistrationDone .session es)

def releasesLeftWithoutN26Cases : List StepCase :=
  [([sessionOn .gpp], [networkSupportsN26, movedToEps], [releases]),
   ([movedToEps, flowLeftBehind], [networkSupportsN26], [releasesFlowsLeft]),
   ([descriptionWithoutRule], [networkSupportsN26], [releasesDescriptionsWithoutRule])]

/-- Without N26, the UE releases locally the PDU sessions and QoS flows of 3GPP access not moved to EPS, and the QoS flow descriptions tied to no QoS rule. -/
abbrev releasesLeftWithoutN26 : Rule (Step epsRegistrationDone .session) where
  sources := [⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesLeftWithoutN26Cases
  demands x := x.done = true
  respected := { facts := [(sessionOn .gpp, true), (networkSupportsN26, false), (movedToEps, false)], deed := releases, done := true }
  broken := { facts := [(sessionOn .gpp, true), (networkSupportsN26, false), (movedToEps, false)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesLeftWithoutN26.watch : Watch releasesLeftWithoutN26 where read := fun es => onlyAbout (releasesLeftWithoutN26Cases.flatMap (·.2.2)) (ueSteps epsRegistrationDone .session es)

def storesSliceWithoutN26Cases : List StepCase :=
  [([], [networkSupportsN26], [replacesStoredSlice])]

/-- Without N26, given an S-NSSAI and its PLMN ID in an ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST, the UE deletes the S-NSSAI and PLMN ID it stored, if any, and stores the new ones. -/
abbrev storesSliceWithoutN26 : Rule (Step getsSliceInEsm) where
  sources := [⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesSliceWithoutN26Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, false)], deed := replacesStoredSlice, done := true }
  broken := { facts := [(networkSupportsN26, false)], deed := replacesStoredSlice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesSliceWithoutN26.watch : Watch storesSliceWithoutN26 where read := fun es => onlyAbout (storesSliceWithoutN26Cases.flatMap (·.2.2)) (ueSteps getsSliceInEsm .whole es)

def mmeGivesSliceWithoutN26Cases : List StepCase :=
  [([], [networkSupportsN26, pdnIsForEmergency], [givesSliceInPco])]

/-- Without N26, the MME gives the UE an S-NSSAI for a PDN connection not for emergency bearer services. -/
abbrev mmeGivesSliceWithoutN26 : Rule (Step mmeActivatesDefaultBearer) where
  sources := [⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["MME"]
  applies x := x.inCase mmeGivesSliceWithoutN26Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, false), (pdnIsForEmergency, false)], deed := givesSliceInPco, done := true }
  broken := { facts := [(networkSupportsN26, false), (pdnIsForEmergency, false)], deed := givesSliceInPco, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmeGivesSliceWithoutN26.watch : Watch mmeGivesSliceWithoutN26 where read := fun es => onlyAbout (mmeGivesSliceWithoutN26Cases.flatMap (·.2.2)) (networkSteps mmeActivatesDefaultBearer .whole es)

def mmeGivesNoMappedSessionCases : List StepCase :=
  [([], [networkSupportsN26], [givesMappedSession])]

/-- It gives no mapped PDU session for a PDN connection. -/
abbrev mmeGivesNoMappedSession : Rule (Step mmeActivatesDefaultBearer) where
  sources := [⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["MME"]
  applies x := x.inCase mmeGivesNoMappedSessionCases
  demands x := x.done = false
  respected := { facts := [(networkSupportsN26, false)], deed := givesMappedSession, done := false }
  broken := { facts := [(networkSupportsN26, false)], deed := givesMappedSession, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mmeGivesNoMappedSession.watch : Watch mmeGivesNoMappedSession where read := fun es => onlyAbout (mmeGivesNoMappedSessionCases.flatMap (·.2.2)) (networkSteps mmeActivatesDefaultBearer .whole es)

def establishmentRequestTypeCases : List StepCase :=
  [([gmmIdle, idAllocated, pdnIsForEmergency], [networkSupportsN26], [setsSm requestItem "existing emergency PDU session"]),
   ([gmmIdle, idAllocated, pdnIsMaResource], [networkSupportsN26, pdnIsForEmergency], [setsSm requestItem "MA PDU request"]),
   ([gmmIdle, idAllocated], [networkSupportsN26, pdnIsForEmergency, pdnIsMaResource], [setsSm requestItem "existing PDU session"])]

/-- Without N26, the PDU SESSION ESTABLISHMENT REQUEST that moves a PDN connection with a PDU session identity to 5GS at a change in 5GMM-IDLE mode has the request type existing emergency PDU session for emergency bearer services, MA PDU request for a user-plane resource of an MA PDU session, existing PDU session otherwise. -/
abbrev establishmentRequestType : Rule (Step to5gs) where
  sources := [⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase establishmentRequestTypeCases
  demands x := x.done = true
  respected := { facts := [(gmmIdle, true), (idAllocated, true), (pdnIsForEmergency, true), (networkSupportsN26, false)], deed := setsSm requestItem "existing emergency PDU session", done := true }
  broken := { facts := [(gmmIdle, true), (idAllocated, true), (pdnIsForEmergency, true), (networkSupportsN26, false)], deed := setsSm requestItem "existing emergency PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentRequestType.watch : Watch establishmentRequestType where read := fun es => onlyAbout (establishmentRequestTypeCases.flatMap (·.2.2)) (ueSteps to5gs .whole es)

def establishmentSessionTypeCases : List StepCase :=
  [([gmmIdle, idAllocated, pdnType "non-IP", localInfo "Ethernet"], [networkSupportsN26], [setsSm sessionTypeField "Ethernet"]),
   ([gmmIdle, idAllocated, pdnType "non-IP", localInfo "Unstructured"], [networkSupportsN26], [setsSm sessionTypeField "Unstructured"]),
   ([gmmIdle, idAllocated, pdnType "non-IP"], [networkSupportsN26, localInfo "Ethernet", localInfo "Unstructured"], [setsSm sessionTypeField "Unstructured"]),
   ([gmmIdle, idAllocated, pdnType "IPv4"], [networkSupportsN26], [setsSm sessionTypeField "IPv4"]),
   ([gmmIdle, idAllocated, pdnType "IPv6"], [networkSupportsN26], [setsSm sessionTypeField "IPv6"]),
   ([gmmIdle, idAllocated, pdnType "IPv4v6"], [networkSupportsN26], [setsSm sessionTypeField "IPv4v6"]),
   ([gmmIdle, idAllocated, pdnType "Ethernet"], [networkSupportsN26], [setsSm sessionTypeField "Ethernet"])]

/-- Its PDU session type is, for a non-IP PDN type, the Ethernet or Unstructured that the UE has locally for the connection, or Unstructured; the same as the PDN type for IPv4, IPv6, IPv4v6 and Ethernet. -/
abbrev establishmentSessionType : Rule (Step to5gs) where
  sources := [⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase establishmentSessionTypeCases
  demands x := x.done = true
  respected := { facts := [(gmmIdle, true), (idAllocated, true), (pdnType "non-IP", true), (localInfo "Ethernet", true), (networkSupportsN26, false)], deed := setsSm sessionTypeField "Ethernet", done := true }
  broken := { facts := [(gmmIdle, true), (idAllocated, true), (pdnType "non-IP", true), (localInfo "Ethernet", true), (networkSupportsN26, false)], deed := setsSm sessionTypeField "Ethernet", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentSessionType.watch : Watch establishmentSessionType where read := fun es => onlyAbout (establishmentSessionTypeCases.flatMap (·.2.2)) (ueSteps to5gs .whole es)

def establishmentDnnAndIdCases : List StepCase :=
  [([gmmIdle, idAllocated], [networkSupportsN26, pdnIsForEmergency], [mapsApnToDnn]),
   ([gmmIdle, idAllocated], [networkSupportsN26], [setsSm sessionIdIe "the PDU session identity given in the PDN CONNECTIVITY REQUEST, or the one of the default EPS bearer context", setsSm sscModeField "SSC mode 1"])]

/-- Its DNN is mapped from the APN unless the PDN connection is for emergency; its PDU session ID is the one that the UE gave in the PDN CONNECTIVITY REQUEST or the one tied to the default EPS bearer context; its SSC mode is SSC mode 1. -/
abbrev establishmentDnnAndId : Rule (Step to5gs) where
  sources := [⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase establishmentDnnAndIdCases
  demands x := x.done = true
  respected := { facts := [(gmmIdle, true), (idAllocated, true), (networkSupportsN26, false), (pdnIsForEmergency, false)], deed := mapsApnToDnn, done := true }
  broken := { facts := [(gmmIdle, true), (idAllocated, true), (networkSupportsN26, false), (pdnIsForEmergency, false)], deed := mapsApnToDnn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentDnnAndId.watch : Watch establishmentDnnAndId where read := fun es => onlyAbout (establishmentDnnAndIdCases.flatMap (·.2.2)) (ueSteps to5gs .whole es)

def establishmentSliceCases : List StepCase :=
  [([gmmIdle, idAllocated, sliceFromNetwork], [networkSupportsN26, pdnIsForEmergency], [setsSm sliceIe "the S-NSSAI given in the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST"]),
   ([gmmIdle, idAllocated, sliceAssociated], [networkSupportsN26, pdnIsForEmergency, sliceFromNetwork], [setsSm sliceIe "the S-NSSAI of the default EPS bearer context"])]

/-- For a non-emergency PDU session, its S-NSSAI is the one that the network gave in the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST, if it did, or else the one tied to the default EPS bearer context, if any. -/
abbrev establishmentSlice : Rule (Step to5gs) where
  sources := [⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase establishmentSliceCases
  demands x := x.done = true
  respected := { facts := [(gmmIdle, true), (idAllocated, true), (sliceFromNetwork, true), (networkSupportsN26, false), (pdnIsForEmergency, false)], deed := setsSm sliceIe "the S-NSSAI given in the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST", done := true }
  broken := { facts := [(gmmIdle, true), (idAllocated, true), (sliceFromNetwork, true), (networkSupportsN26, false), (pdnIsForEmergency, false)], deed := setsSm sliceIe "the S-NSSAI given in the ACTIVATE DEFAULT EPS BEARER CONTEXT REQUEST", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentSlice.watch : Watch establishmentSlice where read := fun es => onlyAbout (establishmentSliceCases.flatMap (·.2.2)) (ueSteps to5gs .whole es)

def releasesPdnLeftWithoutN26Cases : List StepCase :=
  [([pdnOn3gpp], [networkSupportsN26, transferredTo5gs], [releasesPdnLocally])]

/-- Without N26, the UE releases locally the PDN connections and EPS bearers of 3GPP access not moved to 5GS. -/
abbrev releasesPdnLeftWithoutN26 : Rule (Step changesToN1) where
  sources := [⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesPdnLeftWithoutN26Cases
  demands x := x.done = true
  respected := { facts := [(pdnOn3gpp, true), (networkSupportsN26, false), (transferredTo5gs, false)], deed := releasesPdnLocally, done := true }
  broken := { facts := [(pdnOn3gpp, true), (networkSupportsN26, false), (transferredTo5gs, false)], deed := releasesPdnLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesPdnLeftWithoutN26.watch : Watch releasesPdnLeftWithoutN26 where read := fun es => onlyAbout (releasesPdnLeftWithoutN26Cases.flatMap (·.2.2)) (ueSteps changesToN1 .whole es)

def urspReportsAtTransferCases : List StepCase :=
  [([supportsUrspReporting, reportRequired], [networkSupportsN26], [includesUrspReports])]

/-- Without N26, a UE that supports reporting the enforcement of URSP rules and is to report a rule newly enforced in S1 mode puts the URSP rule enforcement reports IE in the PDU SESSION ESTABLISHMENT REQUEST that moves a PDN connection. -/
abbrev urspReportsAtTransfer : Rule (Step to5gs) where
  sources := [⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase urspReportsAtTransferCases
  demands x := x.done = true
  respected := { facts := [(supportsUrspReporting, true), (reportRequired, true), (networkSupportsN26, false)], deed := includesUrspReports, done := true }
  broken := { facts := [(supportsUrspReporting, true), (reportRequired, true), (networkSupportsN26, false)], deed := includesUrspReports, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urspReportsAtTransfer.watch : Watch urspReportsAtTransfer where read := fun es => onlyAbout (urspReportsAtTransferCases.flatMap (·.2.2)) (ueSteps to5gs .whole es)

end FiveG.Nas
