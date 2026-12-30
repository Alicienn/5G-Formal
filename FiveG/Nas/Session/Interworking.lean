import FiveG.Nas.Session.Vocabulary
import FiveG.Nas.Session.Basics

/-! The coordination of 5GSM with ESM with the N26 interface, from N1 mode to S1 mode: mapped EPS bearer contexts, EPS bearer contexts made from PDU sessions, what is kept, and what follows the EPS attach or tracking area update; PDN connections made in S1 mode; changes of mapped EPS bearer contexts and QoS flows (24.501 6.1.4.1). -/
namespace FiveG.Nas

def noMappedForSomeSessionsCases : List StepCase :=
  [([], [networkSupportsN26], [givesMapped]),
   ([ladnSession], [], [givesMapped]),
   ([multiHomed], [], [givesMapped]),
   ([sscMode 2], [], [givesMapped]),
   ([sscMode 3], [], [givesMapped])]

/-- The SMF gives no mapped EPS bearer context for any PDU session when the network has no N26 interface, and, with N26, none for a PDU session for LADN, a multi-homed IPv6 PDU session, or one with SSC mode 2 or 3. -/
abbrev noMappedForSomeSessions : Rule (Step givesSessionParameters) where
  sources := [⟨"24.501", "6.1.4.1"⟩, ⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noMappedForSomeSessionsCases
  demands x := x.done = false
  respected := { facts := [(networkSupportsN26, false)], deed := givesMapped, done := false }
  broken := { facts := [(networkSupportsN26, false)], deed := givesMapped, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMappedForSomeSessions.watch : Watch noMappedForSomeSessions where read := fun es => onlyAbout (noMappedForSomeSessionsCases.flatMap (·.2.2)) (networkSteps givesSessionParameters .whole es)

def mayDropUnwantedMappedCases : List StepCase :=
  [([mappedGiven, ladnSession], [], [deletesMapped]),
   ([mappedGiven, multiHomed], [], [deletesMapped]),
   ([mappedGiven, sscMode 2], [], [deletesMapped]),
   ([mappedGiven, sscMode 3], [], [deletesMapped])]

/-- A UE that gets one for such a PDU session may delete it locally. -/
abbrev mayDropUnwantedMapped : Rule (Step getsSessionQos) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayDropUnwantedMappedCases
  demands x := x.done = true
  respected := { facts := [(mappedGiven, true), (ladnSession, true)], deed := deletesMapped, done := true }
  broken := { facts := [(mappedGiven, true), (ladnSession, true)], deed := deletesMapped, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDropUnwantedMapped.watch : Watch mayDropUnwantedMapped where read := fun es => onlyAbout (mayDropUnwantedMappedCases.flatMap (·.2.2)) (ueSteps getsSessionQos .whole es)

def oneMappedSetInMaSessionCases : List StepCase :=
  [([maSession, mappedGiven], [], [keepsOneMappedSet])]

/-- An MA PDU session has one set of mapped EPS bearer contexts. -/
abbrev oneMappedSetInMaSession : Rule (Step getsSessionQos) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase oneMappedSetInMaSessionCases
  demands x := x.done = true
  respected := { facts := [(maSession, true), (mappedGiven, true)], deed := keepsOneMappedSet, done := true }
  broken := { facts := [(maSession, true), (mappedGiven, true)], deed := keepsOneMappedSet, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneMappedSetInMaSession.watch : Watch oneMappedSetInMaSession where read := fun es => onlyAbout (oneMappedSetInMaSessionCases.flatMap (·.2.2)) (ueSteps getsSessionQos .whole es)

def mayGiveMappedOverEitherAccessCases : List StepCase :=
  [([maSession], [], [givesMappedViaEither])]

/-- The network may give this set over either access of the MA PDU session. -/
abbrev mayGiveMappedOverEitherAccess : Rule (Step givesSessionParameters) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveMappedOverEitherAccessCases
  demands x := x.done = true
  respected := { facts := [(maSession, true)], deed := givesMappedViaEither, done := true }
  broken := { facts := [(maSession, true)], deed := givesMappedViaEither, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveMappedOverEitherAccess.watch : Watch mayGiveMappedOverEitherAccess where read := fun es => onlyAbout (mayGiveMappedOverEitherAccessCases.flatMap (·.2.2)) (networkSteps givesSessionParameters .whole es)

def processesMappedInCommandCases : List StepCase :=
  [([], [], [processesMappedInOrder])]

/-- Mapped EPS bearer contexts of a PDU SESSION MODIFICATION COMMAND are processed one after the other from the first. -/
abbrev processesMappedInCommand : Rule (Step getsMappedInCommand) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase processesMappedInCommandCases
  demands x := x.done = true
  respected := { facts := [], deed := processesMappedInOrder, done := true }
  broken := { facts := [], deed := processesMappedInOrder, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def processesMappedInCommand.watch : Watch processesMappedInCommand where read := fun es => onlyAbout (processesMappedInCommandCases.flatMap (·.2.2)) (ueSteps getsMappedInCommand .whole es)

def replacesMappedValuesCases : List StepCase :=
  [([newMappedValue], [], [replacesMappedValue])]

/-- A new EPS bearer identity, new EPS QoS parameters, extended ones, a new APN-AMBR or extended APN-AMBR for a QoS flow replace the old associations of the flow. -/
abbrev replacesMappedValues : Rule (Step getsMappedInCommand) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase replacesMappedValuesCases
  demands x := x.done = true
  respected := { facts := [(newMappedValue, true)], deed := replacesMappedValue, done := true }
  broken := { facts := [(newMappedValue, true)], deed := replacesMappedValue, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacesMappedValues.watch : Watch replacesMappedValues where read := fun es => onlyAbout (replacesMappedValuesCases.flatMap (·.2.2)) (ueSteps getsMappedInCommand .whole es)

def checksNewTftCases : List StepCase :=
  [([newTft], [], [checksTft])]

/-- A new traffic flow template for a QoS flow is checked for the TFT errors of 6.3.2.3. -/
abbrev checksNewTft : Rule (Step getsMappedInCommand) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase checksNewTftCases
  demands x := x.done = true
  respected := { facts := [(newTft, true)], deed := checksTft, done := true }
  broken := { facts := [(newTft, true)], deed := checksTft, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksNewTft.watch : Watch checksNewTft where read := fun es => onlyAbout (checksNewTftCases.flatMap (·.2.2)) (ueSteps getsMappedInCommand .whole es)

def deletesBearerOfDeletedFlowCases : List StepCase :=
  [([], [otherFlowOnBearer], [deletesBearerInfo])]

/-- When a QoS flow is deleted, the UE and the network delete the EPS bearer context information mapped from it, unless another QoS flow is associated with this EPS bearer context. -/
abbrev deletesBearerOfDeletedFlow : Rule (Step flowDeleted) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase deletesBearerOfDeletedFlowCases
  demands x := x.done = true
  respected := { facts := [(otherFlowOnBearer, false)], deed := deletesBearerInfo, done := true }
  broken := { facts := [(otherFlowOnBearer, false)], deed := deletesBearerInfo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletesBearerOfDeletedFlow.watch : Watch deletesBearerOfDeletedFlow where read := fun es => onlyAbout (deletesBearerOfDeletedFlowCases.flatMap (·.2.2)) (ueSteps flowDeleted .whole es ++ networkSteps flowDeleted .whole es)

/-- So too when the EPS bearer identity of a QoS flow is deleted. -/
abbrev deletesBearerOfDeletedEbi : Rule (Step ebiDeleted) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase deletesBearerOfDeletedFlowCases
  demands x := x.done = true
  respected := { facts := [(otherFlowOnBearer, false)], deed := deletesBearerInfo, done := true }
  broken := { facts := [(otherFlowOnBearer, false)], deed := deletesBearerInfo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletesBearerOfDeletedEbi.watch : Watch deletesBearerOfDeletedEbi where read := fun es => onlyAbout (deletesBearerOfDeletedFlowCases.flatMap (·.2.2)) (ueSteps ebiDeleted .whole es ++ networkSteps ebiDeleted .whole es)

def deletesFlowsOfReleasedBearerCases : List StepCase :=
  [([], [], [deletesFromBearer])]

/-- When an EPS bearer is released, the UE and the network delete the QoS flow descriptions and QoS rules mapped from it. -/
abbrev deletesFlowsOfReleasedBearer : Rule (Step bearerReleased) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase deletesFlowsOfReleasedBearerCases
  demands x := x.done = true
  respected := { facts := [], deed := deletesFromBearer, done := true }
  broken := { facts := [], deed := deletesFromBearer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletesFlowsOfReleasedBearer.watch : Watch deletesFlowsOfReleasedBearer where read := fun es => onlyAbout (deletesFlowsOfReleasedBearerCases.flatMap (·.2.2)) (ueSteps bearerReleased .whole es ++ networkSteps bearerReleased .whole es)

def dropsEbisAtHandoverCases : List StepCase :=
  [([], [], [deletesEbis])]

/-- Handing over a PDU session from 3GPP access to non-3GPP access, the UE deletes its EPS bearer identities locally when it gets the PDU SESSION ESTABLISHMENT ACCEPT. -/
abbrev dropsEbisAtHandover : Rule (Step handoverToNon3gppAccepted) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsEbisAtHandoverCases
  demands x := x.done = true
  respected := { facts := [], deed := deletesEbis, done := true }
  broken := { facts := [], deed := deletesEbis, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsEbisAtHandover.watch : Watch dropsEbisAtHandover where read := fun es => onlyAbout (dropsEbisAtHandoverCases.flatMap (·.2.2)) (ueSteps handoverToNon3gppAccepted .whole es)

/-- The network deletes them locally after the handover succeeds. -/
abbrev networkDropsEbisAtHandover : Rule (Step handoverToNon3gppDone) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase dropsEbisAtHandoverCases
  demands x := x.done = true
  respected := { facts := [], deed := deletesEbis, done := true }
  broken := { facts := [], deed := deletesEbis, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkDropsEbisAtHandover.watch : Watch networkDropsEbisAtHandover where read := fun es => onlyAbout (dropsEbisAtHandoverCases.flatMap (·.2.2)) (networkSteps handoverToNon3gppDone .whole es)

def createsBearersFromSessionCases : List StepCase :=
  [([networkSupportsN26, interworks], [], [createsDefaultBearer]),
   ([networkSupportsN26, interworks, dedicatedMapped], [], [createsDedicatedBearers])]

/-- At a change from N1 mode to S1 mode with N26, the UE makes the default EPS bearer context of each PDU session that supports interworking with EPS, and its dedicated ones, from the mapped EPS bearer contexts or the associations of its QoS flows with mapped EPS bearers. -/
abbrev createsBearersFromSession : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase createsBearersFromSessionCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true)], deed := createsDefaultBearer, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true)], deed := createsDefaultBearer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createsBearersFromSession.watch : Watch createsBearersFromSession where read := fun es => onlyAbout (createsBearersFromSessionCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def defaultBearerTakesDefaultEbiCases : List StepCase :=
  [([networkSupportsN26, interworks], [noDefaultEbi, noDefaultMapped], [defaultBearerEbi])]

/-- The EPS bearer identity of the QoS flow of the default QoS rule becomes the one of the default bearer of the PDN connection. -/
abbrev defaultBearerTakesDefaultEbi : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase defaultBearerTakesDefaultEbiCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true), (noDefaultEbi, false), (noDefaultMapped, false)], deed := defaultBearerEbi, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true), (noDefaultEbi, false), (noDefaultMapped, false)], deed := defaultBearerEbi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultBearerTakesDefaultEbi.watch : Watch defaultBearerTakesDefaultEbi where read := fun es => onlyAbout (defaultBearerTakesDefaultEbiCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def releasesWithoutDefaultEbiCases : List StepCase :=
  [([networkSupportsN26, sessionOn .gpp, noDefaultEbi], [maOverBoth], [releases]),
   ([networkSupportsN26, sessionOn .gpp, noDefaultMapped], [maOverBoth], [releases]),
   ([networkSupportsN26, sessionOn .gpp, noDefaultEbi, maOverBoth], [], [releasesUserPlane .gpp, considersOnlyOverNon3gpp]),
   ([networkSupportsN26, sessionOn .gpp, noDefaultMapped, maOverBoth], [], [releasesUserPlane .gpp, considersOnlyOverNon3gpp])]

/-- A PDU session of 3GPP access whose default QoS rule has a QoS flow without EPS bearer identity, or one without mapped EPS bearer context, is released locally; an MA PDU session over both accesses is released locally over 3GPP access only, and is then over non-3GPP access only. -/
abbrev releasesWithoutDefaultEbi : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesWithoutDefaultEbiCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (sessionOn .gpp, true), (noDefaultEbi, true), (maOverBoth, false)], deed := releases, done := true }
  broken := { facts := [(networkSupportsN26, true), (sessionOn .gpp, true), (noDefaultEbi, true), (maOverBoth, false)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesWithoutDefaultEbi.watch : Watch releasesWithoutDefaultEbi where read := fun es => onlyAbout (releasesWithoutDefaultEbiCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def deletesRulesWithoutEbiCases : List StepCase :=
  [([networkSupportsN26, sessionOn .gpp, flowWithoutEbi], [maOverBoth], [deletesFlowRules]),
   ([networkSupportsN26, sessionOn .gpp, flowWithoutMapped], [maOverBoth], [deletesFlowRules])]

/-- Of a PDU session of 3GPP access that is not an MA PDU session over both accesses, the UE deletes locally the QoS rules and QoS flow descriptions of a QoS flow of another rule than the default one without EPS bearer identity, or without mapped EPS bearer context for it. -/
abbrev deletesRulesWithoutEbi : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deletesRulesWithoutEbiCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (sessionOn .gpp, true), (flowWithoutEbi, true), (maOverBoth, false)], deed := deletesFlowRules, done := true }
  broken := { facts := [(networkSupportsN26, true), (sessionOn .gpp, true), (flowWithoutEbi, true), (maOverBoth, false)], deed := deletesFlowRules, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletesRulesWithoutEbi.watch : Watch deletesRulesWithoutEbi where read := fun es => onlyAbout (deletesRulesWithoutEbiCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def pdnTypeFromSessionTypeCases : List StepCase :=
  [([networkSupportsN26, interworks, sessionType "Unstructured"], [], [setsSm pdnTypeField "non-IP"]),
   ([networkSupportsN26, interworks, sessionType "IPv4"], [], [setsSm pdnTypeField "IPv4"]),
   ([networkSupportsN26, interworks, sessionType "IPv6"], [], [setsSm pdnTypeField "IPv6"]),
   ([networkSupportsN26, interworks, sessionType "IPv4v6"], [], [setsSm pdnTypeField "IPv4v6"]),
   ([networkSupportsN26, interworks, sessionType "Ethernet"], [ueEthernetS1], [setsSm pdnTypeField "non-IP"]),
   ([networkSupportsN26, interworks, sessionType "Ethernet"], [nwEthernetS1], [setsSm pdnTypeField "non-IP"]),
   ([networkSupportsN26, interworks, sessionType "Ethernet", ueEthernetS1, nwEthernetS1], [], [setsSm pdnTypeField "Ethernet"])]

/-- The PDN type of the default EPS bearer context is non-IP for an Unstructured PDU session, the same for IPv4, IPv6 and IPv4v6, Ethernet for an Ethernet PDU session if the UE and the network support the Ethernet PDN type in S1 mode, non-IP otherwise. -/
abbrev pdnTypeFromSessionType : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase pdnTypeFromSessionTypeCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true), (sessionType "Unstructured", true)], deed := setsSm pdnTypeField "non-IP", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true), (sessionType "Unstructured", true)], deed := setsSm pdnTypeField "non-IP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdnTypeFromSessionType.watch : Watch pdnTypeFromSessionType where read := fun es => onlyAbout (pdnTypeFromSessionTypeCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def pdnAddressFromPduAddressCases : List StepCase :=
  [([networkSupportsN26, interworks, sessionType "IPv4"], [], [mapsAddress]),
   ([networkSupportsN26, interworks, sessionType "IPv6"], [], [mapsAddress]),
   ([networkSupportsN26, interworks, sessionType "IPv4v6"], [], [mapsAddress]),
   ([networkSupportsN26, interworks, sessionType "Ethernet"], [], [pdnAddressZero]),
   ([networkSupportsN26, interworks, sessionType "Unstructured"], [], [pdnAddressZero])]

/-- Its PDN address is the PDU address for an IPv4, IPv6 or IPv4v6 PDU session, zero for an Ethernet or Unstructured one. -/
abbrev pdnAddressFromPduAddress : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase pdnAddressFromPduAddressCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true), (sessionType "IPv4", true)], deed := mapsAddress, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true), (sessionType "IPv4", true)], deed := mapsAddress, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdnAddressFromPduAddress.watch : Watch pdnAddressFromPduAddress where read := fun es => onlyAbout (pdnAddressFromPduAddressCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def apnFromDnnCases : List StepCase :=
  [([networkSupportsN26, interworks], [emergencySession], [mapsDnnToApn])]

/-- Its APN is mapped from the DNN, unless the PDU session is an emergency one. -/
abbrev apnFromDnn : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase apnFromDnnCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true), (emergencySession, false)], deed := mapsDnnToApn, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true), (emergencySession, false)], deed := mapsDnnToApn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def apnFromDnn.watch : Watch apnFromDnn where read := fun es => onlyAbout (apnFromDnnCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def apnAmbrFromMappedCases : List StepCase :=
  [([networkSupportsN26, interworks], [], [mapsApnAmbr])]

/-- Its APN-AMBR and extended APN-AMBR are those received for the default EPS bearer context among the mapped ones. -/
abbrev apnAmbrFromMapped : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase apnAmbrFromMappedCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true)], deed := mapsApnAmbr, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true)], deed := mapsApnAmbr, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def apnAmbrFromMapped.watch : Watch apnAmbrFromMapped where read := fun es => onlyAbout (apnAmbrFromMappedCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def mappedBearerStatesCases : List StepCase :=
  [([networkSupportsN26, interworks, sessionState stateActive], [towardsNbS1], [setsMappedState allMappedBearers bearerActive]),
   ([networkSupportsN26, interworks, sessionState stateModificationPending], [towardsNbS1], [setsMappedState allMappedBearers bearerActive]),
   ([networkSupportsN26, interworks, sessionState stateInactivePending], [towardsNbS1], [setsMappedState allMappedBearers bearerActive]),
   ([networkSupportsN26, interworks, sessionState stateActive, towardsNbS1], [], [setsMappedState defaultMapped bearerActive]),
   ([networkSupportsN26, interworks, sessionState stateModificationPending, towardsNbS1], [], [setsMappedState defaultMapped bearerActive]),
   ([networkSupportsN26, interworks, sessionState stateInactivePending, towardsNbS1], [], [setsMappedState defaultMapped bearerActive]),
   ([networkSupportsN26, interworks, sessionState stateActive, towardsNbS1, fromWbN1], [], [setsMappedState dedicatedMappedOnes bearerInactive]),
   ([networkSupportsN26, interworks, sessionState stateModificationPending, towardsNbS1, fromWbN1], [], [setsMappedState dedicatedMappedOnes bearerInactive]),
   ([networkSupportsN26, interworks, sessionState stateInactivePending, towardsNbS1, fromWbN1], [], [setsMappedState dedicatedMappedOnes bearerInactive]),
   ([networkSupportsN26, interworks, sessionState stateActivePending], [], [setsMappedState allMappedBearers bearerInactive]),
   ([networkSupportsN26, interworks, sessionState stateInactive], [], [setsMappedState allMappedBearers bearerInactive])]

/-- For a PDU session in PDU SESSION ACTIVE, PDU SESSION MODIFICATION PENDING or PDU SESSION INACTIVE PENDING, the mapped EPS bearer contexts become active towards WB-S1 mode; towards NB-S1 mode the default one becomes active, and the dedicated ones inactive when coming from WB-N1 mode. For a PDU session in another state they become inactive. -/
abbrev mappedBearerStates : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mappedBearerStatesCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true), (sessionState stateActive, true), (towardsNbS1, false)], deed := setsMappedState allMappedBearers bearerActive, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true), (sessionState stateActive, true), (towardsNbS1, false)], deed := setsMappedState allMappedBearers bearerActive, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappedBearerStates.watch : Watch mappedBearerStates where read := fun es => onlyAbout (mappedBearerStatesCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def bearerValuesFromMappedCases : List StepCase :=
  [([networkSupportsN26, interworks], [], [bearerGets "EPS bearer identity received, or associated with the QoS flow", bearerGets "EPS QoS parameters received, or associated with the QoS flow", bearerGets "extended EPS QoS parameters received, or associated with the QoS flow", bearerGets "traffic flow template received, or stored for the QoS flow if any"])]

/-- Each EPS bearer context takes the EPS bearer identity, EPS QoS parameters, extended EPS QoS parameters and traffic flow template of the mapped EPS bearer context received, or those associated with the QoS flow. -/
abbrev bearerValuesFromMapped : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase bearerValuesFromMappedCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true)], deed := bearerGets "EPS bearer identity received, or associated with the QoS flow", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true)], deed := bearerGets "EPS bearer identity received, or associated with the QoS flow", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bearerValuesFromMapped.watch : Watch bearerValuesFromMapped where read := fun es => onlyAbout (bearerValuesFromMappedCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def associatesSessionWithBearersCases : List StepCase :=
  [([networkSupportsN26, interworks], [], [associatesWith toDefaultBearer "the PDU session identity, the S-NSSAI and the session-AMBR", associatesWith toBearer "the QoS rules and QoS flow descriptions of its QoS flows"])]

/-- After the change, the UE ties the PDU session identity, the S-NSSAI and the session-AMBR to the default EPS bearer context, and the QoS rules and QoS flow descriptions of the QoS flows to the EPS bearer context mapped from them. -/
abbrev associatesSessionWithBearers : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase associatesSessionWithBearersCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true)], deed := associatesWith toDefaultBearer "the PDU session identity, the S-NSSAI and the session-AMBR", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true)], deed := associatesWith toDefaultBearer "the PDU session identity, the S-NSSAI and the session-AMBR", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associatesSessionWithBearers.watch : Watch associatesSessionWithBearers where read := fun es => onlyAbout (associatesSessionWithBearersCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def controlPlaneOnlyToBearersCases : List StepCase :=
  [([networkSupportsN26, interworks, controlPlaneOnly], [], [associatesWith toBearers "the control plane only indication"])]

/-- The EPS bearer contexts of a PDU session with the control plane only indication get this indication. -/
abbrev controlPlaneOnlyToBearers : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase controlPlaneOnlyToBearersCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true), (controlPlaneOnly, true)], deed := associatesWith toBearers "the control plane only indication", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true), (controlPlaneOnly, true)], deed := associatesWith toBearers "the control plane only indication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlPlaneOnlyToBearers.watch : Watch controlPlaneOnlyToBearers where read := fun es => onlyAbout (controlPlaneOnlyToBearersCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def pairIdAndRsnToBearerCases : List StepCase :=
  [([networkSupportsN26, interworks, pairIdSession], [], [associatesWith toDefaultBearer "the PDU session pair ID"]),
   ([networkSupportsN26, interworks, rsnSession], [], [associatesWith toDefaultBearer "the RSN"])]

/-- The default EPS bearer context gets the PDU session pair ID, and the RSN, of the PDU session. -/
abbrev pairIdAndRsnToBearer : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase pairIdAndRsnToBearerCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true), (pairIdSession, true)], deed := associatesWith toDefaultBearer "the PDU session pair ID", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true), (pairIdSession, true)], deed := associatesWith toDefaultBearer "the PDU session pair ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pairIdAndRsnToBearer.watch : Watch pairIdAndRsnToBearer where read := fun es => onlyAbout (pairIdAndRsnToBearerCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def urspIndicatorsToBearerCases : List StepCase :=
  [([networkSupportsN26, interworks, urspIndicatorExchanged], [], [associatesWith toDefaultBearer "the URSP provisioning in EPS support indicators"]),
   ([networkSupportsN26, interworks, urspIndicatorsSession], [], [associatesWith toDefaultBearer "the URSP provisioning in EPS support indicators"])]

/-- It gets the URSP provisioning in EPS support indicators if the UE sent and received this indicator in the PDU session, or if the session has them. -/
abbrev urspIndicatorsToBearer : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase urspIndicatorsToBearerCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true), (urspIndicatorExchanged, true)], deed := associatesWith toDefaultBearer "the URSP provisioning in EPS support indicators", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true), (urspIndicatorExchanged, true)], deed := associatesWith toDefaultBearer "the URSP provisioning in EPS support indicators", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urspIndicatorsToBearer.watch : Watch urspIndicatorsToBearer where read := fun es => onlyAbout (urspIndicatorsToBearerCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def keepsSessionTypeInS1Cases : List StepCase :=
  [([networkSupportsN26, interworks, ueNonIpS1, sessionType "Ethernet"], [], [maintains "the PDU session type"]),
   ([networkSupportsN26, interworks, ueNonIpS1, sessionType "Unstructured"], [], [maintains "the PDU session type"])]

/-- For a UE that supports the non-IP PDN type, the UE and the SMF keep the Ethernet or Unstructured PDU session type until the PDN connection is released. -/
abbrev keepsSessionTypeInS1 : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase keepsSessionTypeInS1Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true), (ueNonIpS1, true), (sessionType "Ethernet", true)], deed := maintains "the PDU session type", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true), (ueNonIpS1, true), (sessionType "Ethernet", true)], deed := maintains "the PDU session type", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsSessionTypeInS1.watch : Watch keepsSessionTypeInS1 where read := fun es => onlyAbout (keepsSessionTypeInS1Cases.flatMap (·.2.2)) (ueSteps changesToS1 .session es ++ networkSteps changesToS1 .session es)

def keepsAttributesInS1Cases : List StepCase :=
  [([networkSupportsN26, interworks], [], [maintains "the always-on PDU session indication", maintains "the maximum number of supported packet filters", maintains "the support of reflective QoS", maintains "the maximum data rates per UE for user-plane integrity protection", maintains "the support of multi-homed IPv6 PDU session"])]

/-- They keep until then the always-on PDU session indication, the maximum number of packet filters, the support of reflective QoS, the maximum data rates for user-plane integrity protection of the UE in both directions, and the support of multi-homed IPv6 PDU sessions. -/
abbrev keepsAttributesInS1 : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase keepsAttributesInS1Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true)], deed := maintains "the always-on PDU session indication", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true)], deed := maintains "the always-on PDU session indication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsAttributesInS1.watch : Watch keepsAttributesInS1 where read := fun es => onlyAbout (keepsAttributesInS1Cases.flatMap (·.2.2)) (ueSteps changesToS1 .session es ++ networkSteps changesToS1 .session es)

def maLegInS1Cases : List StepCase :=
  [([networkSupportsN26, interworks, maOver .gpp], [], [pdnLegOfMa])]

/-- For an MA PDU session over 3GPP access, the PDN connection of its default EPS bearer is a user-plane resource of the MA PDU session. -/
abbrev maLegInS1 : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase maLegInS1Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true), (maOver .gpp, true)], deed := pdnLegOfMa, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true), (maOver .gpp, true)], deed := pdnLegOfMa, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maLegInS1.watch : Watch maLegInS1 where read := fun es => onlyAbout (maLegInS1Cases.flatMap (·.2.2)) (ueSteps changesToS1 .session es ++ networkSteps changesToS1 .session es)

def deemsFeaturesInS1Cases : List StepCase :=
  [([networkSupportsN26, interworks, singleRegistration], [], [deemsSupported "PS data off", deemsSupported "Local address in TFT"])]

/-- A UE in single-registration mode takes PS data off and local addresses in TFT as supported by the network on the PDN connection. -/
abbrev deemsFeaturesInS1 : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deemsFeaturesInS1Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true), (singleRegistration, true)], deed := deemsSupported "PS data off", done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true), (singleRegistration, true)], deed := deemsSupported "PS data off", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deemsFeaturesInS1.watch : Watch deemsFeaturesInS1 where read := fun es => onlyAbout (deemsFeaturesInS1Cases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def imsBearerInS1Cases : List StepCase :=
  [([networkSupportsN26, interworks, imsSignallingFlow], [], [bearerForIms])]

/-- The EPS bearer of a QoS flow used for IMS signalling becomes the EPS bearer for IMS signalling. -/
abbrev imsBearerInS1 : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase imsBearerInS1Cases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (interworks, true), (imsSignallingFlow, true)], deed := bearerForIms, done := true }
  broken := { facts := [(networkSupportsN26, true), (interworks, true), (imsSignallingFlow, true)], deed := bearerForIms, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsBearerInS1.watch : Watch imsBearerInS1 where read := fun es => onlyAbout (imsBearerInS1Cases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

/-- A PDU session with multicast MBS sessions: the UE leaves them locally and the network takes the UE as removed from them. -/
abbrev leavesMulticastInS1 : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩, ⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase srvccLeavesMulticastCases
  demands x := x.done = true
  respected := { facts := [(inMulticast, true)], deed := leavesMulticast, done := true }
  broken := { facts := [(inMulticast, true)], deed := leavesMulticast, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesMulticastInS1.watch : Watch leavesMulticastInS1 where read := fun es => onlyAbout (srvccLeavesMulticastCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es ++ networkSteps changesToS1 .session es)

def deletesDerivedAfterEpsCases : List StepCase :=
  [([networkSupportsN26, movedToEps], [maOverBoth], [deletesDerivedRules])]

/-- When the EPS attach or tracking area update after the change succeeds, the UE deletes the derived QoS rules of each PDU session moved to EPS, except an MA PDU session over both accesses. -/
abbrev deletesDerivedAfterEps : Rule (Step epsRegistrationDone .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deletesDerivedAfterEpsCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (movedToEps, true), (maOverBoth, false)], deed := deletesDerivedRules, done := true }
  broken := { facts := [(networkSupportsN26, true), (movedToEps, true), (maOverBoth, false)], deed := deletesDerivedRules, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletesDerivedAfterEps.watch : Watch deletesDerivedAfterEps where read := fun es => onlyAbout (deletesDerivedAfterEpsCases.flatMap (·.2.2)) (ueSteps epsRegistrationDone .session es)

def releasesSessionsLeftIn5gsCases : List StepCase :=
  [([networkSupportsN26, sessionOn .gpp], [movedToEps, maOverBoth], [releases])]

/-- The UE and the SMF release locally the PDU sessions of 3GPP access not moved to EPS, with the same exception. -/
abbrev releasesSessionsLeftIn5gs : Rule (Step epsRegistrationDone .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase releasesSessionsLeftIn5gsCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (sessionOn .gpp, true), (movedToEps, false), (maOverBoth, false)], deed := releases, done := true }
  broken := { facts := [(networkSupportsN26, true), (sessionOn .gpp, true), (movedToEps, false), (maOverBoth, false)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesSessionsLeftIn5gs.watch : Watch releasesSessionsLeftIn5gs where read := fun es => onlyAbout (releasesSessionsLeftIn5gsCases.flatMap (·.2.2)) (ueSteps epsRegistrationDone .session es ++ networkSteps epsRegistrationDone .session es)

def releasesFlowsLeftIn5gsCases : List StepCase :=
  [([networkSupportsN26, movedToEps, flowLeftBehind], [maOverBoth], [releasesFlowsLeft]),
   ([networkSupportsN26, movedToEps, descriptionAlone], [maOverBoth], [releasesDescriptionsAlone])]

/-- Of a PDU session moved to EPS, they release locally the QoS flows not moved, and the QoS flow descriptions tied to no QoS rule and no mapped EPS bearer context. -/
abbrev releasesFlowsLeftIn5gs : Rule (Step epsRegistrationDone .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE", "SMF"]
  applies x := x.inCase releasesFlowsLeftIn5gsCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (movedToEps, true), (flowLeftBehind, true), (maOverBoth, false)], deed := releasesFlowsLeft, done := true }
  broken := { facts := [(networkSupportsN26, true), (movedToEps, true), (flowLeftBehind, true), (maOverBoth, false)], deed := releasesFlowsLeft, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesFlowsLeftIn5gs.watch : Watch releasesFlowsLeftIn5gs where read := fun es => onlyAbout (releasesFlowsLeftIn5gsCases.flatMap (·.2.2)) (ueSteps epsRegistrationDone .session es ++ networkSteps epsRegistrationDone .session es)

def associatesDescriptionWithActiveBearerCases : List StepCase :=
  [([networkSupportsN26, movedToEps, descriptionOfActiveBearer], [maOverBoth], [associatesDescription])]

/-- A QoS flow description without QoS rule, tied to a mapped EPS bearer context whose EPS bearer context is active after the change, goes with this EPS bearer context. -/
abbrev associatesDescriptionWithActiveBearer : Rule (Step epsRegistrationDone .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase associatesDescriptionWithActiveBearerCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (movedToEps, true), (descriptionOfActiveBearer, true), (maOverBoth, false)], deed := associatesDescription, done := true }
  broken := { facts := [(networkSupportsN26, true), (movedToEps, true), (descriptionOfActiveBearer, true), (maOverBoth, false)], deed := associatesDescription, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associatesDescriptionWithActiveBearer.watch : Watch associatesDescriptionWithActiveBearer where read := fun es => onlyAbout (associatesDescriptionWithActiveBearerCases.flatMap (·.2.2)) (ueSteps epsRegistrationDone .session es)

def non3gppSessionChoicesCases : List StepCase :=
  [([sessionOn .non, keepingSupported], [], [keepsOnNon3gpp]),
   ([sessionOn .non], [], [initiates ueReleaseProc, initiates pdnConnectivityProc])]

/-- For a PDU session of non-3GPP access, the UE may keep it there in 5GS if it can, release it with a UE-requested PDU session release, or try to move it to S1 mode with a UE requested PDN connectivity. -/
abbrev non3gppSessionChoices : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩, ⟨"24.501", "6.1.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase non3gppSessionChoicesCases
  demands x := x.done = true
  respected := { facts := [(sessionOn .non, true), (keepingSupported, true)], deed := keepsOnNon3gpp, done := true }
  broken := { facts := [(sessionOn .non, true), (keepingSupported, true)], deed := keepsOnNon3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def non3gppSessionChoices.watch : Watch non3gppSessionChoices where read := fun es => onlyAbout (non3gppSessionChoicesCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def noKeepingWithoutSupportCases : List StepCase :=
  [([sessionOn .non], [keepingSupported], [keepsOnNon3gpp])]

/-- A UE that cannot keep it there does not. -/
abbrev noKeepingWithoutSupport : Rule (Step changesToS1 .session) where
  sources := [⟨"24.501", "6.1.4.1"⟩, ⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noKeepingWithoutSupportCases
  demands x := x.done = false
  respected := { facts := [(sessionOn .non, true), (keepingSupported, false)], deed := keepsOnNon3gpp, done := false }
  broken := { facts := [(sessionOn .non, true), (keepingSupported, false)], deed := keepsOnNon3gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noKeepingWithoutSupport.watch : Watch noKeepingWithoutSupport where read := fun es => onlyAbout (noKeepingWithoutSupportCases.flatMap (·.2.2)) (ueSteps changesToS1 .session es)

def handoverRequestTypeCases : List StepCase :=
  [([emergencySession], [], [setsSm requestItem "handover of emergency bearer services"]),
   ([], [emergencySession], [setsSm requestItem "handover"])]

/-- A PDN CONNECTIVITY REQUEST that moves a PDU session to EPS, with or without N26, has the request type of a handover of emergency bearer services for an emergency PDU session, of a handover otherwise. -/
abbrev handoverRequestType : Rule (Step toEps) where
  sources := [⟨"24.501", "6.1.4.1"⟩, ⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase handoverRequestTypeCases
  demands x := x.done = true
  respected := { facts := [(emergencySession, true)], deed := setsSm requestItem "handover of emergency bearer services", done := true }
  broken := { facts := [(emergencySession, true)], deed := setsSm requestItem "handover of emergency bearer services", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverRequestType.watch : Watch handoverRequestType where read := fun es => onlyAbout (handoverRequestTypeCases.flatMap (·.2.2)) (ueSteps toEps .whole es)

def handoverPdnTypeCases : List StepCase :=
  [([sessionType "Unstructured"], [], [setsSm pdnTypeField "non-IP"]),
   ([sessionType "IPv4"], [], [setsSm pdnTypeField "IPv4"]),
   ([sessionType "IPv6"], [], [setsSm pdnTypeField "IPv6"]),
   ([sessionType "IPv4v6"], [], [setsSm pdnTypeField "IPv4v6"]),
   ([sessionType "Ethernet"], [ueEthernetS1], [setsSm pdnTypeField "non-IP"]),
   ([sessionType "Ethernet"], [nwEthernetS1], [setsSm pdnTypeField "non-IP"]),
   ([sessionType "Ethernet", ueEthernetS1, nwEthernetS1], [], [setsSm pdnTypeField "Ethernet"])]

/-- Its PDN type follows the PDU session type as for the EPS bearer contexts made at the change. -/
abbrev handoverPdnType : Rule (Step toEps) where
  sources := [⟨"24.501", "6.1.4.1"⟩, ⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase handoverPdnTypeCases
  demands x := x.done = true
  respected := { facts := [(sessionType "Unstructured", true)], deed := setsSm pdnTypeField "non-IP", done := true }
  broken := { facts := [(sessionType "Unstructured", true)], deed := setsSm pdnTypeField "non-IP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverPdnType.watch : Watch handoverPdnType where read := fun es => onlyAbout (handoverPdnTypeCases.flatMap (·.2.2)) (ueSteps toEps .whole es)

def handoverApnAndIdCases : List StepCase :=
  [([], [emergencySession], [mapsDnnToApn]),
   ([], [], [givesSessionIdParameter])]

/-- Its APN is mapped from the DNN except for an emergency PDN connection, and its PDU session ID parameter is the PDU session identity. -/
abbrev handoverApnAndId : Rule (Step toEps) where
  sources := [⟨"24.501", "6.1.4.1"⟩, ⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase handoverApnAndIdCases
  demands x := x.done = true
  respected := { facts := [(emergencySession, false)], deed := mapsDnnToApn, done := true }
  broken := { facts := [(emergencySession, false)], deed := mapsDnnToApn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverApnAndId.watch : Watch handoverApnAndId where read := fun es => onlyAbout (handoverApnAndIdCases.flatMap (·.2.2)) (ueSteps toEps .whole es)

def sessionInEpsGetsIdCases : List StepCase :=
  [([networkSupportsN26, sessionOn .non], [], [associatesWith toDefaultBearer "the PDU session identity", deletesDerivedRules]),
   ([], [networkSupportsN26], [associatesWith toDefaultBearer "the PDU session identity"]),
   ([], [networkSupportsN26, emergencySession], [associatesWith toDefaultBearer "the S-NSSAI and the PLMN ID of the current PLMN"])]

/-- A PDU session moved to EPS: its identity goes with the default EPS bearer context; with N26, for one of non-3GPP access, its derived QoS rules are deleted; without N26, for a non-emergency one, the S-NSSAI and the ID of the current PLMN go with the default EPS bearer context too. -/
abbrev sessionInEpsGetsId : Rule (Step sessionMovedToEps) where
  sources := [⟨"24.501", "6.1.4.1"⟩, ⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sessionInEpsGetsIdCases
  demands x := x.done = true
  respected := { facts := [(networkSupportsN26, true), (sessionOn .non, true)], deed := associatesWith toDefaultBearer "the PDU session identity", done := true }
  broken := { facts := [(networkSupportsN26, true), (sessionOn .non, true)], deed := associatesWith toDefaultBearer "the PDU session identity", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionInEpsGetsId.watch : Watch sessionInEpsGetsId where read := fun es => onlyAbout (sessionInEpsGetsIdCases.flatMap (·.2.2)) (ueSteps sessionMovedToEps .whole es)

def s1ConnectionGetsIdCases : List StepCase :=
  [([], [], [allocatesId, indicatesIdInPco, associatesIdWithBearer])]

/-- For a PDN connection made in S1 mode, the UE allocates a PDU session identity, gives it in the PDU session ID parameter of the PCO of the PDN CONNECTIVITY REQUEST, and ties it to the default EPS bearer context, so that the connection can move to N1 mode later. -/
abbrev s1ConnectionGetsId : Rule (Step connectsInS1) where
  sources := [⟨"24.501", "6.1.4.1"⟩, ⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase s1ConnectionGetsIdCases
  demands x := x.done = true
  respected := { facts := [], deed := allocatesId, done := true }
  broken := { facts := [], deed := allocatesId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def s1ConnectionGetsId.watch : Watch s1ConnectionGetsId where read := fun es => onlyAbout (s1ConnectionGetsIdCases.flatMap (·.2.2)) (ueSteps connectsInS1 .whole es)

def noId15ForN5cwCases : List StepCase :=
  [([n5cwDevice], [], [allocatesId15])]

/-- An N5CW device that supports 3GPP access does not allocate the PDU session identity 15 then. -/
abbrev noId15ForN5cw : Rule (Step connectsInS1) where
  sources := [⟨"24.501", "6.1.4.1"⟩, ⟨"24.501", "6.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noId15ForN5cwCases
  demands x := x.done = false
  respected := { facts := [(n5cwDevice, true)], deed := allocatesId15, done := false }
  broken := { facts := [(n5cwDevice, true)], deed := allocatesId15, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noId15ForN5cw.watch : Watch noId15ForN5cw where read := fun es => onlyAbout (noId15ForN5cwCases.flatMap (·.2.2)) (ueSteps connectsInS1 .whole es)

def sixteenFiltersUntilToldCases : List StepCase :=
  [([establishedInS1], [higherFilterNumber], [considers16Filters])]

/-- For a PDN connection made in S1 mode, the SMF assigning QoS rules takes 16 packet filters as what the UE supports, until the UE indicates more as 6.4.2.2 says. -/
abbrev sixteenFiltersUntilTold : Rule (Step assignsQosRules) where
  sources := [⟨"24.501", "6.1.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase sixteenFiltersUntilToldCases
  demands x := x.done = true
  respected := { facts := [(establishedInS1, true), (higherFilterNumber, false)], deed := considers16Filters, done := true }
  broken := { facts := [(establishedInS1, true), (higherFilterNumber, false)], deed := considers16Filters, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sixteenFiltersUntilTold.watch : Watch sixteenFiltersUntilTold where read := fun es => onlyAbout (sixteenFiltersUntilToldCases.flatMap (·.2.2)) (networkSteps assignsQosRules .whole es)

end FiveG.Nas
