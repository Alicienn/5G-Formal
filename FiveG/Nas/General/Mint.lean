import FiveG.Nas.General.Vocabulary

/-! MUSIM, PIN, MBSR, MWAB, indirect network sharing and non-3GPP device identifiers (24.501 4.25 to 4.30) -/
namespace FiveG.Nas

def musimIndicatesCases : List StepCase :=
  [([], [], [indicatesMusim]),
   ([supportsReleaseOrReject, supportsPagingRestriction], [], [indicatesPagingRestriction])]

/-- A MUSIM UE indicates the MUSIM features it supports when it registers, but for the paging timing collision control; supporting the paging restriction with the connection release or the paging reject, it indicates the paging restriction too. -/
abbrev musimIndicates : Rule (Step ueMusimRegisters) where
  sources := [⟨"24.501", "4.25"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase musimIndicatesCases
  demands x := x.done = true
  respected := { facts := [], deed := indicatesMusim, done := true }
  broken := { facts := [], deed := indicatesMusim, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def musimIndicates.watch : Watch musimIndicates where read := fun es => onlyAbout (musimIndicatesCases.flatMap (·.2.2)) (ueSteps ueMusimRegisters .whole es)

def musimDoesNotIndicateCases : List StepCase :=
  [([nbOrCeB], [], [indicatesVoicePagingIndication]),
   ([], [], [indicatesCollisionControl])]

/-- In NB-N1 mode or WB-N1 CE mode B it does not indicate the paging indication for voice services; it never indicates the paging timing collision control in the registration. -/
abbrev musimDoesNotIndicate : Rule (Step ueMusimRegisters) where
  sources := [⟨"24.501", "4.25"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase musimDoesNotIndicateCases
  demands x := x.done = false
  respected := { facts := [(nbOrCeB, true)], deed := indicatesVoicePagingIndication, done := false }
  broken := { facts := [(nbOrCeB, true)], deed := indicatesVoicePagingIndication, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def musimDoesNotIndicate.watch : Watch musimDoesNotIndicate where read := fun es => onlyAbout (musimDoesNotIndicateCases.flatMap (·.2.2)) (ueSteps ueMusimRegisters .whole es)

def nwIndicatesMusimCases : List StepCase :=
  [([], [registeringEmergency], [indicatesAcceptedMusim])]

/-- The network indicates the MUSIM features it accepts. -/
abbrev nwIndicatesMusim : Rule (Step nwMusimAccepts) where
  sources := [⟨"24.501", "4.25"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nwIndicatesMusimCases
  demands x := x.done = true
  respected := { facts := [(registeringEmergency, false)], deed := indicatesAcceptedMusim, done := true }
  broken := { facts := [(registeringEmergency, false)], deed := indicatesAcceptedMusim, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nwIndicatesMusim.watch : Watch nwIndicatesMusim where read := fun es => onlyAbout (nwIndicatesMusimCases.flatMap (·.2.2)) (networkSteps nwMusimAccepts .whole es)

def nwMusimLimitsCases : List StepCase :=
  [([], [acceptsReleaseOrReject], [indicatesPagingRestriction]),
   ([registeringEmergency], [], [indicatesAnyMusim]),
   ([registeringEmergency], [], [indicatesAcceptedMusim])]

/-- It indicates the paging restriction only with the connection release or the paging reject, and no MUSIM feature in a registration for emergency services. -/
abbrev nwMusimLimits : Rule (Step nwMusimAccepts) where
  sources := [⟨"24.501", "4.25"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase nwMusimLimitsCases
  demands x := x.done = false
  respected := { facts := [(acceptsReleaseOrReject, false)], deed := indicatesPagingRestriction, done := false }
  broken := { facts := [(acceptsReleaseOrReject, false)], deed := indicatesPagingRestriction, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nwMusimLimits.watch : Watch nwMusimLimits where read := fun es => onlyAbout (nwMusimLimitsCases.flatMap (·.2.2)) (networkSteps nwMusimAccepts .whole es)

def emergencyResultDropsMusimCases : List StepCase :=
  [([], [], [dropsMusimSupport])]

/-- The UE that gets it, and the network that sent it, then behave as if no MUSIM feature had been indicated in the last registration. -/
abbrev emergencyResultDropsMusim : Rule (Step emergencyResultGoes) where
  sources := [⟨"24.501", "4.25"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase emergencyResultDropsMusimCases
  demands x := x.done = true
  respected := { facts := [], deed := dropsMusimSupport, done := true }
  broken := { facts := [], deed := dropsMusimSupport, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyResultDropsMusim.watch : Watch emergencyResultDropsMusim where read := fun es => onlyAbout (emergencyResultDropsMusimCases.flatMap (·.2.2)) (ueSteps emergencyResultGoes .whole es ++ networkSteps emergencyResultGoes .whole es)

def leavesMusimFeaturesCases : List StepCase :=
  [([], [], [registersWithoutMusim])]

/-- A UE that stops being a MUSIM UE after negotiating MUSIM features registers for mobility updating to indicate that none is supported. -/
abbrev leavesMusimFeatures : Rule (Step ueLeavesMusim) where
  sources := [⟨"24.501", "4.25"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesMusimFeaturesCases
  demands x := x.done = true
  respected := { facts := [], deed := registersWithoutMusim, done := true }
  broken := { facts := [], deed := registersWithoutMusim, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesMusimFeatures.watch : Watch leavesMusimFeatures where read := fun es => onlyAbout (leavesMusimFeaturesCases.flatMap (·.2.2)) (ueSteps ueLeavesMusim .whole es)

def pinSessionsCases : List StepCase :=
  [([pinNeedsDifferentiation], [pinHasSession], [pinSessionPerPin])]

/-- A PEGC establishes one PDU session per PIN, distinct PINs on distinct DNNs and S-NSSAIs. -/
abbrev pinSessions : Rule (Step pegcSetsUpPin) where
  sources := [⟨"24.501", "4.26"⟩]
  strength := .must
  actors := ["PEGC"]
  applies x := x.inCase pinSessionsCases
  demands x := x.done = true
  respected := { facts := [(pinNeedsDifferentiation, true), (pinHasSession, false)], deed := pinSessionPerPin, done := true }
  broken := { facts := [(pinNeedsDifferentiation, true), (pinHasSession, false)], deed := pinSessionPerPin, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pinSessions.watch : Watch pinSessions where read := fun es => onlyAbout (pinSessionsCases.flatMap (·.2.2)) (ueSteps pegcSetsUpPin .whole es)

def pinLimitsCases : List StepCase :=
  [([pinHasSession], [], [pinSecondSession]),
   ([], [], [pinRedundant])]

/-- No second PDU session for a PIN, and no redundant PDU sessions for a PIN. -/
abbrev pinLimits : Rule (Step pegcSetsUpPin) where
  sources := [⟨"24.501", "4.26"⟩]
  strength := .must
  actors := ["PEGC"]
  applies x := x.inCase pinLimitsCases
  demands x := x.done = false
  respected := { facts := [(pinHasSession, true)], deed := pinSecondSession, done := false }
  broken := { facts := [(pinHasSession, true)], deed := pinSecondSession, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pinLimits.watch : Watch pinLimits where read := fun es => onlyAbout (pinLimitsCases.flatMap (·.2.2)) (ueSteps pegcSetsUpPin .whole es)

def mayPinShareCases : List StepCase :=
  [([], [pinNeedsDifferentiation], [pinSharedSession])]

/-- Without need of traffic differentiation, a PEGC may establish one PDU session for several PINs. -/
abbrev mayPinShare : Rule (Step pegcSetsUpPin) where
  sources := [⟨"24.501", "4.26"⟩]
  strength := .may
  actors := ["PEGC"]
  applies x := x.inCase mayPinShareCases
  demands x := x.done = true
  respected := { facts := [(pinNeedsDifferentiation, false)], deed := pinSharedSession, done := true }
  broken := { facts := [(pinNeedsDifferentiation, false)], deed := pinSharedSession, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayPinShare.watch : Watch mayPinShare where read := fun es => onlyAbout (mayPinShareCases.flatMap (·.2.2)) (ueSteps pegcSetsUpPin .whole es)

def mayGivePegcDelayBudgetCases : List StepCase :=
  [([], [], [givesDelayBudget])]

/-- Such a UE may give the non-3GPP delay budget of QoS flows of the PIN sessions. -/
abbrev mayGivePegcDelayBudget : Rule (Step pegcGivesDelay) where
  sources := [⟨"24.501", "4.26"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGivePegcDelayBudgetCases
  demands x := x.done = true
  respected := { facts := [], deed := givesDelayBudget, done := true }
  broken := { facts := [], deed := givesDelayBudget, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGivePegcDelayBudget.watch : Watch mayGivePegcDelayBudget where read := fun es => onlyAbout (mayGivePegcDelayBudgetCases.flatMap (·.2.2)) (ueSteps pegcGivesDelay .whole es)

def authorizesMbsrCases : List StepCase :=
  [([], [], [authorizesMbsrBySubscription])]

/-- The AMF authorizes a UE to act as MBSR by its subscription. -/
abbrev authorizesMbsr : Rule (Step amfSeesMbsrRequest) where
  sources := [⟨"24.501", "4.27"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase authorizesMbsrCases
  demands x := x.done = true
  respected := { facts := [], deed := authorizesMbsrBySubscription, done := true }
  broken := { facts := [], deed := authorizesMbsrBySubscription, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizesMbsr.watch : Watch authorizesMbsr where read := fun es => onlyAbout (authorizesMbsrCases.flatMap (·.2.2)) (networkSteps amfSeesMbsrRequest .whole es)

def mayTellMbsrCases : List StepCase :=
  [([], [], [tellsMbsrAllowed])]

/-- It may tell the MBSR-UE in the registration whether it may operate as MBSR. -/
abbrev mayTellMbsr : Rule (Step amfSeesMbsrRequest) where
  sources := [⟨"24.501", "4.27"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayTellMbsrCases
  demands x := x.done = true
  respected := { facts := [], deed := tellsMbsrAllowed, done := true }
  broken := { facts := [], deed := tellsMbsrAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTellMbsr.watch : Watch mayTellMbsr where read := fun es => onlyAbout (mayTellMbsrCases.flatMap (·.2.2)) (networkSteps amfSeesMbsrRequest .whole es)

def mwabSessionsCases : List StepCase :=
  [([], [], [mwabByUrsp])]

/-- An MWAB-UE establishes its sessions for MWAB by local configuration and URSP rules. -/
abbrev mwabSessions : Rule (Step mwabUeSetsUp) where
  sources := [⟨"24.501", "4.28.1"⟩]
  strength := .must
  actors := ["MWAB-UE"]
  applies x := x.inCase mwabSessionsCases
  demands x := x.done = true
  respected := { facts := [], deed := mwabByUrsp, done := true }
  broken := { facts := [], deed := mwabByUrsp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mwabSessions.watch : Watch mwabSessions where read := fun es => onlyAbout (mwabSessionsCases.flatMap (·.2.2)) (ueSteps mwabUeSetsUp .whole es)

def hostingMapsSlicesCases : List StepCase :=
  [([selectedIsHome, requestedParticipating], [], [mapsToHosting]),
   ([selectedOtherCodeEhplmn, forInternalUse, requestedParticipating], [], [mappedFromEhplmn]),
   ([selectedOtherCodeEhplmn, toSendToUe], [], [sendsParticipatingOnly])]

/-- With the HPLMN or an EHPLMN selected, the hosting AMF finds the hosting S-NSSAIs matching the requested participating ones; with an EHPLMN whose code is not that of the IMSI, it maps them to the S-NSSAIs the UE gave, and sends the UE only participating S-NSSAIs without mapped S-NSSAIs. -/
abbrev hostingMapsSlices : Rule (Step amfShareSlices) where
  sources := [⟨"24.501", "4.29"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase hostingMapsSlicesCases
  demands x := x.done = true
  respected := { facts := [(selectedIsHome, true), (requestedParticipating, true)], deed := mapsToHosting, done := true }
  broken := { facts := [(selectedIsHome, true), (requestedParticipating, true)], deed := mapsToHosting, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hostingMapsSlices.watch : Watch hostingMapsSlices where read := fun es => onlyAbout (hostingMapsSlicesCases.flatMap (·.2.2)) (networkSteps amfShareSlices .whole es)

def hostingSmfSliceCases : List StepCase :=
  [([selectedOtherCodeEhplmn], [], [smfParticipatingOnly])]

/-- With such an EHPLMN as serving PLMN, the hosting SMF uses towards the UE only the participating S-NSSAI without mapped S-NSSAI. -/
abbrev hostingSmfSlice : Rule (Step smfShareSlices) where
  sources := [⟨"24.501", "4.29"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase hostingSmfSliceCases
  demands x := x.done = true
  respected := { facts := [(selectedOtherCodeEhplmn, true)], deed := smfParticipatingOnly, done := true }
  broken := { facts := [(selectedOtherCodeEhplmn, true)], deed := smfParticipatingOnly, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hostingSmfSlice.watch : Watch hostingSmfSlice where read := fun es => onlyAbout (hostingSmfSliceCases.flatMap (·.2.2)) (networkSteps smfShareSlices .whole es)

def bindsDeviceIdentifierCases : List StepCase :=
  [([], [deviceIdBound], [bindsDeviceId])]

/-- The UE binds a non-3GPP device identifier to each device whose traffic needs differentiated QoS. -/
abbrev bindsDeviceIdentifier : Rule (Step ueBindsDevice) where
  sources := [⟨"24.501", "4.30"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase bindsDeviceIdentifierCases
  demands x := x.done = true
  respected := { facts := [(deviceIdBound, false)], deed := bindsDeviceId, done := true }
  broken := { facts := [(deviceIdBound, false)], deed := bindsDeviceId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindsDeviceIdentifier.watch : Watch bindsDeviceIdentifier where read := fun es => onlyAbout (bindsDeviceIdentifierCases.flatMap (·.2.2)) (ueSteps ueBindsDevice .whole es)

def oneDevicePerIdentifierCases : List StepCase :=
  [([deviceIdBound], [], [bindsTwice])]

/-- An identifier is bound to one device at a time. -/
abbrev oneDevicePerIdentifier : Rule (Step ueBindsDevice) where
  sources := [⟨"24.501", "4.30"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase oneDevicePerIdentifierCases
  demands x := x.done = false
  respected := { facts := [(deviceIdBound, true)], deed := bindsTwice, done := false }
  broken := { facts := [(deviceIdBound, true)], deed := bindsTwice, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneDevicePerIdentifier.watch : Watch oneDevicePerIdentifier where read := fun es => onlyAbout (oneDevicePerIdentifierCases.flatMap (·.2.2)) (ueSteps ueBindsDevice .whole es)

def deviceQosByTypeCases : List StepCase :=
  [([sessionEthernet], [], [givesEthernetInfo]),
   ([sessionIpv4], [], [givesIpv4Info]),
   ([sessionIpv6], [], [givesIpv6Info]),
   ([sessionIpv4v6], [], [givesIpInfo])]

/-- Asking for QoS differentiation, the UE gives each device identifier with Ethernet, IPv4 or IPv6 connection information by session type, and IPv4, IPv6 or both for IPv4v6. -/
abbrev deviceQosByType : Rule (Step ueAsksDeviceQos) where
  sources := [⟨"24.501", "4.30"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deviceQosByTypeCases
  demands x := x.done = true
  respected := { facts := [(sessionEthernet, true)], deed := givesEthernetInfo, done := true }
  broken := { facts := [(sessionEthernet, true)], deed := givesEthernetInfo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceQosByType.watch : Watch deviceQosByType where read := fun es => onlyAbout (deviceQosByTypeCases.flatMap (·.2.2)) (ueSteps ueAsksDeviceQos .whole es)

def maySuspendDeviceQosCases : List StepCase :=
  [([], [], [suspendsByModification])]

/-- The UE may suspend QoS differentiation asked for device identifiers by a UE-requested PDU session modification. -/
abbrev maySuspendDeviceQos : Rule (Step ueSuspendsDeviceQos) where
  sources := [⟨"24.501", "4.30"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase maySuspendDeviceQosCases
  demands x := x.done = true
  respected := { facts := [], deed := suspendsByModification, done := true }
  broken := { facts := [], deed := suspendsByModification, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySuspendDeviceQos.watch : Watch maySuspendDeviceQos where read := fun es => onlyAbout (maySuspendDeviceQosCases.flatMap (·.2.2)) (ueSteps ueSuspendsDeviceQos .whole es)

end FiveG.Nas
