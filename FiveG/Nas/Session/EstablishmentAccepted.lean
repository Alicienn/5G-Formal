import FiveG.Nas.Session.EstablishmentVocabulary

/-! What the UE does when it receives the PDU SESSION ESTABLISHMENT ACCEPT, except the errors it may find in its QoS rules, QoS flow descriptions and mapped EPS bearer contexts (24.501 6.4.1.3). -/
namespace FiveG.Nas

def endsOnAcceptCases : List StepCase :=
  [([], [], [stops t3580, releasesPtiValue, considersSessionEstablished])]

/-- On the accept and a PDU session ID received by the NAS transport procedure, the UE stops T3580, releases the PTI value allocated and considers the PDU session established. -/
abbrev endsOnAccept : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase endsOnAcceptCases
  demands x := x.done = true
  respected := { facts := [], deed := stops t3580, done := true }
  broken := { facts := [], deed := stops t3580, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsOnAccept.watch : Watch endsOnAccept where read := fun es => onlyAbout (endsOnAcceptCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def asksDeletionOfLonelyMappedCases : List StepCase :=
  [([bearerCreateOp, createdWithoutDescription], [], [asksLonelyMappedDeletion])]

/-- When a Create new EPS bearer operation came without corresponding authorized QoS flow description, the UE sends a PDU SESSION MODIFICATION REQUEST with a Mapped EPS bearer contexts IE that deletes the mapped EPS bearer context. -/
abbrev asksDeletionOfLonelyMapped : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase asksDeletionOfLonelyMappedCases
  demands x := x.done = true
  respected := { facts := [(bearerCreateOp, true), (createdWithoutDescription, true)], deed := asksLonelyMappedDeletion, done := true }
  broken := { facts := [(bearerCreateOp, true), (createdWithoutDescription, true)], deed := asksLonelyMappedDeletion, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksDeletionOfLonelyMapped.watch : Watch asksDeletionOfLonelyMapped where read := fun es => onlyAbout (asksDeletionOfLonelyMappedCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def keepsLonelyEbiCases : List StepCase :=
  [([ebiWithoutMapped], [], [keepsEbiAssociation])]

/-- When an EPS bearer identity came with a Create new QoS flow description without mapped EPS bearer context, the UE diagnoses no error and keeps the association of the QoS flow with the EPS bearer identity. -/
abbrev keepsLonelyEbi : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsLonelyEbiCases
  demands x := x.done = true
  respected := { facts := [(ebiWithoutMapped, true)], deed := keepsEbiAssociation, done := true }
  broken := { facts := [(ebiWithoutMapped, true)], deed := keepsEbiAssociation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsLonelyEbi.watch : Watch keepsLonelyEbi where read := fun es => onlyAbout (keepsLonelyEbiCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def dropsOldParametersAtHandoverCases : List StepCase :=
  [([asksHandover], [], [deletesStored oldParameters])]

/-- For a handover between accesses, the UE deletes locally the authorized QoS rules, QoS flow descriptions, session-AMBR and PCO or ePCO parameters it stored for the PDU session, before processing those received. -/
abbrev dropsOldParametersAtHandover : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsOldParametersAtHandoverCases
  demands x := x.done = true
  respected := { facts := [(asksHandover, true)], deed := deletesStored oldParameters, done := true }
  broken := { facts := [(asksHandover, true)], deed := deletesStored oldParameters, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsOldParametersAtHandover.watch : Watch dropsOldParametersAtHandover where read := fun es => onlyAbout (dropsOldParametersAtHandoverCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def leavesMbsAtHandoverCases : List StepCase :=
  [([movesToNon3gpp, mbsAssociated], [], [leavesMulticast])]

/-- For a handover from 3GPP access to non-3GPP access of a PDU session with multicast MBS sessions, the UE leaves them locally. -/
abbrev leavesMbsAtHandover : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesMbsAtHandoverCases
  demands x := x.done = true
  respected := { facts := [(movesToNon3gpp, true), (mbsAssociated, true)], deed := leavesMulticast, done := true }
  broken := { facts := [(movesToNon3gpp, true), (mbsAssociated, true)], deed := leavesMulticast, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesMbsAtHandover.watch : Watch leavesMbsAtHandover where read := fun es => onlyAbout (leavesMbsAtHandoverCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def resetsOnOtherAccessOfMaCases : List StepCase :=
  [([overOtherAccessOfMa], [estPdnAsResource], [deletesStored "authorized QoS rules", deletesStored "session-AMBR"]),
   ([overOtherAccessOfMa, withIe authorizedDescriptionsIe], [estPdnAsResource], [deletesStored "authorized QoS flow descriptions"]),
   ([overOtherAccessOfMa, withIe "Mapped EPS bearer contexts"], [estPdnAsResource], [deletesStored "mapped EPS bearer contexts"])]

/-- Over the other access of an MA PDU session established on one access, unless it has a PDN connection as user-plane resource, the UE deletes the stored authorized QoS rules and session-AMBR, the stored QoS flow descriptions when the accept has the Authorized QoS flow descriptions IE, and the stored mapped EPS bearer contexts when it has the Mapped EPS bearer contexts IE. -/
abbrev resetsOnOtherAccessOfMa : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resetsOnOtherAccessOfMaCases
  demands x := x.done = true
  respected := { facts := [(overOtherAccessOfMa, true), (estPdnAsResource, false)], deed := deletesStored "authorized QoS rules", done := true }
  broken := { facts := [(overOtherAccessOfMa, true), (estPdnAsResource, false)], deed := deletesStored "authorized QoS rules", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetsOnOtherAccessOfMa.watch : Watch resetsOnOtherAccessOfMa where read := fun es => onlyAbout (resetsOnOtherAccessOfMaCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def resetsSliceUsageTimerCases : List StepCase :=
  [([supportsUsageControl, onDemandSlice, sliceTimerRunning], [maSession], [resetsSliceTimer "over the access type of the PDU session"]),
   ([supportsUsageControl, onDemandSlice, sliceTimerRunning, maSession], [], [resetsSliceTimer "over both accesses"])]

/-- A UE supporting network slice usage control that established a PDU session for an on-demand S-NSSAI stops and resets its running slice deregistration inactivity timer over the access type, or over both accesses for an MA PDU session. -/
abbrev resetsSliceUsageTimer : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resetsSliceUsageTimerCases
  demands x := x.done = true
  respected := { facts := [(supportsUsageControl, true), (onDemandSlice, true), (sliceTimerRunning, true), (maSession, false)], deed := resetsSliceTimer "over the access type of the PDU session", done := true }
  broken := { facts := [(supportsUsageControl, true), (onDemandSlice, true), (sliceTimerRunning, true), (maSession, false)], deed := resetsSliceTimer "over the access type of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetsSliceUsageTimer.watch : Watch resetsSliceUsageTimer where read := fun es => onlyAbout (resetsSliceUsageTimerCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def storesQosOfAcceptCases : List StepCase :=
  [([], [], [stores "authorized QoS rules received", stores "session-AMBR received"]),
   ([withIe authorizedDescriptionsIe], [], [stores "authorized QoS flow descriptions received"])]

/-- The UE stores the authorized QoS rules and the session-AMBR received, and the authorized QoS flow descriptions when the accept has them. -/
abbrev storesQosOfAccept : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesQosOfAcceptCases
  demands x := x.done = true
  respected := { facts := [], deed := stores "authorized QoS rules received", done := true }
  broken := { facts := [], deed := stores "authorized QoS rules received", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesQosOfAccept.watch : Watch storesQosOfAccept where read := fun es => onlyAbout (storesQosOfAcceptCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def mayReleaseAtQosMaximumCases : List StepCase :=
  [([qosAtUeMaximum], [], [asksReleaseWith 26])]

/-- At the maximum number of QoS rules, packet filters or QoS flow descriptions it supports for the PDU session, the UE may release it with #26. -/
abbrev mayReleaseAtQosMaximum : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayReleaseAtQosMaximumCases
  demands x := x.done = true
  respected := { facts := [(qosAtUeMaximum, true)], deed := asksReleaseWith 26, done := true }
  broken := { facts := [(qosAtUeMaximum, true)], deed := asksReleaseWith 26, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReleaseAtQosMaximum.watch : Watch mayReleaseAtQosMaximum where read := fun es => onlyAbout (mayReleaseAtQosMaximumCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def alwaysOnAsToldCases : List StepCase :=
  [([ieValue alwaysOnIe "Always-on PDU session required", withIe alwaysOnIe], [], [takesAlwaysOn])]

/-- The UE considers the PDU session always-on when the accept says it is required. -/
abbrev alwaysOnAsTold : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase alwaysOnAsToldCases
  demands x := x.done = true
  respected := { facts := [(ieValue alwaysOnIe "Always-on PDU session required", true), (withIe alwaysOnIe, true)], deed := takesAlwaysOn, done := true }
  broken := { facts := [(ieValue alwaysOnIe "Always-on PDU session required", true), (withIe alwaysOnIe, true)], deed := takesAlwaysOn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alwaysOnAsTold.watch : Watch alwaysOnAsTold where read := fun es => onlyAbout (alwaysOnAsToldCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def notAlwaysOnUnlessRequiredCases : List StepCase :=
  [([ieValue alwaysOnIe "Always-on PDU session not allowed"], [ieValue alwaysOnIe "Always-on PDU session required"], [takesAlwaysOn]),
   ([], [withIe alwaysOnIe], [takesAlwaysOn])]

/-- It does not when the accept says not allowed, nor without Always-on PDU session indication IE. -/
abbrev notAlwaysOnUnlessRequired : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase notAlwaysOnUnlessRequiredCases
  demands x := x.done = false
  respected := { facts := [(ieValue alwaysOnIe "Always-on PDU session not allowed", true), (ieValue alwaysOnIe "Always-on PDU session required", false)], deed := takesAlwaysOn, done := false }
  broken := { facts := [(ieValue alwaysOnIe "Always-on PDU session not allowed", true), (ieValue alwaysOnIe "Always-on PDU session required", false)], deed := takesAlwaysOn, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notAlwaysOnUnlessRequired.watch : Watch notAlwaysOnUnlessRequired where read := fun es => onlyAbout (notAlwaysOnUnlessRequiredCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def storesMappedOfAcceptCases : List StepCase :=
  [([withIe "Mapped EPS bearer contexts"], [], [stores "mapped EPS bearer contexts received", stores "associations of the QoS flows with the mapped EPS bearer contexts"])]

/-- The UE stores the mapped EPS bearer contexts received, and the association of each QoS flow transferable to EPS with its mapped EPS bearer context by the EPS bearer identities of the authorized QoS flow descriptions. -/
abbrev storesMappedOfAccept : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesMappedOfAcceptCases
  demands x := x.done = true
  respected := { facts := [(withIe "Mapped EPS bearer contexts", true)], deed := stores "mapped EPS bearer contexts received", done := true }
  broken := { facts := [(withIe "Mapped EPS bearer contexts", true)], deed := stores "mapped EPS bearer contexts received", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesMappedOfAccept.watch : Watch storesMappedOfAccept where read := fun es => onlyAbout (storesMappedOfAcceptCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def dropsMappedWithoutDefaultCases : List StepCase :=
  [([mappedWithoutDefault], [], [estAsksDeletion "mapped EPS bearer contexts" 85, deletesEbis])]

/-- When the mapped EPS bearer contexts of the PDU session are none of the default QoS rule, the UE asks to delete them with #85 by a PDU SESSION MODIFICATION REQUEST, and deletes locally the EPS bearer identities of its QoS flow descriptions. -/
abbrev dropsMappedWithoutDefault : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsMappedWithoutDefaultCases
  demands x := x.done = true
  respected := { facts := [(mappedWithoutDefault, true)], deed := estAsksDeletion "mapped EPS bearer contexts" 85, done := true }
  broken := { facts := [(mappedWithoutDefault, true)], deed := estAsksDeletion "mapped EPS bearer contexts" 85, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsMappedWithoutDefault.watch : Watch dropsMappedWithoutDefault where read := fun es => onlyAbout (dropsMappedWithoutDefaultCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def controlPlaneOnlyIfToldCases : List StepCase :=
  [([], [withIe "Control plane only indication"], [usesControlPlaneCiotForIt])]

/-- The UE uses control plane CIoT 5GS optimization for the PDU session only if the accept has the Control plane only indication. -/
abbrev controlPlaneOnlyIfTold : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase controlPlaneOnlyIfToldCases
  demands x := x.done = false
  respected := { facts := [(withIe "Control plane only indication", false)], deed := usesControlPlaneCiotForIt, done := false }
  broken := { facts := [(withIe "Control plane only indication", false)], deed := usesControlPlaneCiotForIt, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlPlaneOnlyIfTold.watch : Watch controlPlaneOnlyIfTold where read := fun es => onlyAbout (controlPlaneOnlyIfToldCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def dropsEbisOfNonIpSessionCases : List StepCase :=
  [([sessionType "Unstructured", supportsChangeToS1, descriptionsWithEbi], [ueNonIpS1], [removesEbis, estAsksDeletion "mapped EPS bearer context" 85]),
   ([sessionType "Ethernet", supportsChangeToS1, descriptionsWithEbi], [ueNonIpS1], [removesEbis, estAsksDeletion "mapped EPS bearer context" 85])]

/-- For an Unstructured or Ethernet PDU session, a UE that supports inter-system change to S1 mode but not PDN connections of non-IP PDN type in S1 mode removes locally the EPS bearer identities of the authorized QoS flow descriptions received and asks with #85 to delete the mapped EPS bearer context; the paragraph about Ethernet without Ethernet PDN type in S1 mode asks the same. -/
abbrev dropsEbisOfNonIpSession : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsEbisOfNonIpSessionCases
  demands x := x.done = true
  respected := { facts := [(sessionType "Unstructured", true), (supportsChangeToS1, true), (descriptionsWithEbi, true), (ueNonIpS1, false)], deed := removesEbis, done := true }
  broken := { facts := [(sessionType "Unstructured", true), (supportsChangeToS1, true), (descriptionsWithEbi, true), (ueNonIpS1, false)], deed := removesEbis, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsEbisOfNonIpSession.watch : Watch dropsEbisOfNonIpSession where read := fun es => onlyAbout (dropsEbisOfNonIpSessionCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def dropsEpsDataInDisasterRoamingCases : List StepCase :=
  [([registeredForDisasterRoaming, descriptionsWithEbi], [emergencySession], [removesEbis]),
   ([registeredForDisasterRoaming, withIe "Mapped EPS bearer contexts"], [emergencySession], [deletesMappedReceived])]

/-- Registered for disaster roaming services, for a PDU session not for emergency services, the UE removes locally the EPS bearer identities of the authorized QoS flow descriptions received and deletes the contents of the Mapped EPS bearer contexts IE received. -/
abbrev dropsEpsDataInDisasterRoaming : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsEpsDataInDisasterRoamingCases
  demands x := x.done = true
  respected := { facts := [(registeredForDisasterRoaming, true), (descriptionsWithEbi, true), (emergencySession, false)], deed := removesEbis, done := true }
  broken := { facts := [(registeredForDisasterRoaming, true), (descriptionsWithEbi, true), (emergencySession, false)], deed := removesEbis, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsEpsDataInDisasterRoaming.watch : Watch dropsEpsDataInDisasterRoaming where read := fun es => onlyAbout (dropsEpsDataInDisasterRoamingCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def passesMtuCases : List StepCase :=
  [([withIe "MTU parameter in the ePCO"], [], [tellsUpper "MTU size received"])]

/-- The UE passes to upper layers the IPv4 link MTU, Ethernet frame payload MTU, unstructured link MTU or non-IP link MTU received in the ePCO. -/
abbrev passesMtu : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesMtuCases
  demands x := x.done = true
  respected := { facts := [(withIe "MTU parameter in the ePCO", true)], deed := tellsUpper "MTU size received", done := true }
  broken := { facts := [(withIe "MTU parameter in the ePCO", true)], deed := tellsUpper "MTU size received", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesMtu.watch : Watch passesMtu where read := fun es => onlyAbout (passesMtuCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def rgPassesAcsCases : List StepCase :=
  [([is5gRg, withIe "ACS information parameter in the ePCO"], [], [tellsUpper "ACS URL"])]

/-- A 5G-RG passes to upper layers the ACS URL of an ACS information parameter received in the ePCO. -/
abbrev rgPassesAcs : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgPassesAcsCases
  demands x := x.done = true
  respected := { facts := [(is5gRg, true), (withIe "ACS information parameter in the ePCO", true)], deed := tellsUpper "ACS URL", done := true }
  broken := { facts := [(is5gRg, true), (withIe "ACS information parameter in the ePCO", true)], deed := tellsUpper "ACS URL", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgPassesAcs.watch : Watch rgPassesAcs where read := fun es => onlyAbout (rgPassesAcsCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def usesSmallDataRatesCases : List StepCase :=
  [([indicatedCiot, withIe "small data rate control parameters container"], [], [storesAndUses "small data rate control parameters"]),
   ([indicatedCiot, withIe "additional small data rate control parameters for exception data container"], [], [storesAndUses "additional small data rate control parameters for exception data"]),
   ([indicatedCiot, withIe "initial small data rate control parameters container"], [], [usesInitialRates]),
   ([indicatedCiot, withIe "initial additional small data rate control parameters for exception data container"], [], [usesInitialRates])]

/-- A UE that indicated support of CIoT 5GS optimizations stores and uses as limit of uplink user data the small data rate control parameters received, and of uplink exception data the additional parameters for exception data; it uses initial parameters received for the new PDU session. -/
abbrev usesSmallDataRates : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase usesSmallDataRatesCases
  demands x := x.done = true
  respected := { facts := [(indicatedCiot, true), (withIe "small data rate control parameters container", true)], deed := storesAndUses "small data rate control parameters", done := true }
  broken := { facts := [(indicatedCiot, true), (withIe "small data rate control parameters container", true)], deed := storesAndUses "small data rate control parameters", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesSmallDataRates.watch : Watch usesSmallDataRates where read := fun es => onlyAbout (usesSmallDataRatesCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def usesServingRateCases : List StepCase :=
  [([withIe "Serving PLMN rate control"], [], [storesAndUses "serving PLMN rate control"])]

/-- The UE stores the Serving PLMN rate control IE received and uses it as limit of uplink control plane user data for the PDU session. -/
abbrev usesServingRate : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase usesServingRateCases
  demands x := x.done = true
  respected := { facts := [(withIe "Serving PLMN rate control", true)], deed := storesAndUses "serving PLMN rate control", done := true }
  broken := { facts := [(withIe "Serving PLMN rate control", true)], deed := storesAndUses "serving PLMN rate control", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesServingRate.watch : Watch usesServingRate where read := fun es => onlyAbout (usesServingRateCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def keepsApnRatesCases : List StepCase :=
  [([withIe "APN rate control parameters container"], [], [replacesApnRates]),
   ([withIe "additional APN rate control for exception data parameters container"], [], [replacesApnRates]),
   ([withIe "initial APN rate control parameters container"], [], [replacesApnStatus]),
   ([withIe "initial additional APN rate control for exception data parameters container"], [], [replacesApnStatus])]

/-- The UE stores APN rate control parameters, or those for exception data, received in the ePCO, replacing those stored for the PDN connection, to limit its uplink user data if the PDU session goes to EPS; initial ones go to the APN rate control status, replacing it, to limit its exception data messages then. -/
abbrev keepsApnRates : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsApnRatesCases
  demands x := x.done = true
  respected := { facts := [(withIe "APN rate control parameters container", true)], deed := replacesApnRates, done := true }
  broken := { facts := [(withIe "APN rate control parameters container", true)], deed := replacesApnRates, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsApnRates.watch : Watch keepsApnRates where read := fun es => onlyAbout (keepsApnRatesCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def usesDnsSecurityCases : List StepCase :=
  [([withIe "DNS server security information in the ePCO"], [], [tellsUpper "DNS server security information", usesDnsTls])]

/-- The UE passes the DNS server security information received to upper layers and uses it to send DNS over (D)TLS. -/
abbrev usesDnsSecurity : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase usesDnsSecurityCases
  demands x := x.done = true
  respected := { facts := [(withIe "DNS server security information in the ePCO", true)], deed := tellsUpper "DNS server security information", done := true }
  broken := { facts := [(withIe "DNS server security information in the ePCO", true)], deed := tellsUpper "DNS server security information", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesDnsSecurity.watch : Watch usesDnsSecurity where read := fun es => onlyAbout (usesDnsSecurityCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def passesC2ContentsCases : List StepCase :=
  [([forC2, withIe "Service-level-AA container"], [], [tellsUpper "service-level-AA contents"])]

/-- For a PDU session for C2 communication, the UE forwards the service-level-AA contents of the Service-level-AA container IE received to upper layers. -/
abbrev passesC2Contents : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesC2ContentsCases
  demands x := x.done = true
  respected := { facts := [(forC2, true), (withIe "Service-level-AA container", true)], deed := tellsUpper "service-level-AA contents", done := true }
  broken := { facts := [(forC2, true), (withIe "Service-level-AA container", true)], deed := tellsUpper "service-level-AA contents", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesC2Contents.watch : Watch passesC2Contents where read := fun es => onlyAbout (passesC2ContentsCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def passesConfigurationServersCases : List StepCase :=
  [([withIe "PVS IP addresses or names in the ePCO"], [], [tellsUpper "PVS IP addresses or names"]),
   ([withIe "ECS addresses or FQDNs in the ePCO"], [], [tellsUpper "ECS configuration information"]),
   ([supportsDnsInPco, withIe "DNS server addresses in the ePCO"], [], [tellsUpper "DNS server addresses"])]

/-- The UE passes to upper layers the PVS IP addresses or names received; the ECS addresses or FQDNs with their ECSP identifier, spatial validity conditions, authentication methods and supported PLMNs; and, if it supports DNS server addresses in PCO, the DNS server addresses received. -/
abbrev passesConfigurationServers : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesConfigurationServersCases
  demands x := x.done = true
  respected := { facts := [(withIe "PVS IP addresses or names in the ePCO", true)], deed := tellsUpper "PVS IP addresses or names", done := true }
  broken := { facts := [(withIe "PVS IP addresses or names in the ePCO", true)], deed := tellsUpper "PVS IP addresses or names", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesConfigurationServers.watch : Watch passesConfigurationServers where read := fun es => onlyAbout (passesConfigurationServersCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def handlesMbsDecisionCases : List StepCase :=
  [([ieValue mbsContainerIe "MBS join is accepted"], [], [mbsOutcome "joined", stores mbsTmgi, stores "MBS service area received with the TMGI", tellsLower mbsTmgi]),
   ([ieValue mbsContainerIe "MBS join is rejected"], [], [mbsOutcome "join rejected", stores "MBS service area received with the TMGI"]),
   ([ieValue mbsContainerIe "MBS join is rejected", mbsNotStarted, mbsTimerIs "neither zero nor deactivated"], [], [startsAsReceived t3587])]

/-- For a join accepted, the UE considers it joined, stores and uses the TMGI, stores the MBS service area received with it and gives the TMGI to lower layers; for a join rejected, it considers the join rejected and stores the area received; refused as not started with an MBS back-off timer neither zero nor deactivated, it starts T3587 with this value for the TMGI. -/
abbrev handlesMbsDecision : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase handlesMbsDecisionCases
  demands x := x.done = true
  respected := { facts := [(ieValue mbsContainerIe "MBS join is accepted", true)], deed := mbsOutcome "joined", done := true }
  broken := { facts := [(ieValue mbsContainerIe "MBS join is accepted", true)], deed := mbsOutcome "joined", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesMbsDecision.watch : Watch handlesMbsDecision where read := fun es => onlyAbout (handlesMbsDecisionCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def mayPassMbsStartCases : List StepCase :=
  [([ieValue mbsContainerIe "MBS join is accepted", mbsStartGiven], [], [tellsUpper "MBS start time"])]

/-- It may give the MBS start time received to upper layers. -/
abbrev mayPassMbsStart : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayPassMbsStartCases
  demands x := x.done = true
  respected := { facts := [(ieValue mbsContainerIe "MBS join is accepted", true), (mbsStartGiven, true)], deed := tellsUpper "MBS start time", done := true }
  broken := { facts := [(ieValue mbsContainerIe "MBS join is accepted", true), (mbsStartGiven, true)], deed := tellsUpper "MBS start time", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayPassMbsStart.watch : Watch mayPassMbsStart where read := fun es => onlyAbout (mayPassMbsStartCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def associatesRedundancyCases : List StepCase :=
  [([requestHas "PDU session pair ID"], [], [associatesPairId]),
   ([requestHas "RSN"], [], [associatesRsn])]

/-- When it included a PDU session pair ID, or an RSN, in the request, the UE associates the PDU session with it. -/
abbrev associatesRedundancy : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase associatesRedundancyCases
  demands x := x.done = true
  respected := { facts := [(requestHas "PDU session pair ID", true)], deed := associatesPairId, done := true }
  broken := { facts := [(requestHas "PDU session pair ID", true)], deed := associatesPairId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def associatesRedundancy.watch : Watch associatesRedundancy where read := fun es => onlyAbout (associatesRedundancyCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def takesAlternativeOfAcceptCases : List StepCase :=
  [([withIe "alternative S-NSSAI"], [], [takesAlternative])]

/-- With an alternative S-NSSAI in the accept, the S-NSSAI of the PDU session at the UE is the S-NSSAI to replace and the alternative S-NSSAI. -/
abbrev takesAlternativeOfAccept : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesAlternativeOfAcceptCases
  demands x := x.done = true
  respected := { facts := [(withIe "alternative S-NSSAI", true)], deed := takesAlternative, done := true }
  broken := { facts := [(withIe "alternative S-NSSAI", true)], deed := takesAlternative, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesAlternativeOfAccept.watch : Watch takesAlternativeOfAccept where read := fun es => onlyAbout (takesAlternativeOfAcceptCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def passesEdcUsageCases : List StepCase :=
  [([supportsEdc, withIe "EDC usage allowed indicator"], [], [tellsUpper "use of EDC allowed by the network"]),
   ([supportsEdc, withIe "EDC usage required indicator"], [], [tellsUpper "use of EDC required by the network"])]

/-- A UE that supports EDC tells upper layers that the network allows, or requires, EDC when the accept has the corresponding indicator. -/
abbrev passesEdcUsage : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesEdcUsageCases
  demands x := x.done = true
  respected := { facts := [(supportsEdc, true), (withIe "EDC usage allowed indicator", true)], deed := tellsUpper "use of EDC allowed by the network", done := true }
  broken := { facts := [(supportsEdc, true), (withIe "EDC usage allowed indicator", true)], deed := tellsUpper "use of EDC allowed by the network", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesEdcUsage.watch : Watch passesEdcUsage where read := fun es => onlyAbout (passesEdcUsageCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def takesNetworkMacSupportCases : List StepCase :=
  [([withIe "Network support of MAC address range in 5GS indicator"], [], [takesNetworkMacRanges])]

/-- With the Network support of MAC address range in 5GS indicator, the UE takes the network as supporting the MAC address range type packet filter components. -/
abbrev takesNetworkMacSupport : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesNetworkMacSupportCases
  demands x := x.done = true
  respected := { facts := [(withIe "Network support of MAC address range in 5GS indicator", true)], deed := takesNetworkMacRanges, done := true }
  broken := { facts := [(withIe "Network support of MAC address range in 5GS indicator", true)], deed := takesNetworkMacRanges, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesNetworkMacSupport.watch : Watch takesNetworkMacSupport where read := fun es => onlyAbout (takesNetworkMacSupportCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def storesSetHandlingCases : List StepCase :=
  [([withIe "Protocol description"], [], [storesProtocolDescriptions]),
   ([is5gRg, withIe "ECN marking for L4S indication"], [], [storesL4s])]

/-- With the Protocol description IE the UE stores the protocol description of each existing QoS rule; with the ECN marking for L4S indication IE, a 5G-RG stores that of each existing QoS rule. -/
abbrev storesSetHandling : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesSetHandlingCases
  demands x := x.done = true
  respected := { facts := [(withIe "Protocol description", true)], deed := storesProtocolDescriptions, done := true }
  broken := { facts := [(withIe "Protocol description", true)], deed := storesProtocolDescriptions, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesSetHandling.watch : Watch storesSetHandling where read := fun es => onlyAbout (storesSetHandlingCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def mayUseSetHandlingCases : List StepCase :=
  [([withIe "Protocol description"], [], [mayUseProtocolDescriptions]),
   ([is5gRg, withIe "ECN marking for L4S indication"], [], [marksL4s])]

/-- The UE may use these protocol descriptions to identify PDUs of PDU sets in uplink; the 5G-RG may mark ECN for L4S on the QoS flows by the indication. -/
abbrev mayUseSetHandling : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayUseSetHandlingCases
  demands x := x.done = true
  respected := { facts := [(withIe "Protocol description", true)], deed := mayUseProtocolDescriptions, done := true }
  broken := { facts := [(withIe "Protocol description", true)], deed := mayUseProtocolDescriptions, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseSetHandling.watch : Watch mayUseSetHandling where read := fun es => onlyAbout (mayUseSetHandlingCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def noRqosWithZeroTimerCases : List StepCase :=
  [([ieValue "RQ timer" "deactivated or zero"], [], [takesNoRqos])]

/-- With an RQ timer deactivated or of value zero, the UE takes reflective QoS as not applied for the PDU session. -/
abbrev noRqosWithZeroTimer : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRqosWithZeroTimerCases
  demands x := x.done = true
  respected := { facts := [(ieValue "RQ timer" "deactivated or zero", true)], deed := takesNoRqos, done := true }
  broken := { facts := [(ieValue "RQ timer" "deactivated or zero", true)], deed := takesNoRqos, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRqosWithZeroTimer.watch : Watch noRqosWithZeroTimer where read := fun es => onlyAbout (noRqosWithZeroTimerCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

def mayAskOtherIpVersionCases : List StepCase :=
  [([singleWithoutCause], [], [asksOtherIpVersion])]

/-- Having asked IPv4v6 and got IPv4 without #50, or IPv6 without #51, the UE may then request another PDU session for the other IP version, of single address type, with the same DNN and S-NSSAI, or none if it gave none. -/
abbrev mayAskOtherIpVersion : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskOtherIpVersionCases
  demands x := x.done = true
  respected := { facts := [(singleWithoutCause, true)], deed := asksOtherIpVersion, done := true }
  broken := { facts := [(singleWithoutCause, true)], deed := asksOtherIpVersion, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskOtherIpVersion.watch : Watch mayAskOtherIpVersion where read := fun es => onlyAbout (mayAskOtherIpVersionCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def mayAskPathSwitchWithOldCases : List StepCase :=
  [([napsReceived], [], [includesNsonr])]

/-- Having got the NAPS bit in the accept of any PDU session, the UE may set the NSONR bit in the REGISTRATION REQUEST of a mobility registration update for non-3GPP access path switching. -/
abbrev mayAskPathSwitchWithOld : Rule (Step registersForPathSwitch) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskPathSwitchWithOldCases
  demands x := x.done = true
  respected := { facts := [(napsReceived, true)], deed := includesNsonr, done := true }
  broken := { facts := [(napsReceived, true)], deed := includesNsonr, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskPathSwitchWithOld.watch : Watch mayAskPathSwitchWithOld where read := fun es => onlyAbout (mayAskPathSwitchWithOldCases.flatMap (·.2.2)) (ueSteps registersForPathSwitch .whole es)

def mayJoinAfterZeroBackOffCases : List StepCase :=
  [([ieValue mbsContainerIe "MBS join is rejected", mbsTimerIs "zero"], [], [joinsMbs])]

/-- After a join rejected with an MBS back-off timer value of zero, the UE may ask again to join the multicast MBS session of the same TMGI. -/
abbrev mayJoinAfterZeroBackOff : Rule (Step getsEstablishmentAccept) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayJoinAfterZeroBackOffCases
  demands x := x.done = true
  respected := { facts := [(ieValue mbsContainerIe "MBS join is rejected", true), (mbsTimerIs "zero", true)], deed := joinsMbs, done := true }
  broken := { facts := [(ieValue mbsContainerIe "MBS join is rejected", true), (mbsTimerIs "zero", true)], deed := joinsMbs, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayJoinAfterZeroBackOff.watch : Watch mayJoinAfterZeroBackOff where read := fun es => onlyAbout (mayJoinAfterZeroBackOffCases.flatMap (·.2.2)) (ueSteps getsEstablishmentAccept .whole es)

end FiveG.Nas
