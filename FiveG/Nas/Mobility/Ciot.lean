import FiveG.Nas.Mobility.Vocabulary

/-! CIoT 5GS optimizations, MICO mode with active time and eDRX, forbidden wireline access area (24.501 5.3.21, 5.3.22, 5.3.23). -/
namespace FiveG.Nas

def mayIndicateCiotCases : List StepCase :=
  [([supportsCiotOpts], [], [indicatesCiotSupport])]

/-- A UE supporting CIoT 5GS optimizations may indicate in the registration procedure the optimizations it supports and, separately, a preference, which is also a request to use. -/
abbrev mayIndicateCiot : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayIndicateCiotCases
  demands x := x.done = true
  respected := { facts := [(supportsCiotOpts, true)], deed := indicatesCiotSupport, done := true }
  broken := { facts := [(supportsCiotOpts, true)], deed := indicatesCiotSupport, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayIndicateCiot.watch : Watch mayIndicateCiot where read := fun es => onlyAbout (mayIndicateCiotCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def nbN1IndicatesControlPlaneCases : List StepCase :=
  [([nbN1], [], [indicatesControlPlaneSupport])]

/-- A UE in NB-N1 mode always indicates support for control plane CIoT 5GS optimization. -/
abbrev nbN1IndicatesControlPlane : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nbN1IndicatesControlPlaneCases
  demands x := x.done = true
  respected := { facts := [(nbN1, true)], deed := indicatesControlPlaneSupport, done := true }
  broken := { facts := [(nbN1, true)], deed := indicatesControlPlaneSupport, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nbN1IndicatesControlPlane.watch : Watch nbN1IndicatesControlPlane where read := fun es => onlyAbout (nbN1IndicatesControlPlaneCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def noUserPlanePreferenceWithoutSupportCases : List StepCase :=
  [([], [supportsUserPlaneCiot], [prefersUserPlane])]

/-- A UE that does not support user plane CIoT 5GS optimization does not indicate preference for it. -/
abbrev noUserPlanePreferenceWithoutSupport : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noUserPlanePreferenceWithoutSupportCases
  demands x := x.done = false
  respected := { facts := [(supportsUserPlaneCiot, false)], deed := prefersUserPlane, done := false }
  broken := { facts := [(supportsUserPlaneCiot, false)], deed := prefersUserPlane, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUserPlanePreferenceWithoutSupport.watch : Watch noUserPlanePreferenceWithoutSupport where read := fun es => onlyAbout (noUserPlanePreferenceWithoutSupportCases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def noEmergencyInNbN1Cases : List StepCase :=
  [([nbN1, askingCiot], [], [asksEmergencyInNbN1])]

/-- In NB-N1 mode, requesting CIoT 5GS optimizations, the UE neither requests an initial registration for emergency services nor indicates its usage setting, nor requests an emergency PDU session. -/
abbrev noEmergencyInNbN1 : Rule (Step fillsRegistrationRequest) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noEmergencyInNbN1Cases
  demands x := x.done = false
  respected := { facts := [(nbN1, true), (askingCiot, true)], deed := asksEmergencyInNbN1, done := false }
  broken := { facts := [(nbN1, true), (askingCiot, true)], deed := asksEmergencyInNbN1, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEmergencyInNbN1.watch : Watch noEmergencyInNbN1 where read := fun es => onlyAbout (noEmergencyInNbN1Cases.flatMap (·.2.2)) (ueSteps fillsRegistrationRequest .whole es)

def noEmergencySessionInNbN1Cases : List StepCase :=
  [([nbN1, askingCiot], [], [asksEmergencySession])]

/-- Nor does it request an emergency PDU session. -/
abbrev noEmergencySessionInNbN1 : Rule (Step smToAsk) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noEmergencySessionInNbN1Cases
  demands x := x.done = false
  respected := { facts := [(nbN1, true), (askingCiot, true)], deed := asksEmergencySession, done := false }
  broken := { facts := [(nbN1, true), (askingCiot, true)], deed := asksEmergencySession, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEmergencySessionInNbN1.watch : Watch noEmergencySessionInNbN1 where read := fun es => onlyAbout (noEmergencySessionInNbN1Cases.flatMap (·.2.2)) (ueSteps smToAsk .whole es)

def noEmergencySupportInNbN1Cases : List StepCase :=
  [([acceptsInNbN1], [], [indicatesEmergencySupport])]

/-- The network does not indicate support of emergency services to a UE in NB-N1 mode. -/
abbrev noEmergencySupportInNbN1 : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noEmergencySupportInNbN1Cases
  demands x := x.done = false
  respected := { facts := [(acceptsInNbN1, true)], deed := indicatesEmergencySupport, done := false }
  broken := { facts := [(acceptsInNbN1, true)], deed := indicatesEmergencySupport, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEmergencySupportInNbN1.watch : Watch noEmergencySupportInNbN1 where read := fun es => onlyAbout (noEmergencySupportInNbN1Cases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def networkSupportsControlPlaneCases : List StepCase :=
  [([nbN1], [], [supportsControlPlaneCiotNw]),
   ([networkUserPlaneCiot], [], [supportsN3Transfer])]

/-- In NB-N1 mode the network supports control plane CIoT 5GS optimization; a network supporting user plane CIoT 5GS optimization also supports N3 data transfer. -/
abbrev networkSupportsControlPlane : Rule (Step networkCapabilities) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase networkSupportsControlPlaneCases
  demands x := x.done = true
  respected := { facts := [(nbN1, true)], deed := supportsControlPlaneCiotNw, done := true }
  broken := { facts := [(nbN1, true)], deed := supportsControlPlaneCiotNw, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "a capability shows only through later behaviour"
def networkSupportsControlPlane.watch : Watch networkSupportsControlPlane where read := fun es => onlyAbout (networkSupportsControlPlaneCases.flatMap (·.2.2)) (networkSteps networkCapabilities .whole es)

def userPlaneNeedsN3Cases : List StepCase :=
  [([supportsUserPlaneCiot], [], [supportsN3Transfer])]

/-- A UE supporting user plane CIoT 5GS optimization also supports N3 data transfer. -/
abbrev userPlaneNeedsN3 : Rule (Step capabilityMoment) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase userPlaneNeedsN3Cases
  demands x := x.done = true
  respected := { facts := [(supportsUserPlaneCiot, true)], deed := supportsN3Transfer, done := true }
  broken := { facts := [(supportsUserPlaneCiot, true)], deed := supportsN3Transfer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "a capability shows only through later behaviour"
def userPlaneNeedsN3.watch : Watch userPlaneNeedsN3 where read := fun es => onlyAbout (userPlaneNeedsN3Cases.flatMap (·.2.2)) (ueSteps capabilityMoment .whole es)

def indicatesSupportedCiotCases : List StepCase :=
  [([acceptsWithCiot], [], [indicatesCiotPerArea])]

/-- Accepting the registration of a UE that indicated CIoT 5GS optimizations, a network supporting some of them indicates those it supports per registration area. -/
abbrev indicatesSupportedCiot : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase indicatesSupportedCiotCases
  demands x := x.done = true
  respected := { facts := [(acceptsWithCiot, true)], deed := indicatesCiotPerArea, done := true }
  broken := { facts := [(acceptsWithCiot, true)], deed := indicatesCiotPerArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesSupportedCiot.watch : Watch indicatesSupportedCiot where read := fun es => onlyAbout (indicatesSupportedCiotCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def ciotSupportMeansAcceptanceCases : List StepCase :=
  [([], [], [takesAsAccepted])]

/-- The UE takes the support indicated by the network as acceptance to use each feature. -/
abbrev ciotSupportMeansAcceptance : Rule (Step getsCiotAcceptance) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ciotSupportMeansAcceptanceCases
  demands x := x.done = true
  respected := { facts := [], deed := takesAsAccepted, done := true }
  broken := { facts := [], deed := takesAsAccepted, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ciotSupportMeansAcceptance.watch : Watch ciotSupportMeansAcceptance where read := fun es => onlyAbout (ciotSupportMeansAcceptanceCases.flatMap (·.2.2)) (ueSteps getsCiotAcceptance .whole es)

def indicatesSmsAllowedCases : List StepCase :=
  [([acceptsSmsUse], [], [setsSmsAllowed])]

/-- For a UE in NB-N1 or WB-N1 mode, the AMF indicates in the SMS allowed bit of the REGISTRATION ACCEPT whether it allows SMS over NAS. -/
abbrev indicatesSmsAllowed : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase indicatesSmsAllowedCases
  demands x := x.done = true
  respected := { facts := [(acceptsSmsUse, true)], deed := setsSmsAllowed, done := true }
  broken := { facts := [(acceptsSmsUse, true)], deed := setsSmsAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesSmsAllowed.watch : Watch indicatesSmsAllowed where read := fun es => onlyAbout (indicatesSmsAllowedCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def decidesSessionKindCases : List StepCase :=
  [([bothCpAndN3], [], [decidesNefOrN6]),
   ([nbN1WithoutN3], [], [decidesNefOrN6, givesCpOnly]),
   ([bothCpAndN3, nefUnstructured], [n6Interworking], [givesCpOnly]),
   ([bothCpAndN3, n6Interworking, existingWithCpOnly], [existingWithoutCpOnly], [givesCpOnly]),
   ([bothCpAndN3, n6Interworking], [existingWithCpOnly, existingWithoutCpOnly], [decidesCpOnlyByPolicy]),
   ([bothCpAndN3], [n6Interworking, nefUnstructured], [decidesCpOnlyByPolicy])]

/-- With control plane CIoT 5GS optimization and N3 data transfer on both sides, or in NB-N1 mode without N3 data transfer on one side, the AMF decides whether a requested PDU session is a NEF or an N6 PDU session. It gives the SMF the control plane only indication: in NB-N1 mode without N3 data transfer; for a NEF PDU session of unstructured data; for an N6 PDU session with EPS interworking when existing such sessions had it. It does not when existing such sessions had none, and otherwise decides from local policies and CIoT network behaviour. -/
abbrev decidesSessionKind : Rule (Step getsSessionRequest) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase decidesSessionKindCases
  demands x := x.done = true
  respected := { facts := [(bothCpAndN3, true)], deed := decidesNefOrN6, done := true }
  broken := { facts := [(bothCpAndN3, true)], deed := decidesNefOrN6, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decidesSessionKind.watch : Watch decidesSessionKind where read := fun es => onlyAbout (decidesSessionKindCases.flatMap (·.2.2)) (networkSteps getsSessionRequest .whole es)

def noCpOnlyAfterSessionsWithoutCases : List StepCase :=
  [([bothCpAndN3, n6Interworking, existingWithoutCpOnly], [existingWithCpOnly, nbN1WithoutN3, nefUnstructured], [givesCpOnly])]

/-- It does not give the indication for an N6 PDU session with EPS interworking when existing such sessions had none. -/
abbrev noCpOnlyAfterSessionsWithout : Rule (Step getsSessionRequest) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noCpOnlyAfterSessionsWithoutCases
  demands x := x.done = false
  respected := { facts := [(bothCpAndN3, true), (n6Interworking, true), (existingWithoutCpOnly, true), (existingWithCpOnly, false), (nbN1WithoutN3, false), (nefUnstructured, false)], deed := givesCpOnly, done := false }
  broken := { facts := [(bothCpAndN3, true), (n6Interworking, true), (existingWithoutCpOnly, true), (existingWithCpOnly, false), (nbN1WithoutN3, false), (nefUnstructured, false)], deed := givesCpOnly, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCpOnlyAfterSessionsWithout.watch : Watch noCpOnlyAfterSessionsWithout where read := fun es => onlyAbout (noCpOnlyAfterSessionsWithoutCases.flatMap (·.2.2)) (networkSteps getsSessionRequest .whole es)

def noUnsupportedCiotCases : List StepCase :=
  [([indicatedUnsupported], [], [usesCiotFeature])]

/-- The UE does not attempt to use CIoT 5GS optimizations indicated as not supported. -/
abbrev noUnsupportedCiot : Rule (Step ciotToUse) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noUnsupportedCiotCases
  demands x := x.done = false
  respected := { facts := [(indicatedUnsupported, true)], deed := usesCiotFeature, done := false }
  broken := { facts := [(indicatedUnsupported, true)], deed := usesCiotFeature, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUnsupportedCiot.watch : Watch noUnsupportedCiot where read := fun es => onlyAbout (noUnsupportedCiotCases.flatMap (·.2.2)) (ueSteps ciotToUse .whole es)

def nbN1UserPlaneLimitCases : List StepCase :=
  [([nbN1], [], [exceedsMaxUserPlane]),
   ([nbN1, atMaxUserPlane], [], [newSessionOrTransfer])]

/-- In NB-N1 mode, the UE does not request user-plane resources for more PDU sessions than its maximum, and, with user plane CIoT 5GS optimization preferred and accepted and as many sessions with user-plane resources as its maximum, initiates no new PDU session nor transfer from non-3GPP access. -/
abbrev nbN1UserPlaneLimit : Rule (Step userPlaneToAsk) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nbN1UserPlaneLimitCases
  demands x := x.done = false
  respected := { facts := [(nbN1, true)], deed := exceedsMaxUserPlane, done := false }
  broken := { facts := [(nbN1, true)], deed := exceedsMaxUserPlane, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nbN1UserPlaneLimit.watch : Watch nbN1UserPlaneLimit where read := fun es => onlyAbout (nbN1UserPlaneLimitCases.flatMap (·.2.2)) (ueSteps userPlaneToAsk .whole es)

def amfUserPlaneLimitCases : List StepCase :=
  [([nbN1], [], [activatesBeyondLimit])]

/-- For a UE in NB-N1 mode, the AMF lets at most one PDU session have active user-plane resources, or two when the UE supports multiple user-plane resources. -/
abbrev amfUserPlaneLimit : Rule (Step userPlaneActivation) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfUserPlaneLimitCases
  demands x := x.done = false
  respected := { facts := [(nbN1, true)], deed := activatesBeyondLimit, done := false }
  broken := { facts := [(nbN1, true)], deed := activatesBeyondLimit, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfUserPlaneLimit.watch : Watch amfUserPlaneLimit where read := fun es => onlyAbout (amfUserPlaneLimitCases.flatMap (·.2.2)) (networkSteps userPlaneActivation .whole es)

def onlyDefaultQosRuleInNbN1Cases : List StepCase :=
  [([nbN1], [], [addsNonDefaultRule])]

/-- A PDU session in NB-N1 mode has only the default QoS rule. -/
abbrev onlyDefaultQosRuleInNbN1 : Rule (Step sessionRulesInNbN1) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase onlyDefaultQosRuleInNbN1Cases
  demands x := x.done = false
  respected := { facts := [(nbN1, true)], deed := addsNonDefaultRule, done := false }
  broken := { facts := [(nbN1, true)], deed := addsNonDefaultRule, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyDefaultQosRuleInNbN1.watch : Watch onlyDefaultQosRuleInNbN1 where read := fun es => onlyAbout (onlyDefaultQosRuleInNbN1Cases.flatMap (·.2.2)) (ueSteps sessionRulesInNbN1 .whole es ++ networkSteps sessionRulesInNbN1 .whole es)

def passesCiotToLowerLayersCases : List StepCase :=
  [([nbN1, asksUserPlaneCiot], [], [passesCiotIndication]),
   ([nbN1, asksN3Only], [], [passesUserPlaneIndication]),
   ([wbN1, asksCpOrUp], [], [passesCiotIndication])]

/-- Requesting an RRC connection, the UE passes the requested CIoT 5GS optimizations to the lower layers: in NB-N1 mode when it requests user plane CIoT 5GS optimization, with an indication of user plane CIoT 5GS optimization also when it requests N3 data transfer without it; in WB-N1 mode when it requests control plane or user plane CIoT 5GS optimization. -/
abbrev passesCiotToLowerLayers : Rule (Step asksRrcEstablishment) where
  sources := [⟨"24.501", "5.3.21"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesCiotToLowerLayersCases
  demands x := x.done = true
  respected := { facts := [(nbN1, true), (asksUserPlaneCiot, true)], deed := passesCiotIndication, done := true }
  broken := { facts := [(nbN1, true), (asksUserPlaneCiot, true)], deed := passesCiotIndication, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesCiotToLowerLayers.watch : Watch passesCiotToLowerLayers where read := fun es => onlyAbout (passesCiotToLowerLayersCases.flatMap (·.2.2)) (ueSteps asksRrcEstablishment .whole es)

def shouldPageBeforeActiveTimerCases : List StepCase :=
  [([acceptsMicoAndEdrx], [], [edrxBeforeActiveTimer])]

/-- Accepting both MICO mode with active time and eDRX, the network should give extended DRX parameters that allow several paging occasions before the active timer expires. -/
abbrev shouldPageBeforeActiveTimer : Rule (Step fillsMessage) where
  sources := [⟨"24.501", "5.3.22"⟩]
  strength := .should
  actors := ["AMF"]
  applies x := x.inCase shouldPageBeforeActiveTimerCases
  demands x := x.done = true
  respected := { facts := [(acceptsMicoAndEdrx, true)], deed := edrxBeforeActiveTimer, done := true }
  broken := { facts := [(acceptsMicoAndEdrx, true)], deed := edrxBeforeActiveTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldPageBeforeActiveTimer.watch : Watch shouldPageBeforeActiveTimer where read := fun es => onlyAbout (shouldPageBeforeActiveTimerCases.flatMap (·.2.2)) (networkSteps fillsMessage .whole es)

def rejectsForbiddenWirelineCases : List StepCase :=
  [([], [], [rejectsWith77])]

/-- When the conditions of 23.316 for a forbidden area are fulfilled, the AMF sends a REGISTRATION REJECT, SERVICE REJECT or DEREGISTRATION REQUEST with #77 over the wireline access network. -/
abbrev rejectsForbiddenWireline : Rule (Step wirelineForbiddenArea) where
  sources := [⟨"24.501", "5.3.23"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase rejectsForbiddenWirelineCases
  demands x := x.done = true
  respected := { facts := [], deed := rejectsWith77, done := true }
  broken := { facts := [], deed := rejectsWith77, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsForbiddenWireline.watch : Watch rejectsForbiddenWireline where read := fun es => onlyAbout (rejectsForbiddenWirelineCases.flatMap (·.2.2)) (networkSteps wirelineForbiddenArea .whole es)

def noAccessAfter77Cases : List StepCase :=
  [([is5gRg], [], [accessesFiveGcn]),
   ([wagfForCrgOrN5gc], [], [accessesFiveGcn])]

/-- After #77 over wireline access, the 5G-RG does not access the 5GCN over that wireline access network until it is switched off, its UICC is removed or it uses another wireline access network; the W-AGF acting on behalf of the FN-CRG, or of an N5GC device it serves, does not access the 5GCN until it determines that the FN-CRG is switched off. -/
abbrev noAccessAfter77 : Rule (Step wireline77Moment) where
  sources := [⟨"24.501", "5.3.23"⟩]
  strength := .must
  actors := ["5G-RG", "W-AGF"]
  applies x := x.inCase noAccessAfter77Cases
  demands x := x.done = false
  respected := { facts := [(is5gRg, true)], deed := accessesFiveGcn, done := false }
  broken := { facts := [(is5gRg, true)], deed := accessesFiveGcn, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAccessAfter77.watch : Watch noAccessAfter77 where read := fun es => onlyAbout (noAccessAfter77Cases.flatMap (·.2.2)) (ueSteps wireline77Moment .whole es)

end FiveG.Nas
