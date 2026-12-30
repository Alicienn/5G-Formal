import FiveG.Nas.General.Vocabulary

/-! Non-public networks (24.501 4.14) -/
namespace FiveG.Nas

def snpnUeDemandsCases : List StepCase :=
  [([snpnEnabled], [], [keepsSnpnForbiddenLists]),
   ([snpnMode], [], [selectsSnpnNotPlmn]),
   ([registeredToSnpn], [], [usesOnlySnpnPolicies, identityAs55122, lastTaiSameSnpn]),
   ([onboardingInitial], [], [typeSnpnOnboarding]),
   ([emergencyDialledNoSupport], [], [deregistersLocallyForEmergency]),
   ([snpnViaPlmn], [], [snpnViaPlmnAsUntrusted]),
   ([snpnMode, ecallOnlyUsim], [], [ignoresEcallOnly])]

/-- An SNPN-enabled UE keeps its forbidden SNPN lists across activation and deactivation of the mode; in the mode it selects SNPNs, not PLMNs; at an SNPN it uses only that SNPN's UE policies, handles its 5GS mobile identity as 5.5.1.2.2 says and counts only last visited TAIs of the same SNPN or subscription; an initial registration for onboarding has type SNPN onboarding registration; registered for onboarding, dialling an emergency number the SNPN does not support, it de-registers locally and selects a domain; SNPN via PLMN and PLMN via SNPN use the non-3GPP 5GMM procedures; the eCall only configuration of the USIM is ignored. -/
abbrev snpnUeDemands : Rule (Step ueInSnpnMode) where
  sources := [⟨"24.501", "4.14.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase snpnUeDemandsCases
  demands x := x.done = true
  respected := { facts := [(snpnEnabled, true)], deed := keepsSnpnForbiddenLists, done := true }
  broken := { facts := [(snpnEnabled, true)], deed := keepsSnpnForbiddenLists, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnUeDemands.watch : Watch snpnUeDemands where read := fun es => onlyAbout (snpnUeDemandsCases.flatMap (·.2.2)) (ueSteps ueInSnpnMode .whole es)

def notInSnpnCases : List StepCase :=
  [([], [snpnEnabled], [operatesSnpnMode]),
   ([snpnMode], [], [snpnS1Change]),
   ([snpnMode], [], [snpnUsesCag]),
   ([snpnMode], [], [snpnUsesCiot]),
   ([snpnMode], [], [snpnEmergencyFallback]),
   ([snpnMode], [], [snpnEcallIms]),
   ([snpnMode], [], [snpnAtuc]),
   ([snpnServicesViaPlmn], [], [emergencyViaPlmnSnpn]),
   ([snpnMode], [], [movesSnpnPlmn])]

/-- A UE not SNPN enabled never operates in SNPN access operation mode; in the mode, no inter-system change with S1 mode, CAG, CIoT 5GS optimizations, emergency services fallback, eCall over IMS, access technology utilization control, move between SNPN and PLMN, nor emergency services in an SNPN reached via a PLMN. -/
abbrev notInSnpn : Rule (Step ueInSnpnMode) where
  sources := [⟨"24.501", "4.14.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase notInSnpnCases
  demands x := x.done = false
  respected := { facts := [(snpnEnabled, false)], deed := operatesSnpnMode, done := false }
  broken := { facts := [(snpnEnabled, false)], deed := operatesSnpnMode, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notInSnpn.watch : Watch notInSnpn where read := fun es => onlyAbout (notInSnpnCases.flatMap (·.2.2)) (ueSteps ueInSnpnMode .whole es)

def mayUseMusimInSnpnCases : List StepCase :=
  [([musimCapable], [], [usesMusimProcedures])]

/-- Such a UE may use the MUSIM procedures even without several valid USIMs. -/
abbrev mayUseMusimInSnpn : Rule (Step ueInSnpnMode) where
  sources := [⟨"24.501", "4.14.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayUseMusimInSnpnCases
  demands x := x.done = true
  respected := { facts := [(musimCapable, true)], deed := usesMusimProcedures, done := true }
  broken := { facts := [(musimCapable, true)], deed := usesMusimProcedures, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseMusimInSnpn.watch : Watch mayUseMusimInSnpn where read := fun es => onlyAbout (mayUseMusimInSnpnCases.flatMap (·.2.2)) (ueSteps ueInSnpnMode .whole es)

def snpnAmfDemandsCases : List StepCase :=
  [([snpnMode], [], [onlyOwnTais]),
   ([forOnboarding], [], [usesOnboardingSlice, storesOnboardingIndication])]

/-- The AMF of an SNPN gives only TAIs of the registered SNPN in the registration area, LADN service area and service area restrictions of 3GPP access; for onboarding services, it uses the S-NSSAI of its onboarding configuration data and stores the indication in the 5GMM context. -/
abbrev snpnAmfDemands : Rule (Step amfServesSnpn) where
  sources := [⟨"24.501", "4.14.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase snpnAmfDemandsCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, true)], deed := onlyOwnTais, done := true }
  broken := { facts := [(snpnMode, true)], deed := onlyOwnTais, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnAmfDemands.watch : Watch snpnAmfDemands where read := fun es => onlyAbout (snpnAmfDemandsCases.flatMap (·.2.2)) (networkSteps amfServesSnpn .whole es)

def snpnAmfLimitsCases : List StepCase :=
  [([forOnboarding], [], [nssaaForOnboarding]),
   ([snpnMode], [], [usesPlmnOnlyCauses])]

/-- No NSSAA for the S-NSSAI of onboarding, and no 5GMM cause #11, #31, #73 or #76 in an SNPN. -/
abbrev snpnAmfLimits : Rule (Step amfServesSnpn) where
  sources := [⟨"24.501", "4.14.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase snpnAmfLimitsCases
  demands x := x.done = false
  respected := { facts := [(forOnboarding, true)], deed := nssaaForOnboarding, done := false }
  broken := { facts := [(forOnboarding, true)], deed := nssaaForOnboarding, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnAmfLimits.watch : Watch snpnAmfLimits where read := fun es => onlyAbout (snpnAmfLimitsCases.flatMap (·.2.2)) (networkSteps amfServesSnpn .whole es)

def plmnNoSnpnCausesCases : List StepCase :=
  [([], [snpnMode], [usesSnpnOnlyCauses])]

/-- No 5GMM cause #74 or #75 in a PLMN. -/
abbrev plmnNoSnpnCauses : Rule (Step amfOfPlmnRejects) where
  sources := [⟨"24.501", "4.14.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase plmnNoSnpnCausesCases
  demands x := x.done = false
  respected := { facts := [(snpnMode, false)], deed := usesSnpnOnlyCauses, done := false }
  broken := { facts := [(snpnMode, false)], deed := usesSnpnOnlyCauses, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plmnNoSnpnCauses.watch : Watch plmnNoSnpnCauses where read := fun es => onlyAbout (plmnNoSnpnCausesCases.flatMap (·.2.2)) (networkSteps amfOfPlmnRejects .whole es)

def copiesCagCases : List StepCase :=
  [([noCagInMe, cagInUsim], [], [copiesCagFromUsim])]

/-- At USIM insertion, without a CAG information list in the ME for this SUPI, the UE copies the one of the USIM into the ME. -/
abbrev copiesCag : Rule (Step ueGetsUsim) where
  sources := [⟨"24.501", "4.14.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase copiesCagCases
  demands x := x.done = true
  respected := { facts := [(noCagInMe, true), (cagInUsim, true)], deed := copiesCagFromUsim, done := true }
  broken := { facts := [(noCagInMe, true), (cagInUsim, true)], deed := copiesCagFromUsim, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def copiesCag.watch : Watch copiesCag where read := fun es => onlyAbout (copiesCagCases.flatMap (·.2.2)) (ueSteps ueGetsUsim .whole es)

def storesCagCases : List StepCase :=
  [([], [], [storesCagNonVolatile])]

/-- A CAG information list from the network is stored in non-volatile memory of the ME. -/
abbrev storesCag : Rule (Step ueGetsCagList) where
  sources := [⟨"24.501", "4.14.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesCagCases
  demands x := x.done = true
  respected := { facts := [], deed := storesCagNonVolatile, done := true }
  broken := { facts := [], deed := storesCagNonVolatile, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesCag.watch : Watch storesCag where read := fun es => onlyAbout (storesCagCases.flatMap (·.2.2)) (ueSteps ueGetsCagList .whole es)

def keepsCagWhenDeregisteredCases : List StepCase :=
  [([], [], [deletesCagList])]

/-- Entering 5GMM-DEREGISTERED does not delete the CAG information list. -/
abbrev keepsCagWhenDeregistered : Rule (Step ueDeregistersWithCag) where
  sources := [⟨"24.501", "4.14.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsCagWhenDeregisteredCases
  demands x := x.done = false
  respected := { facts := [], deed := deletesCagList, done := false }
  broken := { facts := [], deed := deletesCagList, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsCagWhenDeregistered.watch : Watch keepsCagWhenDeregistered where read := fun es => onlyAbout (keepsCagWhenDeregisteredCases.flatMap (·.2.2)) (ueSteps ueDeregistersWithCag .whole es)

def mayCagEmergencyCases : List StepCase :=
  [([], [], [emergencyViaUnallowedCell])]

/-- A UE supporting CAG may register for emergency services via a non-CAG cell where it may use only CAG cells, or via a CAG cell with no allowed CAG-ID. -/
abbrev mayCagEmergency : Rule (Step ueCagEmergency) where
  sources := [⟨"24.501", "4.14.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayCagEmergencyCases
  demands x := x.done = true
  respected := { facts := [], deed := emergencyViaUnallowedCell, done := true }
  broken := { facts := [], deed := emergencyViaUnallowedCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayCagEmergency.watch : Watch mayCagEmergency where read := fun es => onlyAbout (mayCagEmergencyCases.flatMap (·.2.2)) (ueSteps ueCagEmergency .whole es)

def amfCagEmergencyAsCases : List StepCase :=
  [([], [], [actsAs5542Etc])]

/-- With such a UE having an emergency PDU session, the AMF acts as 5.4.4.2, 5.5.1.3.4 or 5.6.1.4.1 say. -/
abbrev amfCagEmergencyAs : Rule (Step amfCagEmergency) where
  sources := [⟨"24.501", "4.14.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfCagEmergencyAsCases
  demands x := x.done = true
  respected := { facts := [], deed := actsAs5542Etc, done := true }
  broken := { facts := [], deed := actsAs5542Etc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfCagEmergencyAs.watch : Watch amfCagEmergencyAs where read := fun es => onlyAbout (amfCagEmergencyAsCases.flatMap (·.2.2)) (networkSteps amfCagEmergency .whole es)

def leavesExpiredCagCases : List StepCase :=
  [([], [cagOnlyIndication], [leavesForCagSearch]),
   ([cagOnlyIndication, someCagAllowed], [], [leavesForCagSearch]),
   ([cagOnlyIndication], [someCagAllowed, hasEmergencySession], [leavesForPlmnSearch]),
   ([cagOnlyIndication, hasEmergencySession], [someCagAllowed], [keepsOnlyEmergency])]

/-- When no CAG-ID of the current CAG cell stays allowed, the UE aborts its procedures, releases its connection and searches a suitable cell in 5GMM-REGISTERED.LIMITED-SERVICE, unless it may use CAG cells only and none is allowed: then it selects a PLMN in 5GMM-REGISTERED.PLMN-SEARCH, or with an emergency PDU session keeps only that session in 5GMM-REGISTERED.LIMITED-SERVICE. -/
abbrev leavesExpiredCag : Rule (Step ueCagExpires) where
  sources := [⟨"24.501", "4.14.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesExpiredCagCases
  demands x := x.done = true
  respected := { facts := [(cagOnlyIndication, false)], deed := leavesForCagSearch, done := true }
  broken := { facts := [(cagOnlyIndication, false)], deed := leavesForCagSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesExpiredCag.watch : Watch leavesExpiredCag where read := fun es => onlyAbout (leavesExpiredCagCases.flatMap (·.2.2)) (ueSteps ueCagExpires .whole es)

end FiveG.Nas
