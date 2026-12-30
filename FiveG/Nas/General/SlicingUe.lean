import FiveG.Nas.General.Vocabulary

/-! What the UE does with the NSSAIs it receives and requests (24.501 4.6.1, 4.6.2.1) -/
namespace FiveG.Nas

def appliesSliceListsCases : List StepCase :=
  [([getsAllowed], [], [allowedPerAccess]),
   ([getsRejectedRa], [noValidArea], [rejectedRaPerAccess]),
   ([getsRejectedRa, noValidArea], [], [rejectedRaForItsTa]),
   ([getsPending], [], [pendingBothAccesses]),
   ([getsRejectedPlmn], [], [rejectedPlmnWhole]),
   ([getsRejectedNssaa], [], [rejectedNssaaWhole]),
   ([getsRejectedMax], [], [rejectedMaxPlmnAccess]),
   ([getsAlternative], [], [alternativePerAccess]),
   ([getsPartAllowed], [], [partialFor3gppArea]),
   ([getsPartRejected], [], [partialFor3gppArea])]

/-- The UE applies the allowed, the alternative and the rejected NSSAI for the current registration area to the access over which they came and to the registration area (the last one, without valid registration area, to the tracking area where it came); the pending NSSAI to both accesses; the rejected NSSAI for the current PLMN or SNPN and for the failed or revoked NSSAA to the whole PLMN or SNPN; the one for the maximum number of UEs to the PLMN or SNPN and the access over which it came; the partially allowed and rejected NSSAI to 3GPP access and the registration area. -/
abbrev appliesSliceLists : Rule (Step ueGetsSliceLists) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase appliesSliceListsCases
  demands x := x.done = true
  respected := { facts := [(getsAllowed, true)], deed := allowedPerAccess, done := true }
  broken := { facts := [(getsAllowed, true)], deed := allowedPerAccess, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def appliesSliceLists.watch : Watch appliesSliceLists where read := fun es => onlyAbout (appliesSliceListsCases.flatMap (·.2.2)) (ueSteps ueGetsSliceLists .whole es)

def listsCoverEquivalentsCases : List StepCase :=
  [([getsAllowed, areaWithEquivalents], [], [appliesToEquivalentsInArea]),
   ([getsRejectedRa, areaWithEquivalents], [], [appliesToEquivalentsInArea]),
   ([getsRejectedNssaa, areaWithEquivalents], [], [appliesToEquivalentsInArea]),
   ([getsRejectedMax, areaWithEquivalents], [], [appliesToEquivalentsInArea]),
   ([getsPending, areaWithEquivalents], [], [appliesToEquivalentsInArea])]

/-- When the registration area has TAIs of equivalent PLMNs, the allowed NSSAI, the rejected NSSAI for the current registration area, for the failed or revoked NSSAA, for the maximum number of UEs, and the pending NSSAI apply to these PLMNs in this registration area. -/
abbrev listsCoverEquivalents : Rule (Step ueGetsSliceLists) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase listsCoverEquivalentsCases
  demands x := x.done = true
  respected := { facts := [(getsAllowed, true), (areaWithEquivalents, true)], deed := appliesToEquivalentsInArea, done := true }
  broken := { facts := [(getsAllowed, true), (areaWithEquivalents, true)], deed := appliesToEquivalentsInArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsCoverEquivalents.watch : Watch listsCoverEquivalents where read := fun es => onlyAbout (listsCoverEquivalentsCases.flatMap (·.2.2)) (ueSteps ueGetsSliceLists .whole es)

def setsMissingMappedCases : List StepCase :=
  [([notImsiPlmn, mappedMissing], [], [setsMappedLocally]),
   ([rejectedWithoutMapped], [], [setsMappedLocally])]

/-- In a PLMN whose code is not that of the IMSI, the UE sets locally each missing mapped S-NSSAI of the allowed or configured NSSAI to the value received; it does so as well for rejected S-NSSAIs received without mapped S-NSSAIs, unless they are rejected for the failed or revoked NSSAA. -/
abbrev setsMissingMapped : Rule (Step ueGetsSliceLists) where
  sources := [⟨"24.501", "4.6.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase setsMissingMappedCases
  demands x := x.done = true
  respected := { facts := [(notImsiPlmn, true), (mappedMissing, true)], deed := setsMappedLocally, done := true }
  broken := { facts := [(notImsiPlmn, true), (mappedMissing, true)], deed := setsMappedLocally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setsMissingMapped.watch : Watch setsMissingMapped where read := fun es => onlyAbout (setsMissingMappedCases.flatMap (·.2.2)) (ueSteps ueGetsSliceLists .whole es)

def allowedValidUntilNewCases : List StepCase :=
  [([getsAllowed], [], [keepsAllowedUntilNew])]

/-- The UE keeps the last allowed NSSAI received as valid until a new one comes. -/
abbrev allowedValidUntilNew : Rule (Step ueGetsSliceLists) where
  sources := [⟨"24.501", "4.6.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase allowedValidUntilNewCases
  demands x := x.done = true
  respected := { facts := [(getsAllowed, true)], deed := keepsAllowedUntilNew, done := true }
  broken := { facts := [(getsAllowed, true)], deed := keepsAllowedUntilNew, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowedValidUntilNew.watch : Watch allowedValidUntilNew where read := fun es => onlyAbout (allowedValidUntilNewCases.flatMap (·.2.2)) (ueSteps ueGetsSliceLists .whole es)

def mayDropMaxRejectedAtExpiryCases : List StepCase :=
  [([t3526ForMaxReject], [], [removesFromMaxRejected])]

/-- When T3526 of an S-NSSAI, started at its rejection for the maximum number of UEs, expires, the UE may remove it from the rejected NSSAI for the maximum number of UEs reached. -/
abbrev mayDropMaxRejectedAtExpiry : Rule (Step t3526Expiry) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayDropMaxRejectedAtExpiryCases
  demands x := x.done = true
  respected := { facts := [(t3526ForMaxReject, true)], deed := removesFromMaxRejected, done := true }
  broken := { facts := [(t3526ForMaxReject, true)], deed := removesFromMaxRejected, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDropMaxRejectedAtExpiry.watch : Watch mayDropMaxRejectedAtExpiry where read := fun es => onlyAbout (mayDropMaxRejectedAtExpiryCases.flatMap (·.2.2)) (ueSteps t3526Expiry .whole es)

def stopsT3526OnRemovalCases : List StepCase :=
  [([t3526Runs], [], [stopsSliceT3526])]

/-- When S-NSSAIs leave the rejected NSSAI for the maximum number of UEs reached, the UE stops their T3526 if it runs. -/
abbrev stopsT3526OnRemoval : Rule (Step leavesMaxRejected) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase stopsT3526OnRemovalCases
  demands x := x.done = true
  respected := { facts := [(t3526Runs, true)], deed := stopsSliceT3526, done := true }
  broken := { facts := [(t3526Runs, true)], deed := stopsSliceT3526, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsT3526OnRemoval.watch : Watch stopsT3526OnRemoval where read := fun es => onlyAbout (stopsT3526OnRemovalCases.flatMap (·.2.2)) (ueSteps leavesMaxRejected .whole es)

/-- The cases of `keepsT3526InEpc`.
Differs: FiveG.Nas.stopsT3526OnRemovalCases, that one demands to stop the timer at another moment; this one forbids it -/
def keepsT3526InEpcCases : List StepCase :=
  [([t3526Runs], [], [stopsSliceT3526])]

/-- Selecting an E-UTRA cell connected to EPC does not make the UE stop T3526. -/
abbrev keepsT3526InEpc : Rule (Step selectsEpcCell) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsT3526InEpcCases
  demands x := x.done = false
  respected := { facts := [(t3526Runs, true)], deed := stopsSliceT3526, done := false }
  broken := { facts := [(t3526Runs, true)], deed := stopsSliceT3526, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsT3526InEpc.watch : Watch keepsT3526InEpc where read := fun es => onlyAbout (keepsT3526InEpcCases.flatMap (·.2.2)) (ueSteps selectsEpcCell .whole es)

def sendsRequestedNssaiCases : List StepCase :=
  [([hasConfiguredNssai], [periodicUpdating, forOnboarding, nbN1QuietUpdate], [sendsRequested]),
   ([hasAllowedNssai], [periodicUpdating, forOnboarding, nbN1QuietUpdate], [sendsRequested]),
   ([hasDefaultConfigured], [hasConfiguredNssai, hasAllowedNssai, periodicUpdating, forOnboarding, nbN1QuietUpdate], [sendsRequested, saysFromDefault])]

/-- At a registration other than for periodic update, onboarding services in SNPN, or mobility while registered for onboarding, a UE with a configured or an allowed NSSAI for the network sends a requested NSSAI; without either but with a default configured NSSAI, it sends one too and indicates that it comes from the default configured NSSAI. Not for the case of NB-N1 mode below. -/
abbrev sendsRequestedNssai : Rule (Step ueRegistersSlices) where
  sources := [⟨"24.501", "4.6.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sendsRequestedNssaiCases
  demands x := x.done = true
  respected := { facts := [(hasConfiguredNssai, true), (periodicUpdating, false), (forOnboarding, false), (nbN1QuietUpdate, false)], deed := sendsRequested, done := true }
  broken := { facts := [(hasConfiguredNssai, true), (periodicUpdating, false), (forOnboarding, false), (nbN1QuietUpdate, false)], deed := sendsRequested, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsRequestedNssai.watch : Watch sendsRequestedNssai where read := fun es => onlyAbout (sendsRequestedNssaiCases.flatMap (·.2.2)) (ueSteps ueRegistersSlices .whole es)

def noRequestedNssaiCases : List StepCase :=
  [([nbN1QuietUpdate], [], [sendsRequested]),
   ([forOnboarding], [], [sendsRequested])]

/-- No requested NSSAI from a UE in NB-N1 mode updating for mobility in its current registration area without changing slices, nor from a UE registering or registered for onboarding services in SNPN. -/
abbrev noRequestedNssai : Rule (Step ueRegistersSlices) where
  sources := [⟨"24.501", "4.6.2.1"⟩, ⟨"24.501", "4.14.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRequestedNssaiCases
  demands x := x.done = false
  respected := { facts := [(nbN1QuietUpdate, true)], deed := sendsRequested, done := false }
  broken := { facts := [(nbN1QuietUpdate, true)], deed := sendsRequested, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRequestedNssai.watch : Watch noRequestedNssai where read := fun es => onlyAbout (noRequestedNssaiCases.flatMap (·.2.2)) (ueSteps ueRegistersSlices .whole es)

def givesMappedWithRequestedCases : List StepCase :=
  [([gotMapped], [], [givesMappedForRequested])]

/-- A UE that received mapped S-NSSAIs from the network also gives the mapped S-NSSAIs for the requested NSSAI. -/
abbrev givesMappedWithRequested : Rule (Step ueRegistersSlices) where
  sources := [⟨"24.501", "4.6.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesMappedWithRequestedCases
  demands x := x.done = true
  respected := { facts := [(gotMapped, true)], deed := givesMappedForRequested, done := true }
  broken := { facts := [(gotMapped, true)], deed := givesMappedForRequested, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesMappedWithRequested.watch : Watch givesMappedWithRequested where read := fun es => onlyAbout (givesMappedWithRequestedCases.flatMap (·.2.2)) (ueSteps ueRegistersSlices .whole es)

def pendingNotRequestedCases : List StepCase :=
  [([withPending], [], [requestsPendingSlice])]

/-- The UE puts in the requested NSSAI no S-NSSAI of the pending NSSAI it stores, whatever the access. -/
abbrev pendingNotRequested : Rule (Step ueRegistersSlices) where
  sources := [⟨"24.501", "4.6.2.4"⟩, ⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase pendingNotRequestedCases
  demands x := x.done = false
  respected := { facts := [(withPending, true)], deed := requestsPendingSlice, done := false }
  broken := { facts := [(withPending, true)], deed := requestsPendingSlice, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingNotRequested.watch : Watch pendingNotRequested where read := fun es => onlyAbout (pendingNotRequestedCases.flatMap (·.2.2)) (ueSteps ueRegistersSlices .whole es)

def keepsAllowedInNewRequestCases : List StepCase :=
  [([withPending, wantsMoreSlices, keepsUsingAllowed], [], [requestsNewWithAllowed])]

/-- A UE with a pending NSSAI that registers to more S-NSSAIs also requests S-NSSAIs of its allowed or partially allowed NSSAI if it still wants to use them. -/
abbrev keepsAllowedInNewRequest : Rule (Step ueRegistersSlices) where
  sources := [⟨"24.501", "4.6.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsAllowedInNewRequestCases
  demands x := x.done = true
  respected := { facts := [(withPending, true), (wantsMoreSlices, true), (keepsUsingAllowed, true)], deed := requestsNewWithAllowed, done := true }
  broken := { facts := [(withPending, true), (wantsMoreSlices, true), (keepsUsingAllowed, true)], deed := requestsNewWithAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsAllowedInNewRequest.watch : Watch keepsAllowedInNewRequest where read := fun es => onlyAbout (keepsAllowedInNewRequestCases.flatMap (·.2.2)) (ueSteps ueRegistersSlices .whole es)

def usesReceivedSliceCases : List StepCase :=
  [([mappedOnlyLocal], [], [usesSliceAsReceived])]

/-- In any NAS message, an S-NSSAI for which no mapped S-NSSAI came is used as the serving network gave it, without the mapped S-NSSAI set locally. -/
abbrev usesReceivedSlice : Rule (Step ueWritesSlice) where
  sources := [⟨"24.501", "4.6.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase usesReceivedSliceCases
  demands x := x.done = true
  respected := { facts := [(mappedOnlyLocal, true)], deed := usesSliceAsReceived, done := true }
  broken := { facts := [(mappedOnlyLocal, true)], deed := usesSliceAsReceived, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesReceivedSlice.watch : Watch usesReceivedSlice where read := fun es => onlyAbout (usesReceivedSliceCases.flatMap (·.2.2)) (ueSteps ueWritesSlice .whole es)

def mayChangeSlicesCases : List StepCase :=
  [([], [], [changesSlicesByRegistration])]

/-- The UE may change the set of its slices while registered, by a registration. -/
abbrev mayChangeSlices : Rule (Step ueWantsOtherSlices) where
  sources := [⟨"24.501", "4.6.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayChangeSlicesCases
  demands x := x.done = true
  respected := { facts := [], deed := changesSlicesByRegistration, done := true }
  broken := { facts := [], deed := changesSlicesByRegistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayChangeSlices.watch : Watch mayChangeSlices where read := fun es => onlyAbout (mayChangeSlicesCases.flatMap (·.2.2)) (ueSteps ueWantsOtherSlices .whole es)

def mayUseAllowedOfAreaCases : List StepCase :=
  [([allowedForEquivalents], [], [usesAllowedOfArea])]

/-- Outside the registration area, an allowed NSSAI got for an area with TAIs of equivalent PLMNs may serve to form the requested NSSAI for any of them. -/
abbrev mayUseAllowedOfArea : Rule (Step ueOutsideAllowedArea) where
  sources := [⟨"24.501", "4.6.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayUseAllowedOfAreaCases
  demands x := x.done = true
  respected := { facts := [(allowedForEquivalents, true)], deed := usesAllowedOfArea, done := true }
  broken := { facts := [(allowedForEquivalents, true)], deed := usesAllowedOfArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseAllowedOfArea.watch : Watch mayUseAllowedOfArea where read := fun es => onlyAbout (mayUseAllowedOfAreaCases.flatMap (·.2.2)) (ueSteps ueOutsideAllowedArea .whole es)

end FiveG.Nas
