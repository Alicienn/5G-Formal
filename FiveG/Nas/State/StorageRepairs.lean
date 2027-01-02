import FiveG.Nas.State.Policy
import FiveG.Nas.State.Storage

/-! More demands on identities and storage (24.501 3.1, C.1, C.2, D.2.1.2) -/
namespace FiveG.Nas

def pcfProcedureEnds := genCause "a UE policy delivery procedure for which the PCF allocated the PTI is completed"
def pcfFreesPti := genDeed "releases the PTI of this procedure"
def pcfFreesPtiAtOnce := genDeed "releases the PTI of this procedure immediately"
def keepsListsForNow := genCause "the UE, out of SNPN access operation mode, has a CAG or disaster roaming parameter to keep while only temporary storage is allowed"
def listsNoLongerNeeded := genCause "the UE that keeps CAG and disaster roaming parameters only temporarily leaves the situation that made it do so"
def storesConfiguredInSnpnMode := genCause "the UE in SNPN access operation mode stores a configured NSSAI"
def nssaiIsOfSnpn := fact "storing a configured NSSAI that is associated with an SNPN"
def tiesNssaiToSnpn := genDeed "stores the configured NSSAI together with the identity of its SNPN"
def fullVpsListApplied := genCause "the UE that supports VPS URSP has applied the deletion that a received VPS URSP configuration of type full list of tuples asks for"

def pcfReleasesItsPtiCases : List StepCase :=
  [([], [], [pcfFreesPti])]

/-- The PCF too releases, once the UE policy delivery procedure is completed, a PTI that it allocated for it. -/
abbrev pcfReleasesItsPti : Rule (Step pcfProcedureEnds) where
  sources := [⟨"24.501", "3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.inCase pcfReleasesItsPtiCases
  demands x := x.done = true
  respected := { facts := [], deed := pcfFreesPti, done := true }
  broken := { facts := [], deed := pcfFreesPti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfReleasesItsPti.watch : Watch pcfReleasesItsPti where read := fun es => onlyAbout (pcfReleasesItsPtiCases.flatMap (·.2.2)) (pcfSteps pcfProcedureEnds .whole es)

def pcfWaitsToReleasePtiCases : List StepCase :=
  [([], [], [pcfFreesPtiAtOnce])]

/-- It should not do so at once. -/
abbrev pcfWaitsToReleasePti : Rule (Step pcfProcedureEnds) where
  sources := [⟨"24.501", "3.1"⟩]
  strength := .should
  actors := ["PCF"]
  applies x := x.inCase pcfWaitsToReleasePtiCases
  demands x := x.done = false
  respected := { facts := [], deed := pcfFreesPtiAtOnce, done := false }
  broken := { facts := [], deed := pcfFreesPtiAtOnce, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfWaitsToReleasePti.watch : Watch pcfWaitsToReleasePti where read := fun es => onlyAbout (pcfWaitsToReleasePtiCases.flatMap (·.2.2)) (pcfSteps pcfProcedureEnds .whole es)

def listsKeptForNowCases : List StepCase :=
  [([emergencyOrECall, supportsCag], [], [(storesForNow "CAG information list")]),
   ([emergencyOrECall, supportsMintKinds], [], [(storesForNow "lists of PLMNs to be used in disaster condition"), (storesForNow "disaster roaming wait range"), (storesForNow "disaster return wait range")]),
   ([emergencyOrECall], [], [(storesForNow "whether disaster roaming is enabled"), (storesForNow "whether disaster roaming in EPS is enabled"), (storesForNow "whether the disaster condition lists of a VPLMN apply")])]

/-- A UE registered for emergency services or configured for eCall only mode keeps temporarily, in the ME only, the CAG information list if it supports CAG, the disaster condition lists and the two wait ranges if it supports MINT or MINT-EPS, and the indications about disaster roaming that it has. -/
abbrev listsKeptForNow : Rule (Step keepsListsForNow) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase listsKeptForNowCases
  demands x := x.done = true
  respected := { facts := [(emergencyOrECall, true), (supportsCag, true)], deed := (storesForNow "CAG information list"), done := true }
  broken := { facts := [(emergencyOrECall, true), (supportsCag, true)], deed := (storesForNow "CAG information list"), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsKeptForNow.watch : Watch listsKeptForNow where read := fun es => onlyAbout (listsKeptForNowCases.flatMap (·.2.2)) (ueSteps keepsListsForNow .whole es)

def listsNotKeptForGoodCases : List StepCase :=
  [([emergencyOrECall], [], [(storesInMe "CAG information list"), (storesInMe "lists of PLMNs to be used in disaster condition"), (storesInMe "disaster roaming wait range"), (storesInMe "disaster return wait range"), (storesInMe "whether disaster roaming is enabled"), (storesInMe "whether disaster roaming in EPS is enabled"), (storesInMe "whether the disaster condition lists of a VPLMN apply")])]

/-- Such a UE puts none of them in the non-volatile memory of the ME. -/
abbrev listsNotKeptForGood : Rule (Step keepsListsForNow) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase listsNotKeptForGoodCases
  demands x := x.done = false
  respected := { facts := [(emergencyOrECall, true)], deed := (storesInMe "CAG information list"), done := false }
  broken := { facts := [(emergencyOrECall, true)], deed := (storesInMe "CAG information list"), done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsNotKeptForGood.watch : Watch listsNotKeptForGood where read := fun es => onlyAbout (listsNotKeptForGoodCases.flatMap (·.2.2)) (ueSteps keepsListsForNow .whole es)

def listsDroppedAfterwardsCases : List StepCase :=
  [([emergencyEnds], [], [(dropsParameter "CAG information list"), (dropsParameter "lists of PLMNs to be used in disaster condition"), (dropsParameter "disaster roaming wait range"), (dropsParameter "disaster return wait range"), (dropsParameter "whether disaster roaming is enabled"), (dropsParameter "whether disaster roaming in EPS is enabled"), (dropsParameter "whether the disaster condition lists of a VPLMN apply")]),
   ([eCallStorageEnds], [], [(dropsParameter "CAG information list"), (dropsParameter "lists of PLMNs to be used in disaster condition"), (dropsParameter "disaster roaming wait range"), (dropsParameter "disaster return wait range"), (dropsParameter "whether disaster roaming is enabled"), (dropsParameter "whether disaster roaming in EPS is enabled"), (dropsParameter "whether the disaster condition lists of a VPLMN apply")])]

/-- The UE deletes the CAG and disaster roaming parameters kept temporarily when it is no more registered for emergency services or, configured for eCall only mode, when it enters eCALL-INACTIVE, is switched off or loses its USIM. -/
abbrev listsDroppedAfterwards : Rule (Step listsNoLongerNeeded) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase listsDroppedAfterwardsCases
  demands x := x.done = true
  respected := { facts := [(emergencyEnds, true)], deed := (dropsParameter "CAG information list"), done := true }
  broken := { facts := [(emergencyEnds, true)], deed := (dropsParameter "CAG information list"), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsDroppedAfterwards.watch : Watch listsDroppedAfterwards where read := fun es => onlyAbout (listsDroppedAfterwardsCases.flatMap (·.2.2)) (ueSteps listsNoLongerNeeded .whole es)

def configuredNssaiHasItsSnpnCases : List StepCase :=
  [([nssaiIsOfSnpn], [], [tiesNssaiToSnpn])]

/-- With a configured NSSAI that belongs to an SNPN, the UE stores the identity of this SNPN. -/
abbrev configuredNssaiHasItsSnpn : Rule (Step storesConfiguredInSnpnMode) where
  sources := [⟨"24.501", "C.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase configuredNssaiHasItsSnpnCases
  demands x := x.done = true
  respected := { facts := [(nssaiIsOfSnpn, true)], deed := tiesNssaiToSnpn, done := true }
  broken := { facts := [(nssaiIsOfSnpn, true)], deed := tiesNssaiToSnpn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configuredNssaiHasItsSnpn.watch : Watch configuredNssaiHasItsSnpn where read := fun es => onlyAbout (configuredNssaiHasItsSnpnCases.flatMap (·.2.2)) (ueSteps storesConfiguredInSnpnMode .whole es)

def fullVpsListIsStoredCases : List StepCase :=
  [([tuplesGiven], [], [storesVps])]

/-- After a full list of tuples made the UE delete what it stored, if anything, the UE stores the tuples received, when there are some. -/
abbrev fullVpsListIsStored : Rule (Step fullVpsListApplied) where
  sources := [⟨"24.501", "D.2.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fullVpsListIsStoredCases
  demands x := x.done = true
  respected := { facts := [(tuplesGiven, true)], deed := storesVps, done := true }
  broken := { facts := [(tuplesGiven, true)], deed := storesVps, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullVpsListIsStored.watch : Watch fullVpsListIsStored where read := fun es => onlyAbout (fullVpsListIsStoredCases.flatMap (·.2.2)) (ueSteps fullVpsListApplied .whole es)

end FiveG.Nas
