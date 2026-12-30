import FiveG.NrIdle.Reading

/-! The support that AS gives to the selection of a PLMN, an SNPN or a CAG, as far as no number is needed (38.304 5.1). -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Nas

/-- On request of NAS, the AS searches for available PLMNs, or for SNPNs in SNPN access mode, and reports them to NAS. -/
abbrev searchesOnRequest : Rule (IdleDeed [networkSearch]) where
  sources := [⟨"38.304", "5.1"⟩, ⟨"38.304", "5.1.1.1"⟩, ⟨"38.304", "5.1.2.1"⟩, ⟨"38.304", "4.2"⟩]
  strength := .must
  actors := ["AS"]
  applies x := x.is networksRequested
  demands x := x.done = true
  respected := { deed := networkSearch, known := [networksRequested] }
  broken := { deed := networkSearch, done := false, known := [networksRequested] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchesOnRequest.watch : Watch searchesOnRequest where read := occasions [networkSearch]

/-- The AS also reports available PLMNs, or SNPNs in SNPN access mode, autonomously. -/
abbrev mayReportAlone : Rule (IdleDeed [autonomousReport]) where
  sources := [⟨"38.304", "5.1"⟩, ⟨"38.304", "4.2"⟩]
  strength := .may
  actors := ["AS"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := autonomousReport }
  broken := { deed := autonomousReport, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReportAlone.watch : Watch mayReportAlone where read := occasions [autonomousReport]

/-- Available SNPNs are searched on NR cells only. -/
abbrev snpnsOnlyOnNr : Rule (IdleDeed [snpnSearchOnOtherRat]) where
  sources := [⟨"38.304", "5.1.2.1"⟩, ⟨"38.304", "4.2"⟩, ⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["AS"]
  applies _ := True
  demands x := x.done = false
  respected := { deed := snpnSearchOnOtherRat, done := false }
  broken := { deed := snpnSearchOnOtherRat }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnsOnlyOnNr.watch : Watch snpnsOnlyOnNr where read := occasions [snpnSearchOnOtherRat]

/-- During SNPN selection, the UE may receive the HRNNs of the SNPNs, the indicators of access with credentials from a Credentials Holder, of registration attempts from UEs not configured for the SNPN and of onboarding, and the supported Group IDs. -/
abbrev mayReadAboutSnpns : Rule (IdleDeed [readsHrnn, readsCredentialsHolderIndicator, readsUnconfiguredIndicator, readsOnboardingIndicator, readsGroupIds]) where
  sources := [⟨"38.304", "5.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is snpnMode
  demands x := x.done = true
  respected := { deed := readsHrnn, known := [snpnMode] }
  broken := { deed := readsHrnn, done := false, known := [snpnMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReadAboutSnpns.watch : Watch mayReadAboutSnpns where read := occasions [readsHrnn, readsCredentialsHolderIndicator, readsUnconfiguredIndicator, readsOnboardingIndicator, readsGroupIds]

/-- The search for PLMNs or SNPNs may be stopped on request from NAS. -/
abbrev mayStopSearch : Rule (IdleDeed [stopsNetworkSearch]) where
  sources := [⟨"38.304", "5.1.1.2"⟩, ⟨"38.304", "5.1.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is stopRequested
  demands x := x.done = true
  respected := { deed := stopsNetworkSearch, known := [stopRequested] }
  broken := { deed := stopsNetworkSearch, done := false, known := [stopRequested] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStopSearch.watch : Watch mayStopSearch where read := occasions [stopsNetworkSearch]

/-- The UE has to scan all channels, and NAS alone can end a search early: the UE does not stop a search for PLMNs or SNPNs that NAS has not asked it to stop. -/
abbrev stopsOnlyOnRequest : Rule (IdleDeed [stopsNetworkSearch]) where
  sources := [⟨"38.304", "5.1.1.2"⟩, ⟨"38.304", "5.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.is stopRequested
  respected := { deed := stopsNetworkSearch, known := [stopRequested] }
  broken := { deed := stopsNetworkSearch }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsOnlyOnRequest.watch : Watch stopsOnlyOnRequest where read := occasions [stopsNetworkSearch]

/-- The UE may use stored information, if it has any, to optimise the search for PLMNs or SNPNs and to expedite the cell selection. -/
abbrev mayUseStoredInformation : Rule (IdleDeed [usesStoredInformation]) where
  sources := [⟨"38.304", "5.1.1.2"⟩, ⟨"38.304", "5.1.2.2"⟩, ⟨"38.304", "5.2.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is hasStoredInformation
  demands x := x.done = true
  respected := { deed := usesStoredInformation, known := [hasStoredInformation] }
  broken := { deed := usesStoredInformation, done := false, known := [hasStoredInformation] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseStoredInformation.watch : Watch mayUseStoredInformation where read := occasions [usesStoredInformation]

/-- Once a PLMN or SNPN has been selected, the UE performs the cell selection procedure to select a suitable cell of it to camp on. -/
abbrev selectsCellAfterNetwork : Rule (IdleDeed [cellSelectionStart]) where
  sources := [⟨"38.304", "5.1.1.2"⟩, ⟨"38.304", "5.1.2.2"⟩, ⟨"38.304", "4.1"⟩, ⟨"23.122", "2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is networkSelectedAnew
  demands x := x.done = true
  respected := { deed := cellSelectionStart, known := [networkSelectedAnew] }
  broken := { deed := cellSelectionStart, done := false, known := [networkSelectedAnew] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectsCellAfterNetwork.watch : Watch selectsCellAfterNetwork where read := occasions [cellSelectionStart]

/-- If NAS has selected a CAG and provided this selection to AS, the UE searches for an acceptable or suitable cell belonging to this CAG to camp on. -/
abbrev searchesCellOfSelectedCag : Rule (IdleDeed [searchesCellOfCag]) where
  sources := [⟨"38.304", "5.1.1.2"⟩, ⟨"38.304", "4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is cagSelected
  demands x := x.done = true
  respected := { deed := searchesCellOfCag, known := [cagSelected] }
  broken := { deed := searchesCellOfCag, done := false, known := [cagSelected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchesCellOfSelectedCag.watch : Watch searchesCellOfSelectedCag where read := occasions [searchesCellOfCag]

/-- One UE for each rule above, in the same order: an occasion for the rule, and what the UE makes of it. -/
def networkSearchScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.cause, networksRequested), (.deed, networkSearch)] ++
  story 4 "ue 2" [(.fact, isUe), (.deed, autonomousReport)] ++
  story 6 "ue 3" [(.fact, isUe), (.omission, snpnSearchOnOtherRat)] ++
  story 8 "ue 4" [(.fact, isUe), (.fact, snpnMode), (.deed, readsHrnn)] ++
  story 11 "ue 5" [(.fact, isUe), (.cause, stopRequested), (.deed, stopsNetworkSearch)] ++
  story 14 "ue 6" [(.fact, isUe), (.fact, hasStoredInformation), (.deed, usesStoredInformation)] ++
  story 17 "ue 7" [(.fact, isUe), (.cause, networkSelectedAnew), (.deed, cellSelectionStart)] ++
  story 20 "ue 8" [(.fact, isUe), (.cause, cagSelected), (.deed, searchesCellOfCag)]

def networkSearchSubject : Subject where
  title := "38.304: search for networks"
  members := [⟨searchesOnRequest.watch⟩, ⟨mayReportAlone.watch⟩, ⟨snpnsOnlyOnNr.watch⟩, ⟨mayReadAboutSnpns.watch⟩,
    ⟨mayStopSearch.watch⟩, ⟨stopsOnlyOnRequest.watch⟩, ⟨mayUseStoredInformation.watch⟩, ⟨selectsCellAfterNetwork.watch⟩, ⟨searchesCellOfSelectedCag.watch⟩]
  scenario := networkSearchScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
