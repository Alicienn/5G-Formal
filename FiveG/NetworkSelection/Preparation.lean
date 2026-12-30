import FiveG.NetworkSelection.Events

/-! What the phone uses to select a PLMN: the files of the SIM and of the ME, the equivalent PLMNs, shared cells (23.122 4.4.3.0, 4.9.3.0). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## Information used to select a PLMN -/

def selectionFiles : List String := [hplmnSelector, userSelector, forbiddenPlmns, ehplmnList, forbiddenExtension]

/-- To select a PLMN, the ME utilises all the information about it that is stored in the SIM, such as the HPLMN Selector and the User Controlled PLMN Selector with Access Technology, the Forbidden PLMNs and the Equivalent HPLMN list, and the extension of the "forbidden PLMNs" that it has stored itself, as far as they are available. -/
abbrev allInformationUsed : Rule (IdleDeed (selectionFiles.map uses)) where
  sources := [⟨"23.122", "4.4.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is selectingPlmn ∧ x.is informationAvailable
  demands x := x.done = true
  respected := { deed := uses userSelector, known := [selectingPlmn, informationAvailable] }
  broken := { deed := uses userSelector, done := false, known := [selectingPlmn, informationAvailable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allInformationUsed.watch : Watch allInformationUsed where read := occasions (selectionFiles.map uses)

/-- The phone does not use the PLMN codes contained in the "HPLMN Selector with Access Technology". -/
abbrev codesOfHplmnSelectorUnused : Rule (IdleDeed [usesHplmnSelectorCodes]) where
  sources := [⟨"23.122", "4.4.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is selectingPlmn
  demands x := x.done = false
  respected := { deed := usesHplmnSelectorCodes, done := false, known := [selectingPlmn] }
  broken := { deed := usesHplmnSelectorCodes, known := [selectingPlmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def codesOfHplmnSelectorUnused.watch : Watch codesOfHplmnSelectorUnused where read := occasions [usesHplmnSelectorCodes]

/-- The phone uses the "Operator Controlled PLMN Selector with Access Technology" stored in the ME if its last update was due to steering of roaming information containing the list of preferred PLMN/access technology combinations; otherwise the one retrieved from the SIM. -/
abbrev operatorSelectorUsed : Rule (IdleDeed [uses operatorSelectorOfMe, uses operatorSelectorOfSim]) where
  sources := [⟨"23.122", "4.4.3.0"⟩, ⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.4.3.1.2"⟩, ⟨"23.122", "4.4.3.2.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is selectingPlmn
  demands x := x.done = (x.is updatedBySteering == (x.deed == uses operatorSelectorOfMe))
  respected := { deed := uses operatorSelectorOfMe, known := [selectingPlmn, updatedBySteering] }
  broken := { deed := uses operatorSelectorOfMe, done := false, known := [selectingPlmn, updatedBySteering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def operatorSelectorUsed.watch : Watch operatorSelectorUsed where read := occasions [uses operatorSelectorOfMe, uses operatorSelectorOfSim]

/-- The ME may support the "Operator controlled lower selection-priority PLMN selector with access technology" list. -/
abbrev lspSupportOptional : Rule (IdleDeed [lspSupport]) where
  sources := [⟨"23.122", "4.4.3.0"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := lspSupport }
  broken := { deed := lspSupport, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lspSupportOptional.watch : Watch lspSupportOptional where read := occasions [lspSupport]

/-- If the lower selection-priority list is present in both the USIM and the ME, the one of the USIM is used. An ME that does not support the list treats it as empty. -/
abbrev lspListUsed : Rule (IdleDeed [uses lspListOfUsim, uses lspListOfMe]) where
  sources := [⟨"23.122", "4.4.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is selectingPlmn ∧ (¬ x.is supportsLspList ∨ (x.is lspInUsim ∧ x.is lspInMe))
  demands x := x.done = (x.is supportsLspList && x.deed == uses lspListOfUsim)
  respected := { deed := uses lspListOfUsim, known := [selectingPlmn, supportsLspList, lspInUsim, lspInMe] }
  broken := { deed := uses lspListOfUsim, done := false, known := [selectingPlmn, supportsLspList, lspInUsim, lspInMe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lspListUsed.watch : Watch lspListUsed where read := occasions [uses lspListOfUsim, uses lspListOfMe]

/-- If an entry of a selector indicates no particular access technology, all those supported by the ME are assumed to apply to it. If it only indicates access technologies that the ME does not support, it is ignored; if it indicates at least one that is supported, it is used when the other criteria of the procedure are fulfilled. -/
abbrev entriesOfSelectors : Rule (IdleDeed [assumesAllTechnologies, usesEntry]) where
  sources := [⟨"23.122", "4.4.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed = assumesAllTechnologies ∧ x.is entryWithoutTechnology) ∨ (x.deed = usesEntry ∧ (x.is entryUnsupported ∨ (x.is entrySupported ∧ x.is otherCriteriaFulfilled)))
  demands x := x.done = !x.is entryUnsupported
  respected := { deed := assumesAllTechnologies, known := [entryWithoutTechnology] }
  broken := { deed := assumesAllTechnologies, done := false, known := [entryWithoutTechnology] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entriesOfSelectors.watch : Watch entriesOfSelectors where read := occasions [assumesAllTechnologies, usesEntry]

/-- A phone that is not capable of services which require registration performs the PLMN selection procedures without registration. -/
abbrev selectionWithoutRegistration : Rule (IdleDeed [selectionWithRegistration]) where
  sources := [⟨"23.122", "4.4.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is onlyServicesWithoutRegistration
  demands x := x.done = false
  respected := { deed := selectionWithRegistration, done := false, known := [onlyServicesWithoutRegistration] }
  broken := { deed := selectionWithRegistration, known := [onlyServicesWithoutRegistration] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionWithoutRegistration.watch : Watch selectionWithoutRegistration where read := occasions [selectionWithRegistration]

/-- The phone may support MINT, MINT-EPS or both. -/
abbrev mintSupportOptional : Rule (IdleDeed [mintSupport, mintEpsSupport]) where
  sources := [⟨"23.122", "4.4.3.0"⟩, ⟨"23.122", "3.10.1"⟩, ⟨"23.122", "3.10.3"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := mintSupport }
  broken := { deed := mintSupport, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mintSupportOptional.watch : Watch mintSupportOptional where read := occasions [mintSupport, mintEpsSupport]

def preparationScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, selectingPlmn), (.fact, informationAvailable), (.deed, uses userSelector)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, selectingPlmn), (.omission, usesHplmnSelectorCodes)] ++
  story 8 "ue 3" [(.fact, isUe), (.fact, selectingPlmn), (.fact, updatedBySteering), (.deed, uses operatorSelectorOfMe)] ++
  story 12 "ue 4" [(.fact, isUe), (.deed, lspSupport)] ++
  story 14 "ue 5" [(.fact, isUe), (.fact, selectingPlmn), (.fact, supportsLspList), (.fact, lspInUsim), (.fact, lspInMe), (.deed, uses lspListOfUsim)] ++
  story 20 "ue 6" [(.fact, isUe), (.fact, entryWithoutTechnology), (.deed, assumesAllTechnologies)] ++
  story 23 "ue 7" [(.fact, isUe), (.fact, onlyServicesWithoutRegistration), (.omission, selectionWithRegistration)] ++
  story 26 "ue 8" [(.fact, isUe), (.deed, mintSupport)]

def preparationSubject : Subject where
  title := "23.122: information used to select a PLMN"
  members := [⟨allInformationUsed.watch⟩, ⟨codesOfHplmnSelectorUnused.watch⟩, ⟨operatorSelectorUsed.watch⟩, ⟨lspSupportOptional.watch⟩,
    ⟨lspListUsed.watch⟩, ⟨entriesOfSelectors.watch⟩, ⟨selectionWithoutRegistration.watch⟩, ⟨mintSupportOptional.watch⟩]
  scenario := preparationScenario
  together := Or.inr (by decide +kernel)

/-! ## Equivalent PLMNs and shared cells -/

/-- The list of equivalent PLMNs is replaced or deleted at the end of each location update, routing area update, GPRS attach, tracking area update, EPS attach and registration procedure. At the end of each registration procedure, the list of equivalent SNPNs associated with the selected PLMN subscription or the selected entry of the "list of subscriber data" is created, replaced or deleted. -/
abbrev equivalentsReplaced : Rule (IdleDeed [renewsEquivalents]) where
  sources := [⟨"23.122", "4.4.3.0"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is mobilityProcedureEnds
  demands x := x.done = true
  respected := { deed := renewsEquivalents, known := [mobilityProcedureEnds] }
  broken := { deed := renewsEquivalents, done := false, known := [mobilityProcedureEnds] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equivalentsReplaced.watch : Watch equivalentsReplaced where read := occasions [renewsEquivalents]

/-- The list of equivalent PLMNs is deleted by a phone attached for emergency bearer services or for access to RLOS after detach, and by one registered for emergency services after de-registration. -/
abbrev equivalentsDeletedAfterEmergency : Rule (IdleDeed [deletes Nas.equivalentPlmns]) where
  sources := [⟨"23.122", "4.4.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is detached ∧ (x.is emergencyBearer ∨ x.is rlosBearer)) ∨ (x.is deregisteredNow ∧ x.is emergencyRegistration)
  demands x := x.done = true
  respected := { deed := deletes Nas.equivalentPlmns, known := [detached, emergencyBearer] }
  broken := { deed := deletes Nas.equivalentPlmns, done := false, known := [detached, emergencyBearer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equivalentsDeletedAfterEmergency.watch : Watch equivalentsDeletedAfterEmergency where read := occasions [deletes Nas.equivalentPlmns]

/-- The stored list consists of the equivalent PLMNs downloaded by the network and the code of the registered PLMN that downloaded it. The stored list of equivalent SNPNs consists in the same way of those provided by the network and the registered SNPN that provided the list. -/
abbrev registeredIsEquivalent : Rule (IdleDeed [storesEquivalentsWithRegistered]) where
  sources := [⟨"23.122", "4.4.3.0"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is equivalentsDownloaded
  demands x := x.done = true
  respected := { deed := storesEquivalentsWithRegistered, known := [equivalentsDownloaded] }
  broken := { deed := storesEquivalentsWithRegistered, done := false, known := [equivalentsDownloaded] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredIsEquivalent.watch : Watch registeredIsEquivalent where read := occasions [storesEquivalentsWithRegistered]

/-- All PLMNs of the stored list, in all access technologies that they support, are regarded as equivalent to each other for PLMN selection, cell selection and reselection, and handover. So are the SNPNs of the list of the selected entry or PLMN subscription, for SNPN selection, cell selection and cell reselection. -/
abbrev equivalentsAreEquivalent : Rule (IdleDeed [treatsAsEquivalent]) where
  sources := [⟨"23.122", "4.4.3.0"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is bothInEquivalents
  demands x := x.done = true
  respected := { deed := treatsAsEquivalent, known := [bothInEquivalents] }
  broken := { deed := treatsAsEquivalent, done := false, known := [bothInEquivalents] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equivalentsAreEquivalent.watch : Watch equivalentsAreEquivalent where read := occasions [treatsAsEquivalent]

/-- When the phone reselects to a cell of a shared network that is suitable for several of its PLMNs, it chooses one of these PLMNs. If the cell is suitable for several SNPN identities, it selects one of these SNPNs. -/
abbrev onePlmnOfSharedCell : Rule (IdleDeed [choosesPlmnOfCell]) where
  sources := [⟨"23.122", "4.4.3.0"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is sharedCellReselected
  demands x := x.done = true
  respected := { deed := choosesPlmnOfCell, known := [sharedCellReselected] }
  broken := { deed := choosesPlmnOfCell, done := false, known := [sharedCellReselected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onePlmnOfSharedCell.watch : Watch onePlmnOfSharedCell where read := occasions [choosesPlmnOfCell]

/-- If the registered PLMN is among them, the phone does not choose a different one. The same holds for the registered SNPN. -/
abbrev registeredPlmnKept : Rule (IdleDeed [choosesOtherPlmnOfCell]) where
  sources := [⟨"23.122", "4.4.3.0"⟩, ⟨"23.122", "4.9.3.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is sharedCellReselected ∧ x.is registeredAmongThem
  demands x := x.done = false
  respected := { deed := choosesOtherPlmnOfCell, done := false, known := [sharedCellReselected, registeredAmongThem] }
  broken := { deed := choosesOtherPlmnOfCell, known := [sharedCellReselected, registeredAmongThem] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredPlmnKept.watch : Watch registeredPlmnKept where read := occasions [choosesOtherPlmnOfCell]

def preparationSecondScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.cause, mobilityProcedureEnds), (.deed, renewsEquivalents)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, emergencyBearer), (.cause, detached), (.deed, deletes Nas.equivalentPlmns)] ++
  story 8 "ue 3" [(.fact, isUe), (.cause, equivalentsDownloaded), (.deed, storesEquivalentsWithRegistered)] ++
  story 11 "ue 4" [(.fact, isUe), (.fact, bothInEquivalents), (.deed, treatsAsEquivalent)] ++
  story 14 "ue 5" [(.fact, isUe), (.cause, sharedCellReselected), (.deed, choosesPlmnOfCell)] ++
  story 17 "ue 6" [(.fact, isUe), (.fact, registeredAmongThem), (.cause, sharedCellReselected), (.omission, choosesOtherPlmnOfCell)]

def preparationSecondSubject : Subject where
  title := "23.122: equivalent PLMNs and shared cells"
  members := [⟨equivalentsReplaced.watch⟩, ⟨equivalentsDeletedAfterEmergency.watch⟩, ⟨registeredIsEquivalent.watch⟩, ⟨equivalentsAreEquivalent.watch⟩,
    ⟨onePlmnOfSharedCell.watch⟩, ⟨registeredPlmnKept.watch⟩]
  scenario := preparationSecondScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
