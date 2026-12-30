import FiveG.NetworkSelection.Events

/-! What accompanies the choice of a PLMN in automatic mode: where the phone searches, and what it does when it finds nothing (23.122 3.1, 4.4.3.1.1, 4.4.3.2.1). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## Search in automatic mode -/

/-- For a PLMN of the User Controlled or Operator Controlled selector, the phone should limit its search to the access technologies associated with the PLMN in this list. -/
abbrev listedTechnologiesOnly : Rule (IdleDeed [otherTechnologiesSearch]) where
  sources := [⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.4.3.2.1"⟩]
  strength := .should
  actors := ["MS", "UE"]
  applies x := x.is inSelectorSteps ∧ x.is selectorsWithTechnology
  demands x := x.done = false
  respected := { deed := otherTechnologiesSearch, done := false, known := [inSelectorSteps, selectorsWithTechnology] }
  broken := { deed := otherTechnologiesSearch, known := [inSelectorSteps, selectorsWithTechnology] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listedTechnologiesOnly.watch : Watch listedTechnologiesOnly where read := occasions [otherTechnologiesSearch]

/-- With a SIM without access technology information storage, the phone uses the "PLMN Selector" data file instead of the two selectors. -/
abbrev oldSelectorUsed : Rule (IdleDeed [uses plmnSelectorFile]) where
  sources := [⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.4.3.2.1"⟩, ⟨"23.122", "4.4.3.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is inSelectorSteps ∨ x.is presentingPlmns) ∧ ¬ x.is selectorsWithTechnology
  demands x := x.done = true
  respected := { deed := uses plmnSelectorFile, known := [inSelectorSteps] }
  broken := { deed := uses plmnSelectorFile, done := false, known := [inSelectorSteps] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldSelectorUsed.watch : Watch oldSelectorUsed where read := occasions [uses plmnSelectorFile]

/-- The phone searches for all access technologies of which it is capable: for the HPLMN or EHPLMN; for each PLMN of the "PLMN Selector" with a SIM without access technology information storage; and before deciding which PLMN to select, for the PLMNs that are in neither selector and for those offering disaster roaming. The technologies that requirements a) and b) exclude are left aside. -/
abbrev allTechnologiesSearched : Rule (IdleDeed [allTechnologiesSearch]) where
  sources := [⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.4.3.2.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inHomeStep ∨ x.is inOtherSteps ∨ (x.is inSelectorSteps ∧ ¬ x.is selectorsWithTechnology)
  demands x := x.done = true
  respected := { deed := allTechnologiesSearch, known := [inHomeStep] }
  broken := { deed := allTechnologiesSearch, done := false, known := [inHomeStep] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allTechnologiesSearched.watch : Watch allTechnologiesSearched where read := occasions [allTechnologiesSearch]

/-- A packet only phone that supports GSM COMPACT, using a SIM without access technology information storage, assumes GSM COMPACT to be the lowest priority access technology, for the HPLMN and for the PLMNs of the "PLMN Selector". -/
abbrev compactIsLast : Rule (IdleDeed [ranksCompactLowest]) where
  sources := [⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.4.3.2.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is packetOnlyPhone ∧ x.is supportsCompact ∧ ¬ x.is selectorsWithTechnology ∧ (x.is inHomeStep ∨ x.is inSelectorSteps)
  demands x := x.done = true
  respected := { deed := ranksCompactLowest, known := [packetOnlyPhone, supportsCompact, inHomeStep] }
  broken := { deed := ranksCompactLowest, done := false, known := [packetOnlyPhone, supportsCompact, inHomeStep] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def compactIsLast.watch : Watch compactIsLast where read := occasions [ranksCompactLowest]

/-- The "HPLMN Selector with Access Technology" on the SIM may be used to optimise the search for the HPLMN or EHPLMN. -/
abbrev hplmnSelectorOptimises : Rule (IdleDeed [optimisesWithHplmnSelector]) where
  sources := [⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.4.3.2.1"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is inHomeStep
  demands x := x.done = true
  respected := { deed := optimisesWithHplmnSelector, known := [inHomeStep] }
  broken := { deed := optimisesWithHplmnSelector, done := false, known := [inHomeStep] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hplmnSelectorOptimises.watch : Watch hplmnSelectorOptimises where read := occasions [optimisesWithHplmnSelector]

/-- The user may ask at any time; when the user asks, the phone initiates reselection and registration onto an available PLMN, by the procedure of its mode. The same holds for an available SNPN. -/
abbrev reselectionAtAnyTime : Rule (IdleDeed [startsUserReselection]) where
  sources := [⟨"23.122", "4.4.3.2.0"⟩, ⟨"23.122", "4.9.3.2.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is reselectionAsked
  demands x := x.done = true
  respected := { deed := startsUserReselection, known := [reselectionAsked] }
  broken := { deed := startsUserReselection, done := false, known := [reselectionAsked] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reselectionAtAnyTime.watch : Watch reselectionAtAnyTime where read := occasions [startsUserReselection]

/-- When the user of a phone in automatic network selection mode asks for reselection, the phone follows the user reselection procedure of 4.4.3.2.1. -/
abbrev userReselectionFollowed : Rule (IdleDeed [begins userReselection]) where
  sources := [⟨"23.122", "4.4.3.2.0"⟩, ⟨"23.122", "4.4.3.2.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is reselectionAsked ∧ x.is automaticMode ∧ ¬ x.is snpnMode
  demands x := x.done = true
  respected := { deed := begins userReselection, known := [reselectionAsked, automaticMode] }
  broken := { deed := begins userReselection, done := false, known := [reselectionAsked, automaticMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def userReselectionFollowed.watch : Watch userReselectionFollowed where read := occasions [begins userReselection]

/-- The list of equivalent PLMNs is not applied to the user reselection in automatic mode. Nor is the list of equivalent SNPNs in automatic SNPN selection mode. -/
abbrev equivalentsNotForUser : Rule (IdleDeed [appliesEquivalents]) where
  sources := [⟨"23.122", "4.4.3.2.1"⟩, ⟨"23.122", "4.9.3.2.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inUserReselection ∧ x.is automaticMode
  demands x := x.done = false
  respected := { deed := appliesEquivalents, done := false, known := [inUserReselection, automaticMode] }
  broken := { deed := appliesEquivalents, known := [inUserReselection, automaticMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equivalentsNotForUser.watch : Watch equivalentsNotForUser where read := occasions [appliesEquivalents]

def automaticScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, inSelectorSteps), (.fact, selectorsWithTechnology), (.omission, otherTechnologiesSearch)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, inSelectorSteps), (.deed, uses plmnSelectorFile)] ++
  story 8 "ue 3" [(.fact, isUe), (.fact, inHomeStep), (.deed, allTechnologiesSearch)] ++
  story 11 "ue 4" [(.fact, isUe), (.fact, packetOnlyPhone), (.fact, supportsCompact), (.fact, inHomeStep), (.deed, ranksCompactLowest)] ++
  story 16 "ue 5" [(.fact, isUe), (.fact, inHomeStep), (.deed, optimisesWithHplmnSelector)] ++
  story 19 "ue 6" [(.fact, isUe), (.cause, reselectionAsked), (.deed, startsUserReselection)] ++
  story 22 "ue 7" [(.fact, isUe), (.fact, inUserReselection), (.fact, automaticMode), (.omission, appliesEquivalents)] ++
  story 26 "ue 8" [(.fact, isUe), (.fact, automaticMode), (.cause, reselectionAsked), (.deed, begins userReselection)]

def automaticSubject : Subject where
  title := "23.122: search in automatic mode"
  members := [⟨listedTechnologiesOnly.watch⟩, ⟨oldSelectorUsed.watch⟩, ⟨allTechnologiesSearched.watch⟩, ⟨compactIsLast.watch⟩,
    ⟨hplmnSelectorOptimises.watch⟩, ⟨reselectionAtAnyTime.watch⟩, ⟨equivalentsNotForUser.watch⟩, ⟨userReselectionFollowed.watch⟩]
  scenario := automaticScenario
  together := Or.inr (by decide +kernel)

/-! ## No registration in automatic mode -/

/-- If no candidate has a signal equal to or greater than the threshold of its access technology, the phone stops applying signal level enhanced network selection and repeats the network selection procedure. -/
abbrev senseStops : Rule (IdleDeed [stopsSense, repeatsSelection]) where
  sources := [⟨"23.122", "4.4.3.1.1"⟩, ⟨"23.122", "4.4.3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is senseApplicable ∧ x.is noneStrongEnough
  demands x := x.done = true
  respected := { deed := stopsSense, known := [noneStrongEnough, senseApplicable] }
  broken := { deed := stopsSense, done := false, known := [noneStrongEnough, senseApplicable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def senseStops.watch : Watch senseStops where read := occasions [stopsSense, repeatsSelection]

/-- If registration cannot be achieved because no PLMNs are available and allowable, and the phone does not support access to RLOS, or no PLMN offering it has been found, or none may be accessed according to the RLOS allowed MCC list, the phone indicates "no service" to the user and waits until a new PLMN is available. -/
abbrev noServiceIndicated : Rule (IdleDeed [indicatesNoService, waitsForPlmn]) where
  sources := [⟨"23.122", "4.4.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is nothingAvailable ∧ (¬ x.is supportsRlos ∨ ¬ x.is allowedRlosFound)
  demands x := x.done = true
  respected := { deed := indicatesNoService, known := [nothingAvailable] }
  broken := { deed := indicatesNoService, done := false, known := [nothingAvailable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServiceIndicated.watch : Watch noServiceIndicated where read := occasions [indicatesNoService, waitsForPlmn]

/-- If there were available and allowable PLMNs, but a location registration failure, or an entry in one of the lists of forbidden areas, in the "CAG information list", or in a list of PLMNs not allowed to operate at the present location, prevented registration on them, the phone selects the first such PLMN again and enters a limited service state. So it does for the forbidden PLMNs in NG-RAN that offer disaster roaming, when registration failed because disaster roaming for the determined PLMN is not allowed. -/
abbrev firstPlmnAgain : Rule (IdleDeed [firstPlmnSelection, entersLimitedService]) where
  sources := [⟨"23.122", "4.4.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is allAttemptsFail ∧ (x.is allowablePlmnTried ∨ x.is disasterRoamingRefused)
  demands x := x.done = true
  respected := { deed := firstPlmnSelection, known := [allAttemptsFail, allowablePlmnTried] }
  broken := { deed := firstPlmnSelection, done := false, known := [allAttemptsFail, allowablePlmnTried] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstPlmnAgain.watch : Watch firstPlmnAgain where read := occasions [firstPlmnSelection, entersLimitedService]

/-- When the phone selects a PLMN for access to RLOS, it indicates the selected PLMN. -/
abbrev rlosPlmnIndicated : Rule (IdleDeed [indicatesRlosPlmn]) where
  sources := [⟨"23.122", "4.4.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is rlosPlmnSelected
  demands x := x.done = true
  respected := { deed := indicatesRlosPlmn, known := [rlosPlmnSelected] }
  broken := { deed := indicatesRlosPlmn, done := false, known := [rlosPlmnSelected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rlosPlmnIndicated.watch : Watch rlosPlmnIndicated where read := occasions [indicatesRlosPlmn]

def automaticSecondScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, senseApplicable), (.cause, noneStrongEnough), (.deed, stopsSense)] ++
  story 5 "ue 2" [(.fact, isUe), (.cause, nothingAvailable), (.deed, indicatesNoService)] ++
  story 8 "ue 3" [(.fact, isUe), (.fact, allowablePlmnTried), (.cause, allAttemptsFail), (.deed, firstPlmnSelection)] ++
  story 12 "ue 4" [(.fact, isUe), (.cause, rlosPlmnSelected), (.deed, indicatesRlosPlmn)]

def automaticSecondSubject : Subject where
  title := "23.122: no registration in automatic mode"
  members := [⟨senseStops.watch⟩, ⟨noServiceIndicated.watch⟩, ⟨firstPlmnAgain.watch⟩, ⟨rlosPlmnIndicated.watch⟩]
  scenario := automaticSecondScenario
  together := Or.inr (by decide +kernel)

/-! ## Lists and disaster roaming -/

/-- The lists that a phone passes over, and that it cleans, for disaster roaming: in NG-RAN, and in E-UTRAN. -/
def disasterListsNgran : List String := [restrictedTechnologies, ta5Roaming, ta5Regional]
def disasterListsEutran : List String := [restrictedTechnologies, taRoaming, taRegional, eutranNotAllowed]
def allDisasterLists : List String := [restrictedTechnologies, ta5Roaming, ta5Regional, taRoaming, taRegional, eutranNotAllowed]

/-- To select, for disaster roaming, an allowable PLMN one of whose cells broadcasts the disaster related indication for it, or a list that includes the UE determined PLMN with disaster condition, the phone disregards the presence of the combination in the access technology restrictions and of the tracking areas of these cells in the lists of forbidden tracking areas for roaming and for regional provision of service: those of 5GS for NG-RAN if MINT is enabled, the others for E-UTRAN if MINT-EPS is enabled. For E-UTRAN, it also disregards the "PLMNs with E-UTRAN not allowed". -/
abbrev listsDisregarded : Rule (IdleDeed (allDisasterLists.map disregards)) where
  sources := [⟨"23.122", "4.4.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is allowableOffersDisaster ∧ ((x.is onNgranCandidate ∧ x.is supportsMint ∧ x.is disasterRoamingEnabled ∧ x.deed ∈ disasterListsNgran.map disregards) ∨ (x.is onEutranCandidate ∧ x.is supportsMintEps ∧ x.is epsDisasterRoamingEnabled ∧ x.deed ∈ disasterListsEutran.map disregards))
  demands x := x.done = true
  respected := { deed := disregards restrictedTechnologies, known := [allowableOffersDisaster, onNgranCandidate, supportsMint, disasterRoamingEnabled] }
  broken := { deed := disregards restrictedTechnologies, done := false, known := [allowableOffersDisaster, onNgranCandidate, supportsMint, disasterRoamingEnabled] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsDisregarded.watch : Watch listsDisregarded where read := occasions (allDisasterLists.map disregards)

/-- When a combination of an allowable PLMN is selected for disaster roaming services, the phone removes it from the access technology restrictions, and removes the tracking areas of such cells from the lists of forbidden tracking areas for roaming and for regional provision of service, those of 5GS for NG-RAN, the others for E-UTRAN, as far as they are there. For E-UTRAN, it also removes the PLMN from the "PLMNs with E-UTRAN not allowed". -/
abbrev listsCleaned : Rule (IdleDeed (allDisasterLists.map removesFrom)) where
  sources := [⟨"23.122", "4.4.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is selectedForDisaster ∧ x.is allowableOffersDisaster ∧ x.is presentInList ∧ ((x.is onNgranCandidate ∧ x.deed ∈ disasterListsNgran.map removesFrom) ∨ (x.is onEutranCandidate ∧ x.deed ∈ disasterListsEutran.map removesFrom))
  demands x := x.done = true
  respected := { deed := removesFrom restrictedTechnologies, known := [selectedForDisaster, allowableOffersDisaster, onNgranCandidate, presentInList] }
  broken := { deed := removesFrom restrictedTechnologies, done := false, known := [selectedForDisaster, allowableOffersDisaster, onNgranCandidate, presentInList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listsCleaned.watch : Watch listsCleaned where read := occasions (allDisasterLists.map removesFrom)

def automaticThirdScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, allowableOffersDisaster), (.fact, onNgranCandidate), (.fact, supportsMint), (.fact, disasterRoamingEnabled), (.deed, disregards restrictedTechnologies)] ++
  story 7 "ue 2" [(.fact, isUe), (.fact, allowableOffersDisaster), (.fact, onNgranCandidate), (.fact, presentInList), (.cause, selectedForDisaster), (.deed, removesFrom restrictedTechnologies)]

def automaticThirdSubject : Subject where
  title := "23.122: lists and disaster roaming"
  members := [⟨listsDisregarded.watch⟩, ⟨listsCleaned.watch⟩]
  scenario := automaticThirdScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
