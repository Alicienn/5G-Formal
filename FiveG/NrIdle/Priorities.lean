import FiveG.NrIdle.Reading

/-! Which priorities the UE uses for reselection, and which cells are candidates (38.304 5.2.4.1, 5.2.4.4, 5.2.4.10, 5.2.4.11). -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Nas

/-! ## Where priorities come from -/

/-- The network may provide absolute priorities to the UE in system information or in the RRCRelease message. The third way, inheriting them from another RAT, is in `inheritsFromOtherRat`. -/
abbrev prioritiesMayBeGiven : Rule (IdleDeed [givesPrioritiesInSystemInformation, givesPrioritiesInRelease]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := givesPrioritiesInSystemInformation }
  broken := { deed := givesPrioritiesInRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prioritiesMayBeGiven.watch : Watch prioritiesMayBeGiven where read := occasions [givesPrioritiesInSystemInformation, givesPrioritiesInRelease]

/-- System information may list a frequency without a priority. -/
abbrev frequencyWithoutPriority : Rule (IdleDeed [listsWithoutPriority]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .may
  actors := ["NG-RAN node"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := listsWithoutPriority }
  broken := { deed := listsWithoutPriority, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def frequencyWithoutPriority.watch : Watch frequencyWithoutPriority where read := occasions [listsWithoutPriority]

/-- If dedicated signalling provides any cellReselectionPriority or nsag-CellReselectionPriority, the UE ignores those of system information. In Camped on Any Cell, those of system information count. -/
abbrev dedicatedOverridesBroadcast : Rule (IdleDeed [priorityFromSystemInformation]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is dedicatedGiven ∧ ¬ x.is campedOnAnyCell
  demands x := x.done = false
  respected := { deed := priorityFromSystemInformation, done := false, known := [dedicatedGiven] }
  broken := { deed := priorityFromSystemInformation, known := [dedicatedGiven] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dedicatedOverridesBroadcast.watch : Watch dedicatedOverridesBroadcast where read := occasions [priorityFromSystemInformation]

/-- When camped normally, a UE that supports slice-based cell reselection and has received the slices and NSAG information from NAS derives its reselection priorities as 5.2.4.11 says. -/
abbrev slicePrioritiesDerived : Rule (IdleDeed [slicePriorities]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is campedNormally ∧ x.is supportsSliceReselection ∧ x.is slicesReceived
  demands x := x.done = true
  respected := { deed := slicePriorities, known := [supportsSliceReselection, slicesReceived, campedNormally] }
  broken := { deed := slicePriorities, done := false, known := [supportsSliceReselection, slicesReceived, campedNormally] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slicePrioritiesDerived.watch : Watch slicePrioritiesDerived where read := occasions [slicePriorities]

/-- If system information provides od-sib1-CellReselectionPriority or od-sib1-CellReselectionSubPriority, a UE supporting OD-SIB1 applies them, and ignores cellReselectionPriority and cellReselectionSubPriority of the system information. -/
abbrev odSib1Priorities : Rule (IdleDeed [odPriorities, ordinaryPriorities]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is supportsOdSib1 ∧ x.is odPrioritiesInSystemInformation
  demands x := x.done = true ↔ (x.deed = odPriorities)
  respected := { deed := odPriorities, known := [supportsOdSib1, odPrioritiesInSystemInformation] }
  broken := { deed := ordinaryPriorities, known := [supportsOdSib1, odPrioritiesInSystemInformation] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1Priorities.watch : Watch odSib1Priorities where read := occasions [odPriorities, ordinaryPriorities]

/-- A UE supporting OD-SIB1 ignores intraFreqExcludedCellList if intraFreqOD-SIB1-ExcludedCellList is provided, and interFreqExcludedCellList if interFreqOD-SIB1-ExcludedCellList is. -/
abbrev odSib1Lists : Rule (IdleDeed [ordinaryIntraExcludedList, ordinaryInterExcludedList]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is supportsOdSib1 ∧ (((x.deed = ordinaryIntraExcludedList) ∧ x.is odIntraListGiven) ∨ ((x.deed = ordinaryInterExcludedList) ∧ x.is odInterListGiven))
  demands x := x.done = false
  respected := { deed := ordinaryIntraExcludedList, done := false, known := [supportsOdSib1, odIntraListGiven] }
  broken := { deed := ordinaryIntraExcludedList, known := [supportsOdSib1, odIntraListGiven] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def odSib1Lists.watch : Watch odSib1Lists where read := occasions [ordinaryIntraExcludedList, ordinaryInterExcludedList]

/-- In Camped on Any Cell, the UE only applies the priorities that the system information of the current cell provides. -/
abbrev onAnyCellOnlyBroadcast : Rule (IdleDeed [otherThanCurrentSystemInformation]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is campedOnAnyCell
  demands x := x.done = false
  respected := { deed := otherThanCurrentSystemInformation, done := false, known := [campedOnAnyCell] }
  broken := { deed := otherThanCurrentSystemInformation, known := [campedOnAnyCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onAnyCellOnlyBroadcast.watch : Watch onAnyCellOnlyBroadcast where read := occasions [otherThanCurrentSystemInformation]

/-- In Camped on Any Cell, the UE preserves the dedicated priorities and the deprioritisationReq received in RRCRelease, unless one of the occasions to delete them comes. -/
abbrev onAnyCellKeepsDedicated : Rule (IdleDeed [keepsDedicated, keepsDeprioritisation]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is campedOnAnyCell ∧ ¬ x.is networkSelectionAsked ∧ ((x.deed = keepsDeprioritisation) ∨ ¬ (x.is rrcStateChanges ∨ x.is t320Expires ∨ x.is releaseWithoutPriorities))
  demands x := x.done = true
  respected := { deed := keepsDedicated, known := [campedOnAnyCell] }
  broken := { deed := keepsDedicated, done := false, known := [campedOnAnyCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onAnyCellKeepsDedicated.watch : Watch onAnyCellKeepsDedicated where read := occasions [keepsDedicated, keepsDeprioritisation]

/-- The UE deletes the dedicated priorities when it enters a different RRC state, when T320 expires, when it receives an RRCRelease without cellReselectionPriorities, and when NAS requests a PLMN or SNPN selection. -/
abbrev dedicatedDeleted : Rule (IdleDeed [deletes dedicatedPriorities]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is rrcStateChanges ∨ x.is t320Expires ∨ x.is releaseWithoutPriorities ∨ x.is networkSelectionAsked
  demands x := x.done = true
  respected := { deed := deletes dedicatedPriorities, known := [rrcStateChanges] }
  broken := { deed := deletes dedicatedPriorities, done := false, known := [rrcStateChanges] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dedicatedDeleted.watch : Watch dedicatedDeleted where read := occasions [deletes dedicatedPriorities]

/-- The UE deletes the stored deprioritisation requests when a PLMN or SNPN selection is performed on request by NAS. -/
abbrev deprioritisationDeleted : Rule (IdleDeed [deletes deprioritisationRequests]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is networkSelectionAsked
  demands x := x.done = true
  respected := { deed := deletes deprioritisationRequests, known := [networkSelectionAsked] }
  broken := { deed := deletes deprioritisationRequests, done := false, known := [networkSelectionAsked] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deprioritisationDeleted.watch : Watch deprioritisationDeleted where read := occasions [deletes deprioritisationRequests]

/-- In RRC_IDLE, at inter-RAT cell selection or reselection, the UE inherits the dedicated priorities and the remaining validity time T320, if configured. -/
abbrev inheritsFromOtherRat : Rule (IdleDeed [inheritsPriorities, inheritsT320]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is rrcIdle ∧ x.is ratReselected ∧ x.is dedicatedGiven ∧ ((x.deed = inheritsPriorities) ∨ x.is t320Configured)
  demands x := x.done = true
  respected := { deed := inheritsPriorities, known := [ratReselected, dedicatedGiven, rrcIdle] }
  broken := { deed := inheritsPriorities, done := false, known := [ratReselected, dedicatedGiven, rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inheritsFromOtherRat.watch : Watch inheritsFromOtherRat where read := occasions [inheritsPriorities, inheritsT320]

/-- The UE performs cell reselection evaluation only for frequencies that are given in system information and for which it has a priority. -/
abbrev evaluatesOnlyListedFrequencies : Rule (IdleDeed [evaluatesFrequency]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.is inSystemInformation ∧ x.is hasPriorityForIt
  respected := { deed := evaluatesFrequency, known := [inSystemInformation, hasPriorityForIt] }
  broken := { deed := evaluatesFrequency }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def evaluatesOnlyListedFrequencies.watch : Watch evaluatesOnlyListedFrequencies where read := occasions [evaluatesFrequency]

/-! ## Highest and lowest priority -/

/-- The UE considers as the lowest priority: when camped normally with dedicated priorities only for other frequencies, the current one; while T325 runs, the current and stored frequencies, or all of NR, as deprioritisationReq says. -/
abbrev mustBeLowest : Rule (IdleDeed [considersFrequency lowest]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is campedNormally ∧ x.is dedicatedOnlyForOthers ∧ x.is currentFrequency) ∨ (x.is t325Runs ∧ (x.is deprioritisedFrequency ∨ x.is deprioritisedNr))
  demands x := x.done = true
  respected := { deed := considersFrequency lowest, known := [t325Runs, deprioritisedFrequency] }
  broken := { deed := considersFrequency lowest, done := false, known := [t325Runs, deprioritisedFrequency] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mustBeLowest.watch : Watch mustBeLowest where read := occasions [considersFrequency lowest]

/-- An HSDN capable UE always considers HSDN cells to be the highest priority in High-mobility state, and the lowest priority otherwise. -/
abbrev hsdnCells : Rule (IdleDeed [hsdnHighest, hsdnLowest]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is hsdnCapable
  demands x := x.done = true ↔ (((x.deed = hsdnHighest) ∧ x.is highMobilityState) ∨ ((x.deed = hsdnLowest) ∧ ¬ x.is highMobilityState))
  respected := { deed := hsdnLowest, known := [hsdnCapable] }
  broken := { deed := hsdnHighest, known := [hsdnCapable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hsdnCells.watch : Watch hsdnCells where read := occasions [hsdnHighest, hsdnLowest]

/-- The UE may consider as the highest priority a frequency: for an Aerial UE, with uav-PrioritizedFrequency, and within its altitude range if there is one; that provides the configuration for all of NR sidelink and V2X sidelink communication that the UE is configured to perform; that provides the configuration for ranging/sidelink positioning, if the UE is configured for it; whose best cell is a mobile-IAB cell, for a UE on a vehicle with such a cell; on which alone it can receive its MBS broadcast service, during the session, if SIB20 is scheduled in the reselected cell and SIB21 or the USD point to this frequency. -/
abbrev mayBeHighest : Rule (IdleDeed [considersFrequency highest]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := (x.is aerialUe ∧ x.is uavPrioritized ∧ (¬ x.is uavAltitudeRange ∨ x.is withinUavAltitude)) ∨ (x.is configuredForNrSidelink ∧ x.is configuredForV2x ∧ x.is providesNrSidelink ∧ x.is providesV2x) ∨ (x.is configuredForNrSidelink ∧ ¬ x.is configuredForV2x ∧ x.is providesNrSidelink) ∨ (x.is configuredForV2x ∧ ¬ x.is configuredForNrSidelink ∧ x.is providesV2x) ∨ (x.is configuredForRanging ∧ x.is providesRanging) ∨ (x.is vehicleUe ∧ x.is bestCellIsMobileIab) ∨ (x.is mbsProvidedThere ∧ x.is mbsOnlyThere ∧ x.is wantsMbs ∧ x.is duringMbsSession ∧ x.is sib20Scheduled ∧ (x.is mbsBroadcastCapable ∨ (x.is mbsIsaCapable ∧ x.is onNtnCellWithIsa ∧ x.is withinIsa)) ∧ (x.is fsaiInSib21AndUsd ∨ (x.is frequencyInUsd ∧ (x.is noSib21 ∨ x.is sib21WithoutMapping))))
  demands x := x.done = true
  respected := { deed := considersFrequency highest, known := [aerialUe, uavPrioritized] }
  broken := { deed := considersFrequency highest, done := false, known := [aerialUe, uavPrioritized] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayBeHighest.watch : Watch mayBeHighest where read := occasions [considersFrequency highest]

/-- The UE may consider as the lowest priority: during the MBS broadcast session, a frequency at which it cannot receive its MBS broadcast service, if SIB20 is scheduled in the cell on the MBS frequency and SIB21 or the USD point to this frequency, for an MBS ISA capable UE on an NTN cell that provides the ISAs when it is outside them; with shared spectrum channel access, a frequency whose best and second best cells are both unsuitable for one of the four reasons of 5.2.4.4. -/
abbrev mayBeLowest : Rule (IdleDeed [considersFrequency lowest]) where
  sources := [⟨"38.304", "5.2.4.1"⟩, ⟨"38.304", "5.2.4.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := (x.is mbsNotReceivableThere ∧ x.is wantsMbs ∧ x.is duringMbsSession ∧ x.is sib20OnMbsFrequency ∧ (x.is mbsBroadcastCapable ∨ (x.is mbsIsaCapable ∧ x.is onNtnCellWithIsa ∧ ¬ x.is withinIsa)) ∧ (x.is fsaiInSib21AndUsd ∨ (x.is frequencyInUsd ∧ (x.is noSib21 ∨ x.is sib21WithoutMapping)))) ∨ (x.is sharedSpectrum ∧ x.is bestNotCandidate ∧ x.is secondAlsoUnsuitable)
  demands x := x.done = true
  respected := { deed := considersFrequency lowest, known := [sharedSpectrum, bestNotCandidate, secondAlsoUnsuitable] }
  broken := { deed := considersFrequency lowest, done := false, known := [sharedSpectrum, bestNotCandidate, secondAlsoUnsuitable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayBeLowest.watch : Watch mayBeLowest where read := occasions [considersFrequency lowest]

/-- The UE identifies a mobile-IAB cell by mobileIAB-Cell in SIB1. -/
abbrev mobileIabIsIdentified : Rule (IdleDeed [identifiesMobileIab]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.is mobileIabInSib1
  respected := { deed := identifiesMobileIab, known := [mobileIabInSib1] }
  broken := { deed := identifiesMobileIab }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobileIabIsIdentified.watch : Watch mobileIabIsIdentified where read := occasions [identifiesMobileIab]

/-- A UE on a vehicle with a mobile-IAB cell may narrow its search for mobile-IAB cells by mobileIAB-CellList, if it is broadcast in SIB4. -/
abbrev mayNarrowToMobileIab : Rule (IdleDeed [narrowsToMobileIabList]) where
  sources := [⟨"38.304", "5.2.4.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is vehicleUe ∧ x.is mobileIabListBroadcast
  demands x := x.done = true
  respected := { deed := narrowsToMobileIabList, known := [vehicleUe, mobileIabListBroadcast] }
  broken := { deed := narrowsToMobileIabList, done := false, known := [vehicleUe, mobileIabListBroadcast] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayNarrowToMobileIab.watch : Watch mayNarrowToMobileIab where read := occasions [narrowsToMobileIabList]

/-! ## Candidates -/

/-- The UE does not consider as candidates for reselection: exclude-listed cells; cells outside the allow-list, if there is one; for a UE supporting OD-SIB1, cells of the OD-SIB1 excluded list, which replaces the ordinary excluded list; for an NCR-MT, cells outside the allowed list of OAM, which replaces the exclude-list and the allow-list, and cells in the forbidden list of OAM; cells to be excluded because of a barred cell. -/
abbrev notCandidates : Rule (IdleDeed [considersCandidate]) where
  sources := [⟨"38.304", "5.2.4.1"⟩, ⟨"38.304", "5.2.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is excludeListed ∧ ¬ (x.is ncrMt ∧ x.is oamAllowedList) ∧ ¬ (x.is supportsOdSib1 ∧ ((x.is aboutIntraFrequency ∧ x.is odIntraListGiven) ∨ (x.is aboutInterFrequency ∧ x.is odInterListGiven)))) ∨ (x.is allowListConfigured ∧ ¬ x.is allowListed ∧ ¬ (x.is ncrMt ∧ x.is oamAllowedList)) ∨ (x.is supportsOdSib1 ∧ x.is odExcluded) ∨ (x.is ncrMt ∧ ((x.is oamAllowedList ∧ ¬ x.is oamAllowed) ∨ x.is oamForbidden)) ∨ x.is excludedAsBarred
  demands x := x.done = false
  respected := { deed := considersCandidate, done := false, known := [excludeListed] }
  broken := { deed := considersCandidate, known := [excludeListed] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notCandidates.watch : Watch notCandidates where read := occasions [considersCandidate]

/-- While the exclusion of a cell, or of its frequency, for a reason of 5.2.4.4 or 5.3.1 still runs, the UE does not consider this cell as a candidate, and so does not reselect to it. Reselecting to a cell counts as considering it (`implied`). -/
abbrev excludedCellsStayOut : Rule (IdleDeed [considersCandidate]) where
  sources := [⟨"38.304", "5.2.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is excludedForNow
  demands x := x.done = false
  respected := { deed := considersCandidate, done := false, known := [excludedForNow] }
  broken := { deed := considersCandidate, known := [excludedForNow] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludedCellsStayOut.watch : Watch excludedCellsStayOut where read := occasions [considersCandidate]

/-- For the highest ranked cell, and the best cell according to the absolute priority criteria, the UE checks whether the access is restricted as 5.3.1 says. -/
abbrev checksAccessOfBestCell : Rule (IdleDeed [checksAccessRestriction]) where
  sources := [⟨"38.304", "5.2.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is bestCellFound
  demands x := x.done = true
  respected := { deed := checksAccessRestriction, known := [bestCellFound] }
  broken := { deed := checksAccessRestriction, done := false, known := [bestCellFound] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksAccessOfBestCell.watch : Watch checksAccessOfBestCell where read := occasions [checksAccessRestriction]

/-- The exclusion of barred cells and of others with them is removed when the highest ranked cell changes; any limitation, when the UE enters the state Any Cell Selection; the limitations on a frequency, when the UE is redirected to it under NR control while the timer runs. -/
abbrev limitationsRemoved : Rule (IdleDeed [removesBestCellLimitation, removesAllLimitations, removesFrequencyLimitation]) where
  sources := [⟨"38.304", "5.2.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ((x.deed = removesBestCellLimitation) ∧ x.is bestCellChanges) ∨ ((x.deed = removesAllLimitations) ∧ x.is inAnyCellSelection) ∨ ((x.deed = removesFrequencyLimitation) ∧ x.is redirected)
  demands x := x.done = true
  respected := { deed := removesBestCellLimitation, known := [bestCellChanges] }
  broken := { deed := removesBestCellLimitation, done := false, known := [bestCellChanges] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitationsRemoved.watch : Watch limitationsRemoved where read := occasions [removesBestCellLimitation, removesAllLimitations, removesFrequencyLimitation]

/-- When the highest ranked or best cell is found not suitable for one of the reasons of 5.2.4.4, the UE no longer considers it as a candidate, nor the other cells that go with this reason. Which cells, and for how long, is in `excludesUnsuitableCells`. -/
abbrev excludesUnsuitableBestCell : Rule (IdleDeed [excludesBestCell]) where
  sources := [⟨"38.304", "5.2.4.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is bestCellUnsuitable
  demands x := x.done = true
  respected := { deed := excludesBestCell, known := [bestCellUnsuitable] }
  broken := { deed := excludesBestCell, done := false, known := [bestCellUnsuitable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludesUnsuitableBestCell.watch : Watch excludesUnsuitableBestCell where read := occasions [excludesBestCell]

/-- A UE may use an autonomous search function to detect CAG cells on serving and non-serving frequencies. -/
abbrev maySearchCags : Rule (IdleDeed [autonomousCagSearch]) where
  sources := [⟨"38.304", "5.2.4.10"⟩]
  strength := .may
  actors := ["UE"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := autonomousCagSearch }
  broken := { deed := autonomousCagSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySearchCags.watch : Watch maySearchCags where read := occasions [autonomousCagSearch]

/-- The UE only follows the result of an autonomous CAG search if it also fulfils the existing cell reselection criteria based on dedicated frequency priorities. -/
abbrev cagSearchWithinCriteria : Rule (IdleDeed [followsCagResult]) where
  sources := [⟨"38.304", "5.2.4.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.is cagResultFulfilsCriteria
  respected := { deed := followsCagResult, known := [cagResultFulfilsCriteria] }
  broken := { deed := followsCagResult }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cagSearchWithinCriteria.watch : Watch cagSearchWithinCriteria where read := occasions [followsCagResult]

/-! ## Slices -/

/-- In slice-based cell reselection, when the highest ranked or best cell fulfils the reselection criteria but does not support the NSAG, the UE derives the priority of the frequency anew: from the other NSAGs that this cell supports, or, if there are none, as if the frequency supported no NSAG of NAS. -/
abbrev rederivesPriority : Rule (IdleDeed [rederivesFromCell, rederivesWithoutNsag]) where
  sources := [⟨"38.304", "5.2.4.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is sliceCellWithoutNsag ∧ (((x.deed = rederivesFromCell) ∧ x.is cellSupportsOtherNsag) ∨ ((x.deed = rederivesWithoutNsag) ∧ ¬ x.is cellSupportsOtherNsag))
  demands x := x.done = true
  respected := { deed := rederivesWithoutNsag, known := [sliceCellWithoutNsag] }
  broken := { deed := rederivesWithoutNsag, done := false, known := [sliceCellWithoutNsag] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rederivesPriority.watch : Watch rederivesPriority where read := occasions [rederivesFromCell, rederivesWithoutNsag]

/-- The re-derived priority is no longer used once NAS has given new network slices or NSAG information. -/
abbrev rederivedUntilNews : Rule (IdleDeed [rederivedPriorityInUse]) where
  sources := [⟨"38.304", "5.2.4.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is newSliceInformation
  demands x := x.done = false
  respected := { deed := rederivedPriorityInUse, done := false, known := [newSliceInformation] }
  broken := { deed := rederivedPriorityInUse, known := [newSliceInformation] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rederivedUntilNews.watch : Watch rederivedUntilNews where read := occasions [rederivedPriorityInUse]

/-- The UE ensures that the cell reselection criteria are fulfilled with the newly derived priorities. -/
abbrev criteriaCheckedAgain : Rule (IdleDeed [reselectionCheckedAgain]) where
  sources := [⟨"38.304", "5.2.4.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is priorityRederived
  demands x := x.done = true
  respected := { deed := reselectionCheckedAgain, known := [priorityRederived] }
  broken := { deed := reselectionCheckedAgain, done := false, known := [priorityRederived] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def criteriaCheckedAgain.watch : Watch criteriaCheckedAgain where read := occasions [reselectionCheckedAgain]

/-- One UE for each rule above, in the same order: an occasion for the rule, and what the UE makes of it. -/
def prioritiesScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.deed, givesPrioritiesInSystemInformation)] ++
  story 3 "ue 2" [(.fact, isUe), (.deed, listsWithoutPriority)] ++
  story 5 "ue 3" [(.fact, isUe), (.fact, dedicatedGiven), (.omission, priorityFromSystemInformation)] ++
  story 8 "ue 4" [(.fact, isUe), (.fact, supportsSliceReselection), (.fact, slicesReceived), (.fact, campedNormally), (.deed, slicePriorities)] ++
  story 13 "ue 5" [(.fact, isUe), (.fact, supportsOdSib1), (.fact, odPrioritiesInSystemInformation), (.deed, odPriorities)] ++
  story 17 "ue 6" [(.fact, isUe), (.fact, supportsOdSib1), (.fact, odIntraListGiven), (.omission, ordinaryIntraExcludedList)] ++
  story 21 "ue 7" [(.fact, isUe), (.fact, campedOnAnyCell), (.omission, otherThanCurrentSystemInformation)] ++
  story 24 "ue 8" [(.fact, isUe), (.fact, campedOnAnyCell), (.deed, keepsDedicated)] ++
  story 27 "ue 9" [(.fact, isUe), (.cause, rrcStateChanges), (.deed, deletes dedicatedPriorities)] ++
  story 30 "ue 10" [(.fact, isUe), (.cause, networkSelectionAsked), (.deed, deletes deprioritisationRequests)] ++
  story 33 "ue 11" [(.fact, isUe), (.fact, dedicatedGiven), (.fact, rrcIdle), (.cause, ratReselected), (.deed, inheritsPriorities)] ++
  story 38 "ue 12" [(.fact, isUe), (.fact, inSystemInformation), (.fact, hasPriorityForIt), (.deed, evaluatesFrequency)] ++
  story 42 "ue 13" [(.fact, isUe), (.fact, t325Runs), (.fact, deprioritisedFrequency), (.deed, considersFrequency lowest)] ++
  story 46 "ue 14" [(.fact, isUe), (.fact, hsdnCapable), (.deed, hsdnLowest)] ++
  story 49 "ue 15" [(.fact, isUe), (.fact, aerialUe), (.fact, uavPrioritized), (.deed, considersFrequency highest)] ++
  story 53 "ue 16" [(.fact, isUe), (.fact, sharedSpectrum), (.fact, bestNotCandidate), (.fact, secondAlsoUnsuitable), (.deed, considersFrequency lowest)] ++
  story 58 "ue 17" [(.fact, isUe), (.fact, mobileIabInSib1), (.deed, identifiesMobileIab)] ++
  story 90 "ue 18" [(.fact, isUe), (.fact, vehicleUe), (.fact, mobileIabListBroadcast), (.deed, narrowsToMobileIabList)] ++
  story 64 "ue 19" [(.fact, isUe), (.fact, excludeListed), (.omission, considersCandidate)] ++
  story 67 "ue 20" [(.fact, isUe), (.cause, bestCellFound), (.deed, checksAccessRestriction)] ++
  story 70 "ue 21" [(.fact, isUe), (.cause, bestCellChanges), (.deed, removesBestCellLimitation)] ++
  story 73 "ue 22" [(.fact, isUe), (.deed, autonomousCagSearch)] ++
  story 75 "ue 23" [(.fact, isUe), (.fact, cagResultFulfilsCriteria), (.deed, followsCagResult)] ++
  story 78 "ue 24" [(.fact, isUe), (.fact, sliceCellWithoutNsag), (.deed, rederivesWithoutNsag)] ++
  story 81 "ue 25" [(.fact, isUe), (.fact, newSliceInformation), (.omission, rederivedPriorityInUse)] ++
  story 84 "ue 26" [(.fact, isUe), (.fact, priorityRederived), (.deed, reselectionCheckedAgain)] ++
  story 94 "ue 27" [(.fact, isUe), (.cause, bestCellUnsuitable), (.deed, excludesBestCell)] ++
  story 98 "ue 28" [(.fact, isUe), (.fact, excludedForNow), (.omission, considersCandidate)]

def prioritiesSubject : Subject where
  title := "38.304: reselection priorities and candidates"
  members := [⟨prioritiesMayBeGiven.watch⟩, ⟨frequencyWithoutPriority.watch⟩, ⟨dedicatedOverridesBroadcast.watch⟩, ⟨slicePrioritiesDerived.watch⟩,
    ⟨odSib1Priorities.watch⟩, ⟨odSib1Lists.watch⟩, ⟨onAnyCellOnlyBroadcast.watch⟩, ⟨onAnyCellKeepsDedicated.watch⟩,
    ⟨dedicatedDeleted.watch⟩, ⟨deprioritisationDeleted.watch⟩, ⟨inheritsFromOtherRat.watch⟩, ⟨evaluatesOnlyListedFrequencies.watch⟩,
    ⟨mustBeLowest.watch⟩, ⟨hsdnCells.watch⟩, ⟨mayBeHighest.watch⟩, ⟨mayBeLowest.watch⟩,
    ⟨mobileIabIsIdentified.watch⟩, ⟨mayNarrowToMobileIab.watch⟩, ⟨notCandidates.watch⟩, ⟨checksAccessOfBestCell.watch⟩,
    ⟨limitationsRemoved.watch⟩, ⟨excludesUnsuitableBestCell.watch⟩, ⟨maySearchCags.watch⟩, ⟨cagSearchWithinCriteria.watch⟩, ⟨rederivesPriority.watch⟩,
    ⟨rederivedUntilNews.watch⟩, ⟨criteriaCheckedAgain.watch⟩, ⟨excludedCellsStayOut.watch⟩]
  scenario := prioritiesScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
