import FiveG.NrIdle.Reading

/-! What the UE does when it selects a cell, camps on it and leaves connected mode, as far as no number is needed (38.304 5.2.1, 5.2.3, 5.2.5 to 5.2.8). -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Nas

/-! ## Selection -/

/-- Once the UE has found a suitable cell, it selects it. -/
abbrev foundCellIsSelected : Rule (IdleDeed [selectsFoundCell]) where
  sources := [⟨"38.304", "5.2.3.1"⟩, ⟨"38.304", "5.2.1"⟩, ⟨"38.304", "4.1"⟩, ⟨"38.304", "4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is suitableCellFound
  demands x := x.done = true
  respected := { deed := selectsFoundCell, known := [suitableCellFound] }
  broken := { deed := selectsFoundCell, done := false, known := [suitableCellFound] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def foundCellIsSelected.watch : Watch foundCellIsSelected where read := occasions [selectsFoundCell]

/-- Cell selection by leveraging stored information requires stored information of frequencies. -/
abbrev storedSelectionNeedsInformation : Rule (IdleDeed [storedSelectionStart]) where
  sources := [⟨"38.304", "5.2.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.is hasStoredInformation
  respected := { deed := storedSelectionStart, known := [hasStoredInformation] }
  broken := { deed := storedSelectionStart }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedSelectionNeedsInformation.watch : Watch storedSelectionNeedsInformation where read := occasions [storedSelectionStart]

/-- During the periodic search for a higher priority PLMN, the UE may check the S criteria of a cell with parameter values stored from a different cell of this PLMN. -/
abbrev mayCheckWithStoredValues : Rule (IdleDeed [checksWithStoredValues]) where
  sources := [⟨"38.304", "5.2.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is periodicSearch ∧ x.is storedFromSamePlmn
  demands x := x.done = true
  respected := { deed := checksWithStoredValues, known := [storedFromSamePlmn, periodicSearch] }
  broken := { deed := checksWithStoredValues, done := false, known := [storedFromSamePlmn, periodicSearch] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayCheckWithStoredValues.watch : Watch mayCheckWithStoredValues where read := occasions [checksWithStoredValues]

/-- The NCR-MT in RRC_INACTIVE indicates to NCR-Fwd to cease forwarding when it selects or reselects a cell other than the last serving cell on which it received side control configuration, and when it detects no suitable cell. -/
abbrev ncrStopsForwarding : Rule (IdleDeed [ceaseForwarding]) where
  sources := [⟨"38.304", "5.2.1"⟩]
  strength := .must
  actors := ["NCR-MT"]
  applies x := x.is ncrMt ∧ x.is inactive ∧ (x.is otherCellSelected ∨ x.is noSuitableCellDetected)
  demands x := x.done = true
  respected := { deed := ceaseForwarding, known := [otherCellSelected, ncrMt, inactive] }
  broken := { deed := ceaseForwarding, done := false, known := [otherCellSelected, ncrMt, inactive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ncrStopsForwarding.watch : Watch ncrStopsForwarding where read := occasions [ceaseForwarding]

/-- NAS is informed if the cell selection or reselection changes the received system information that is relevant for NAS. -/
abbrev nasIsInformedOfChanges : Rule (IdleDeed [informsNasOfSystemInformation]) where
  sources := [⟨"38.304", "5.2.1"⟩, ⟨"38.304", "6.1"⟩]
  strength := .must
  actors := ["AS"]
  applies x := x.is nasInformationChanged
  demands x := x.done = true
  respected := { deed := informsNasOfSystemInformation, known := [nasInformationChanged] }
  broken := { deed := informsNasOfSystemInformation, done := false, known := [nasInformationChanged] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasIsInformedOfChanges.watch : Watch nasIsInformedOfChanges where read := occasions [informsNasOfSystemInformation]

/-! ## Camped -/

/-- When camped on a cell, the UE regularly searches for a better cell according to the cell reselection criteria. -/
abbrev searchesBetterCellWhenCamped : Rule (IdleDeed [searchesBetterCell]) where
  sources := [⟨"38.304", "5.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is campedNormally ∨ x.is campedOnAnyCell
  demands x := x.done = true
  respected := { deed := searchesBetterCell, known := [campedNormally] }
  broken := { deed := searchesBetterCell, done := false, known := [campedNormally] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchesBetterCellWhenCamped.watch : Watch searchesBetterCellWhenCamped where read := occasions [searchesBetterCell]

/-- For normal service, the UE monitors the control channels of the suitable cell on which it camps, so that it can receive system information, registration area information and other AS and NAS information, and, if registered, receive paging and notification messages and initiate the transfer to Connected mode. -/
abbrev servedOnSuitableCell : Rule (IdleDeed [monitorsControlChannels, receivesSystemInformation, receivesAreaInformation, receivesOtherInformation, receivesPaging, transfersToConnected]) where
  sources := [⟨"38.304", "5.2.1"⟩, ⟨"38.304", "4.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is campedNormally ∧ (¬ (x.deed ∈ [receivesPaging, transfersToConnected]) ∨ x.is (registered .gpp))
  demands x := x.done = true
  respected := { deed := monitorsControlChannels, known := [campedNormally] }
  broken := { deed := monitorsControlChannels, done := false, known := [campedNormally] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servedOnSuitableCell.watch : Watch servedOnSuitableCell where read := occasions [monitorsControlChannels, receivesSystemInformation, receivesAreaInformation, receivesOtherInformation, receivesPaging, transfersToConnected]

/-- When camped normally, the UE monitors the paging channel. When camped normally or on any cell, it monitors Short Messages and relevant System Information, performs the necessary measurements, and executes the cell reselection evaluation process on internal triggers and when the information used for it on the BCCH has been modified; when camped normally, also when the network slices or the NSAG information received from NAS changes. -/
abbrev tasksWhenCamped : Rule (IdleDeed [monitorsPaging, monitorsShortMessages, monitorsSystemInformation, measuresForReselection, evaluatesReselection]) where
  sources := [⟨"38.304", "5.2.5"⟩, ⟨"38.304", "5.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is campedNormally ∨ (x.is campedOnAnyCell ∧ ¬ (x.deed = monitorsPaging))) ∧ (¬ (x.deed = evaluatesReselection) ∨ x.is internalTrigger ∨ x.is bcchModified ∨ (x.is campedNormally ∧ x.is sliceInformationChanges))
  demands x := x.done = true
  respected := { deed := monitorsPaging, known := [campedNormally] }
  broken := { deed := monitorsPaging, done := false, known := [campedNormally] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tasksWhenCamped.watch : Watch tasksWhenCamped where read := occasions [monitorsPaging, monitorsShortMessages, monitorsSystemInformation, measuresForReselection, evaluatesReselection]

/-- The state Camped on Any Cell is only applicable in RRC_IDLE. -/
abbrev anyCellOnlyWhenIdle : Rule (IdleDeed [entersCellState campedOnAnyCellState]) where
  sources := [⟨"38.304", "5.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.is rrcIdle
  respected := { deed := entersCellState campedOnAnyCellState, known := [rrcIdle] }
  broken := { deed := entersCellState campedOnAnyCellState }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anyCellOnlyWhenIdle.watch : Watch anyCellOnlyWhenIdle where read := occasions [entersCellState campedOnAnyCellState]

/-- When camped on any cell, the UE regularly attempts to find a suitable cell, trying all frequencies of all RATs that it supports. -/
abbrev seeksSuitableCellFromAnyCell : Rule (IdleDeed [regularlySeeksSuitable]) where
  sources := [⟨"38.304", "5.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is campedOnAnyCell
  demands x := x.done = true
  respected := { deed := regularlySeeksSuitable, known := [campedOnAnyCell] }
  broken := { deed := regularlySeeksSuitable, done := false, known := [campedOnAnyCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seeksSuitableCellFromAnyCell.watch : Watch seeksSuitableCellFromAnyCell where read := occasions [regularlySeeksSuitable]

/-- When camped on any cell, a UE that supports voice services, finds no suitable cell, and whose current cell does not support IMS emergency calls, performs cell selection or reselection to an acceptable cell that supports them: outside SNPN access mode, in any supported RAT and regardless of the priorities in system information; in SNPN access mode, a cell of any available SNPN, if the current cell supports them for no SNPN. -/
abbrev seeksCellForEmergencyCalls : Rule (IdleDeed [selectsEmergencyCell, selectsEmergencySnpnCell]) where
  sources := [⟨"38.304", "5.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is campedOnAnyCell ∧ x.is supportsVoice ∧ ¬ x.is suitableAvailable ∧ (((x.deed = selectsEmergencyCell) ∧ ¬ x.is snpnMode ∧ ¬ x.is imsEmergencySupported) ∨ ((x.deed = selectsEmergencySnpnCell) ∧ x.is snpnMode ∧ ¬ x.is imsEmergencyForSnpn))
  demands x := x.done = true
  respected := { deed := selectsEmergencyCell, known := [supportsVoice, campedOnAnyCell] }
  broken := { deed := selectsEmergencyCell, done := false, known := [supportsVoice, campedOnAnyCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seeksCellForEmergencyCalls.watch : Watch seeksCellForEmergencyCalls where read := occasions [selectsEmergencyCell, selectsEmergencySnpnCell]

/-! ## Any cell selection -/

/-- In the state Any Cell Selection, the UE performs a cell selection process to find a suitable cell. If a complete scan finds none, it attempts to find an acceptable cell: outside SNPN access mode, of any PLMN, trying all RATs that it supports and searching first for a high-quality cell; in SNPN access mode, of any SNPN. -/
abbrev seeksInAnyCellSelection : Rule (IdleDeed [seeksSuitableInAnyCell, continuesAcceptableAnyPlmn, triesAllRats, highQualityFirst, continuesAcceptableAnySnpn]) where
  sources := [⟨"38.304", "5.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is inAnyCellSelection ∧ ((x.deed = seeksSuitableInAnyCell) ∨ (x.is scanCompleteWithoutSuitable ∧ ((¬ x.is snpnMode ∧ (x.deed ∈ [continuesAcceptableAnyPlmn, triesAllRats, highQualityFirst])) ∨ (x.is snpnMode ∧ (x.deed = continuesAcceptableAnySnpn)))))
  demands x := x.done = true
  respected := { deed := seeksSuitableInAnyCell, known := [inAnyCellSelection] }
  broken := { deed := seeksSuitableInAnyCell, done := false, known := [inAnyCellSelection] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seeksInAnyCellSelection.watch : Watch seeksInAnyCellSelection where read := occasions [seeksSuitableInAnyCell, continuesAcceptableAnyPlmn, triesAllRats, highQualityFirst, continuesAcceptableAnySnpn]

/-! ## Return from connected mode -/

/-- On an RRCRelease that moves the UE to RRC_IDLE or RRC_INACTIVE, it attempts to camp on a suitable cell according to redirectedCarrierInfo, or, without this field, to select a suitable cell on an NR carrier. If this finds none, it performs cell selection using stored information. -/
abbrev cellAfterRelease : Rule (IdleDeed [seeksSuitableOnRedirected, seeksSuitableOnNr, selectsWithStoredInformation]) where
  sources := [⟨"38.304", "5.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is releaseFromNormal ∧ (((x.deed = seeksSuitableOnRedirected) ∧ x.is redirectInRelease) ∨ ((x.deed = seeksSuitableOnNr) ∧ ¬ x.is redirectInRelease) ∨ ((x.deed = selectsWithStoredInformation) ∧ x.is noCellAsReleased))
  demands x := x.done = true
  respected := { deed := seeksSuitableOnNr, known := [releaseFromNormal] }
  broken := { deed := seeksSuitableOnNr, done := false, known := [releaseFromNormal] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellAfterRelease.watch : Watch cellAfterRelease where read := occasions [seeksSuitableOnRedirected, seeksSuitableOnNr, selectsWithStoredInformation]

/-- When the UE returns to RRC_IDLE after it moved to RRC_CONNECTED from Camped on Any Cell, it attempts to camp on an acceptable cell according to redirectedCarrierInfo, or, without this field, to select an acceptable cell on an NR frequency. If this finds none, it continues to search in state Any Cell Selection for an acceptable cell of any PLMN, or in SNPN access mode of any SNPN. -/
abbrev cellAfterReleaseFromAnyCell : Rule (IdleDeed [seeksAcceptableOnRedirected, seeksAcceptableOnNr, continuesAcceptableAnyPlmn, continuesAcceptableAnySnpn]) where
  sources := [⟨"38.304", "5.2.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is releaseFromAnyCell ∧ (((x.deed = seeksAcceptableOnRedirected) ∧ x.is redirectInRelease) ∨ ((x.deed = seeksAcceptableOnNr) ∧ ¬ x.is redirectInRelease) ∨ (x.is noCellAsReleased ∧ (((x.deed = continuesAcceptableAnyPlmn) ∧ ¬ x.is snpnMode) ∨ ((x.deed = continuesAcceptableAnySnpn) ∧ x.is snpnMode))))
  demands x := x.done = true
  respected := { deed := seeksAcceptableOnNr, known := [releaseFromAnyCell] }
  broken := { deed := seeksAcceptableOnNr, done := false, known := [releaseFromAnyCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellAfterReleaseFromAnyCell.watch : Watch cellAfterReleaseFromAnyCell where read := occasions [seeksAcceptableOnRedirected, seeksAcceptableOnNr, continuesAcceptableAnyPlmn, continuesAcceptableAnySnpn]

/-- If the UE finds no cell according to redirectedCarrierInfo, it may camp on any suitable cell of the indicated RAT, or, after Camped on Any Cell, on any acceptable cell of it. -/
abbrev mayCampOnIndicatedRat : Rule (IdleDeed [campsOnSuitableOfRat, campsOnAcceptableOfRat]) where
  sources := [⟨"38.304", "5.2.6"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is redirectInRelease ∧ x.is noCellOnRedirected ∧ (((x.deed = campsOnSuitableOfRat) ∧ x.is releaseFromNormal) ∨ ((x.deed = campsOnAcceptableOfRat) ∧ x.is releaseFromAnyCell))
  demands x := x.done = true
  respected := { deed := campsOnSuitableOfRat, known := [releaseFromNormal, redirectInRelease, noCellOnRedirected] }
  broken := { deed := campsOnSuitableOfRat, done := false, known := [releaseFromNormal, redirectInRelease, noCellOnRedirected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayCampOnIndicatedRat.watch : Watch mayCampOnIndicatedRat where read := occasions [campsOnSuitableOfRat, campsOnAcceptableOfRat]

/-! ## Barred cells -/

/-- The UE is not permitted to select or reselect a cell that is barred or to be treated so, not even for emergency calls. A cell that the UE has to treat as acceptable because of the barring exemption for emergency calls is not meant. -/
abbrev barredCellNotSelected : Rule (IdleDeed [selectsBarredCell]) where
  sources := [⟨"38.304", "5.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is barredCellMet
  demands x := x.done = false
  respected := { deed := selectsBarredCell, done := false, known := [barredCellMet] }
  broken := { deed := selectsBarredCell, known := [barredCellMet] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barredCellNotSelected.watch : Watch barredCellNotSelected where read := occasions [selectsBarredCell]

/-- When a cell is barred or to be treated so, the UE selects another cell. -/
abbrev anotherCellInstead : Rule (IdleDeed [selectsAnotherCell]) where
  sources := [⟨"38.304", "5.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is barredCellMet
  demands x := x.done = true
  respected := { deed := selectsAnotherCell, known := [barredCellMet] }
  broken := { deed := selectsAnotherCell, done := false, known := [barredCellMet] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anotherCellInstead.watch : Watch anotherCellInstead where read := occasions [selectsAnotherCell]

/-- The cell selected instead of a barred one may be of another RAT. -/
abbrev otherRatInstead : Rule (IdleDeed [selectsOtherRat]) where
  sources := [⟨"38.304", "5.3.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is barredCellMet
  demands x := x.done = true
  respected := { deed := selectsOtherRat, known := [barredCellMet] }
  broken := { deed := selectsOtherRat, done := false, known := [barredCellMet] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherRatInstead.watch : Watch otherRatInstead where read := occasions [selectsOtherRat]

/-- A RedCap, eRedCap or 2Rx XR UE acquires SIB1 of the barred cell, unless this cell is barred because its MIB could not be acquired. -/
abbrev sib1OfBarredCell : Rule (IdleDeed [acquiresSib1]) where
  sources := [⟨"38.304", "5.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is barredCellMet ∧ ¬ x.is mibUnavailable ∧ (x.is redCapUe ∨ x.is eRedCapUe ∨ x.is twoRxXrUe)
  demands x := x.done = true
  respected := { deed := acquiresSib1, known := [barredCellMet, redCapUe] }
  broken := { deed := acquiresSib1, done := false, known := [barredCellMet, redCapUe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sib1OfBarredCell.watch : Watch sib1OfBarredCell where read := occasions [acquiresSib1]

/-- A UE supporting OD-SIB1, barred in a cell for lack of an available SIB1 request configuration, considers it no longer barred once it has acquired this configuration. -/
abbrev noLongerBarredOnceAcquired : Rule (IdleDeed [considersNoLongerBarred]) where
  sources := [⟨"38.304", "5.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is supportsOdSib1 ∧ x.is sib1ConfigurationAcquired
  demands x := x.done = true
  respected := { deed := considersNoLongerBarred, known := [sib1ConfigurationAcquired, supportsOdSib1] }
  broken := { deed := considersNoLongerBarred, done := false, known := [sib1ConfigurationAcquired, supportsOdSib1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noLongerBarredOnceAcquired.watch : Watch noLongerBarredOnceAcquired where read := occasions [considersNoLongerBarred]

/-- One UE for each rule above, in the same order: an occasion for the rule, and what the UE makes of it. -/
def campingScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.cause, suitableCellFound), (.deed, selectsFoundCell)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, hasStoredInformation), (.deed, storedSelectionStart)] ++
  story 7 "ue 3" [(.fact, isUe), (.fact, storedFromSamePlmn), (.fact, periodicSearch), (.deed, checksWithStoredValues)] ++
  story 11 "ue 4" [(.fact, isUe), (.fact, ncrMt), (.fact, inactive), (.cause, otherCellSelected), (.deed, ceaseForwarding)] ++
  story 16 "ue 5" [(.fact, isUe), (.cause, nasInformationChanged), (.deed, informsNasOfSystemInformation)] ++
  story 19 "ue 6" [(.fact, isUe), (.fact, campedNormally), (.deed, searchesBetterCell)] ++
  story 22 "ue 7" [(.fact, isUe), (.fact, campedNormally), (.deed, monitorsControlChannels)] ++
  story 25 "ue 8" [(.fact, isUe), (.fact, campedNormally), (.deed, monitorsPaging)] ++
  story 28 "ue 9" [(.fact, isUe), (.fact, rrcIdle), (.deed, entersCellState campedOnAnyCellState)] ++
  story 31 "ue 10" [(.fact, isUe), (.fact, campedOnAnyCell), (.deed, regularlySeeksSuitable)] ++
  story 34 "ue 11" [(.fact, isUe), (.fact, supportsVoice), (.fact, campedOnAnyCell), (.deed, selectsEmergencyCell)] ++
  story 38 "ue 12" [(.fact, isUe), (.fact, inAnyCellSelection), (.deed, seeksSuitableInAnyCell)] ++
  story 41 "ue 13" [(.fact, isUe), (.cause, releaseFromNormal), (.deed, seeksSuitableOnNr)] ++
  story 44 "ue 14" [(.fact, isUe), (.cause, releaseFromAnyCell), (.deed, seeksAcceptableOnNr)] ++
  story 47 "ue 15" [(.fact, isUe), (.fact, redirectInRelease), (.fact, noCellOnRedirected), (.cause, releaseFromNormal), (.deed, campsOnSuitableOfRat)] ++
  story 52 "ue 16" [(.fact, isUe), (.cause, barredCellMet), (.omission, selectsBarredCell)] ++
  story 55 "ue 17" [(.fact, isUe), (.cause, barredCellMet), (.deed, selectsAnotherCell)] ++
  story 58 "ue 18" [(.fact, isUe), (.cause, barredCellMet), (.deed, selectsOtherRat)] ++
  story 61 "ue 19" [(.fact, isUe), (.fact, redCapUe), (.cause, barredCellMet), (.deed, acquiresSib1)] ++
  story 65 "ue 20" [(.fact, isUe), (.fact, supportsOdSib1), (.cause, sib1ConfigurationAcquired), (.deed, considersNoLongerBarred)]

def campingSubject : Subject where
  title := "38.304: selection of a cell, camping and release"
  members := [⟨foundCellIsSelected.watch⟩, ⟨storedSelectionNeedsInformation.watch⟩, ⟨mayCheckWithStoredValues.watch⟩, ⟨ncrStopsForwarding.watch⟩,
    ⟨nasIsInformedOfChanges.watch⟩, ⟨searchesBetterCellWhenCamped.watch⟩, ⟨servedOnSuitableCell.watch⟩, ⟨tasksWhenCamped.watch⟩,
    ⟨anyCellOnlyWhenIdle.watch⟩, ⟨seeksSuitableCellFromAnyCell.watch⟩, ⟨seeksCellForEmergencyCalls.watch⟩, ⟨seeksInAnyCellSelection.watch⟩,
    ⟨cellAfterRelease.watch⟩, ⟨cellAfterReleaseFromAnyCell.watch⟩, ⟨mayCampOnIndicatedRat.watch⟩, ⟨barredCellNotSelected.watch⟩,
    ⟨anotherCellInstead.watch⟩, ⟨otherRatInstead.watch⟩, ⟨sib1OfBarredCell.watch⟩, ⟨noLongerBarredOnceAcquired.watch⟩]
  scenario := campingScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
