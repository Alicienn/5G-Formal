import FiveG.NrIdle.Reading

/-! Sidelink operation: when it is allowed, with which configuration, in which coverage, and which cell (38.304 8.1, 8.2). None of the rules of 8.2 looks at the RRC state: they apply in RRC_IDLE, RRC_INACTIVE and RRC_CONNECTED, and to sidelink relay operations too. -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Nas
open FiveG.Gtpu (unpack)

/-! ## What the UE may do, and with which configuration (8.1) -/

/-- The UE may transmit or receive NR sidelink communication and discovery if it fulfils the conditions of 38.331 5.8.2, V2X sidelink communication if it fulfils those of 36.331 5.10.1d, and SL-PRS for ranging/sidelink positioning if it fulfils those of 38.331. A U2N Remote, U2N Relay, U2U Remote or U2U Relay UE may transmit NR sidelink relay discovery if it fulfils those of 38.331. -/
abbrev sidelinkUnderConditions : Rule (IdleDeed [nrSidelinkCommunication, nrSidelinkDiscovery, v2xSidelinkCommunication, rangingPositioning, relayDiscovery]) where
  sources := [⟨"38.304", "8.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is meetsSidelinkConditions ∧ (x.deed ≠ relayDiscovery ∨ (x.is u2nRemoteUe ∨ x.is u2nRelayUe ∨ x.is u2uRemoteUe ∨ x.is u2uRelayUe))
  demands x := x.done = true
  respected := { deed := nrSidelinkCommunication, known := [meetsSidelinkConditions] }
  broken := { deed := nrSidelinkCommunication, done := false, known := [meetsSidelinkConditions] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkUnderConditions.watch : Watch sidelinkUnderConditions where read := occasions [nrSidelinkCommunication, nrSidelinkDiscovery, v2xSidelinkCommunication, rangingPositioning, relayDiscovery]

/-- The UE does this only if it fulfils these conditions, and transmits NR sidelink relay discovery only if it is one of these four UEs. -/
abbrev sidelinkOnlyThen : Rule (IdleDeed [nrSidelinkCommunication, nrSidelinkDiscovery, v2xSidelinkCommunication, rangingPositioning, relayDiscovery]) where
  sources := [⟨"38.304", "8.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true
  demands x := x.is meetsSidelinkConditions ∧ (x.deed ≠ relayDiscovery ∨ (x.is u2nRemoteUe ∨ x.is u2nRelayUe ∨ x.is u2uRemoteUe ∨ x.is u2uRelayUe))
  respected := { deed := relayDiscovery, known := [meetsSidelinkConditions, u2nRelayUe] }
  broken := { deed := relayDiscovery, known := [u2nRelayUe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sidelinkOnlyThen.watch : Watch sidelinkOnlyThen where read := occasions [nrSidelinkCommunication, nrSidelinkDiscovery, v2xSidelinkCommunication, rangingPositioning, relayDiscovery]

/-- The UE takes the configuration for a sidelink operation from a source, or does not. `known`: the facts that hold; `inSidelinkCoverage` is about the operation in question.
From: 38.304 8.1 -/
structure ConfigurationTaken where
  operation : String
  source : String
  known : List Act := []
  done : Bool := true
deriving DecidableEq
def ConfigurationTaken.is (x : ConfigurationTaken) (a : Act) : Bool := x.known.contains a
def configurationsTaken (es : List Event) : List (Nat × ConfigurationTaken) := observe (fun s => if s.judged? "takes the sidelink configuration" then [⟨s.act.name, s.act.value, s.before.known, s.saying == .deed⟩] else []) es
/-- In-coverage in RRC_IDLE or RRC_INACTIVE. -/
def ConfigurationTaken.idleInCoverage (x : ConfigurationTaken) : Bool := x.is inSidelinkCoverage && (x.is rrcIdle || x.is inactive)
/-- The UE must not use SL-PreconfigurationNR for NR sidelink communication/discovery. -/
def ConfigurationTaken.preconfigurationForbidden (x : ConfigurationTaken) : Bool := x.is cellProvidesNrSidelink || x.is cellProvidesInterCarrier || (x.is l2RemoteUe && x.is sib12FromRelay)
/-- The text gives this source for this operation, in the coverage of the UE. -/
def ConfigurationTaken.given (x : ConfigurationTaken) : Bool :=
  let out := !x.is inSidelinkCoverage
  if x.operation = nrOperation then
    (x.source == fromSib12 && x.is inSidelinkCoverage) || (x.source == fromPreconfiguration && out && !x.preconfigurationForbidden) || (x.source == fromInterCarrierSib12 && out && x.is cellProvidesInterCarrier) || (x.source == fromRelaySib12 && out && x.is sib12FromRelay)
  else if x.operation = v2xOperation then x.source == fromV2xSib && x.is inSidelinkCoverage
  else if x.operation = slDrxOperation ∨ x.operation = iucOperation then
    (x.source == fromSib12 && (x.idleInCoverage || (out && x.is frequencyInSib12))) || (x.source == fromPreconfiguration && out && !x.is frequencyInSib12)
  else if x.operation = rangingOperation then ((x.source == fromSib12 || x.source == fromSib23) && x.idleInCoverage) || (x.source == fromPreconfiguration && out)
  else false

/-- The UE may perform NR sidelink communication/discovery according to SIB12 when in-coverage; when out-of-coverage, according to SL-PreconfigurationNR, to SIB12 of the cell on the frequency which provides inter-carrier NR sidelink configuration, or to SIB12 received from the connected L2 U2N Relay UE. It may perform V2X sidelink communication according to SIB13/SIB14 of the cell on an NR frequency when in-coverage. For inter-UE coordination, and, if SIB12 is available, for the SL DRX of broadcast and groupcast, it may take the configuration from SIB12 when in-coverage in RRC_IDLE or RRC_INACTIVE, or when out-of-coverage on a frequency included in sl-FreqInfoList/sl-FreqInfoListSizeExt in SIB12; from SL-PreconfigurationNR when out-of-coverage on a frequency not included there. For ranging/sidelink positioning, from SIB12 or SIB23 when in-coverage in RRC_IDLE or RRC_INACTIVE, from SL-PreconfigurationNR when out-of-coverage. -/
abbrev configurationSources : Rule ConfigurationTaken where
  sources := [⟨"38.304", "8.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.given = true ∧ (x.operation ≠ slDrxOperation ∨ x.is sib12Available)
  demands x := x.done = true
  respected := { operation := rangingOperation, source := fromSib23, known := [inSidelinkCoverage, rrcIdle] }
  broken := { operation := rangingOperation, source := fromSib23, known := [inSidelinkCoverage, rrcIdle], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configurationSources.watch : Watch configurationSources where read := configurationsTaken

/-- SL-PreconfigurationNR is only for a UE that is out-of-coverage, and for SL DRX and inter-UE coordination on a frequency that is not included in SIB12. In RRC_IDLE and RRC_INACTIVE, SIB12 and SIB23 are for these operations only used in the cases that the text gives. Nothing is said here of SIB12 of a cell with inter-carrier configuration, or from the relay, for a UE that is in-coverage, nor of V2X for one that is out-of-coverage. When a cell or a relay excludes SL-PreconfigurationNR is the next rule. -/
abbrev noOtherConfiguration : Rule ConfigurationTaken where
  sources := [⟨"38.304", "8.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ ¬ (x.operation = nrOperation ∧ x.preconfigurationForbidden = true ∧ x.source = fromPreconfiguration) ∧ x.operation ∈ [nrOperation, slDrxOperation, iucOperation, rangingOperation] ∧ (x.source = fromPreconfiguration ∨ (x.source ∈ [fromSib12, fromSib23] ∧ (x.is rrcIdle ∨ x.is inactive)))
  demands x := x.given = true
  respected := { operation := iucOperation, source := fromPreconfiguration }
  broken := { operation := iucOperation, source := fromPreconfiguration, known := [frequencyInSib12] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherConfiguration.watch : Watch noOtherConfiguration where read := configurationsTaken

/-- The UE does not perform NR sidelink communication/discovery according to SL-PreconfigurationNR if it detects a cell that provides NR sidelink configuration or inter-carrier NR sidelink configuration for the frequency of interest, or if it is an L2 U2N Remote UE that has received SIB12 from the connected L2 U2N Relay UE. -/
abbrev noPreconfigurationWithCell : Rule ConfigurationTaken where
  sources := [⟨"38.304", "8.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.operation = nrOperation ∧ x.source = fromPreconfiguration ∧ x.preconfigurationForbidden = true
  demands x := x.done = false
  respected := { operation := nrOperation, source := fromPreconfiguration, known := [cellProvidesInterCarrier], done := false }
  broken := { operation := nrOperation, source := fromPreconfiguration, known := [l2RemoteUe, sib12FromRelay] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPreconfigurationWithCell.watch : Watch noPreconfigurationWithCell where read := configurationsTaken

/-! ## Coverage and cells (8.2) -/

/-- A UE interested to perform NR sidelink communication/discovery and ranging/sidelink positioning, or V2X sidelink communication, on a non-serving frequency may perform measurements on that frequency, or on those which can provide the inter-carrier configuration for it, as 38.133 says: for cell selection and reselection, or for V2X for cell selection and intra-frequency reselection. -/
abbrev mayMeasureElsewhere : Rule (IdleDeed [measuresNrSidelink, measuresNrInterCarrier, measuresV2x, measuresV2xInterCarrier]) where
  sources := [⟨"38.304", "8.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := (x.deed ∈ [measuresNrSidelink, measuresNrInterCarrier] ∧ x.is wantsNrElsewhere) ∨ (x.deed ∈ [measuresV2x, measuresV2xInterCarrier] ∧ x.is wantsV2xElsewhere)
  demands x := x.done = true
  respected := { deed := measuresNrSidelink, known := [wantsNrElsewhere] }
  broken := { deed := measuresNrSidelink, done := false, known := [wantsNrElsewhere] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayMeasureElsewhere.watch : Watch mayMeasureElsewhere where read := occasions [measuresNrSidelink, measuresNrInterCarrier, measuresV2x, measuresV2xInterCarrier]

/-- The UE considers its coverage for sidelink operations on a frequency. `cells`: what enters Srxlev and Squal of each cell that it detects there, with the parameters of this cell itself, as 8.2.1 wants.
From: 38.304 8.2 -/
structure CoverageTaken where
  operations : String
  cells : List SelectionLevels
  inCoverage : Bool
deriving DecidableEq
/-- The cells of this frequency that the UE has measured. -/
def Phone.detectedOn (p : Phone) (frequency : Nat) : List SelectionLevels := (p.cells.toList.filter (·.2.frequency == frequency)).filterMap fun (_, c) => (p.level c.id).bind fun l => p.levelsWith c c l.rsrp l.rsrq

/-- The UE considers itself to be in-coverage on the frequency on which it is configured to perform these operations if it detects at least one cell there that fulfils the S criterion, and out-of-coverage if it cannot detect any: for NR sidelink communication/discovery and ranging/sidelink positioning, and for V2X sidelink communication. -/
abbrev coverageBySCriterion : Rule CoverageTaken where
  sources := [⟨"38.304", "8.2"⟩, ⟨"38.304", "8.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.operations ∈ [nrOrRanging, v2xOperation]
  demands x := x.inCoverage = x.cells.any (·.criterionS)
  respected := { operations := nrOrRanging, cells := [{ rsrp := -9000, rsrq := -1000, qRxLevMin := -12000 }], inCoverage := true }
  broken := { operations := v2xOperation, cells := [{ rsrp := -12500, rsrq := -1000, qRxLevMin := -12000 }], inCoverage := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def coverageBySCriterion.watch : Watch coverageBySCriterion where read := observe fun s => if s.deed? "considers its sidelink coverage" then [⟨s.act.name, s.before.detectedOn (unpack s.act.about), s.act.value == "in-coverage"⟩] else []

/-- A UE that has selected a cell on a non-serving frequency performs an additional reselection process to select a better cell for sidelink operation as 8.2.1 says: for V2X sidelink communication, an intra-frequency one on that frequency; for NR sidelink communication/discovery; for ranging/sidelink positioning. -/
abbrev reselectsForSidelink : Rule (IdleDeed [reselectsForV2x, reselectsForNr, reselectsForRanging]) where
  sources := [⟨"38.304", "8.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.deed = reselectsForV2x ∧ x.is v2xCellSelected) ∨ (x.deed = reselectsForNr ∧ x.is nrCellSelected) ∨ (x.deed = reselectsForRanging ∧ x.is rangingCellSelected)
  demands x := x.done = true
  respected := { deed := reselectsForV2x, known := [v2xCellSelected] }
  broken := { deed := reselectsForV2x, done := false, known := [v2xCellSelected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reselectsForSidelink.watch : Watch reselectsForSidelink where read := occasions [reselectsForV2x, reselectsForNr, reselectsForRanging]

/-- For a cell selection or reselection triggered for sidelink on a non-serving frequency, the UE evaluates a criterion for the cell `concerned` with the parameters broadcast by the cell `source`.
From: 38.304 8.2.1 -/
structure SidelinkEvaluation where
  criterion : String
  concerned : Nat
  source : Nat
deriving DecidableEq

/-- When it evaluates the S criterion, the R criterion or the inter-frequency cell reselection criterion for a cell selection or reselection triggered for sidelink on a non-serving frequency, the UE uses the parameters broadcast by the concerned cell, that is the selected cell for the sidelink operation. -/
abbrev parametersOfConcernedCell : Rule SidelinkEvaluation where
  sources := [⟨"38.304", "8.2.1"⟩, ⟨"38.304", "8.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.criterion ∈ [sCriterion, rCriterion, interFrequencyCriterion]
  demands x := x.source = x.concerned
  respected := ⟨rCriterion, 2, 2⟩
  broken := ⟨sCriterion, 2, 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def parametersOfConcernedCell.watch : Watch parametersOfConcernedCell where read := observe fun s => if s.deed? "evaluates for sidelink" then (match (unpack s.act.about : List Nat) with | [c, b] => [⟨s.act.name, c, b⟩] | _ => []) else []

/-- One UE for each situation that puts a rule above at work, in the order of the rules. -/
def sidelinkScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, meetsSidelinkConditions), (.deed, nrSidelinkCommunication)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, meetsSidelinkConditions), (.fact, u2nRelayUe), (.deed, relayDiscovery)] ++
  story 8 "ue 3" [(.fact, isUe), (.fact, inSidelinkCoverage), (.fact, rrcIdle), (.deed, takesConfiguration rangingOperation fromSib23)] ++
  story 12 "ue 4" [(.fact, isUe), (.fact, cellProvidesInterCarrier), (.omission, takesConfiguration nrOperation fromPreconfiguration)] ++
  story 15 "ue 5" [(.fact, isUe), (.fact, wantsNrElsewhere), (.deed, measuresNrSidelink)] ++
  story 18 "ue 6" [(.fact, isUe), (.fact, cellIs { id := 1, frequency := 10, parameters := [("q-RxLevMin", -12000)] }), (.cause, measures { cell := 1, rsrp := -9000, rsrq := -1000 }), (.deed, takesCoverage nrOrRanging 10 true), (.deed, takesCoverage v2xOperation 20 false)] ++
  story 23 "ue 7" [(.fact, isUe), (.cause, v2xCellSelected), (.deed, reselectsForV2x)] ++
  story 26 "ue 8" [(.fact, isUe), (.deed, evaluatesForSidelink sCriterion 2 2)] ++
  story 28 "ue 9" [(.fact, isUe), (.deed, takesConfiguration iucOperation fromPreconfiguration)]

def sidelinkSubject : Subject where
  title := "38.304: sidelink operation"
  members := [⟨sidelinkUnderConditions.watch⟩, ⟨sidelinkOnlyThen.watch⟩, ⟨configurationSources.watch⟩, ⟨noOtherConfiguration.watch⟩,
    ⟨noPreconfigurationWithCell.watch⟩, ⟨mayMeasureElsewhere.watch⟩, ⟨coverageBySCriterion.watch⟩, ⟨reselectsForSidelink.watch⟩,
    ⟨parametersOfConcernedCell.watch⟩]
  scenario := sidelinkScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
