import FiveG.Mac.BeamFailure

/-! The courses of events of the subjects in `BwpSubjects`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- A cell with both active BWPs. -/
def onBwps (c bwp : String) : List (Saying × Act) := [(.fact, activeBwp c downlink bwp), (.fact, activeBwp c uplinkDir bwp)]
/-- Both directions switch from one BWP to the other, with what ends on the one that is left. -/
def moves (c old new : String) : List (Saying × Act) :=
  [(.deed, switchesBwp c downlink new), (.deed, switchesBwp c uplinkDir new), (.deed, clears configuredAssignment (bwpOf c old)), (.deed, clears cgType2Grants (bwpOf c old)), (.deed, suspends cgType1Grants (bwpOf c old)),
   (.deed, stops lbtDetectionTimer c), (.deed, sets lbtCounterVar 0 c), (.deed, monitors lbtIndications c)] ++ onBwps c new

/-- An SpCell in unpaired spectrum: RRC gives its BWPs, a PDCCH moves it to BWP 1 and starts bwp-InactivityTimer, a grant restarts it, its expiry brings the initial BWP back; then RRC moves the cell during a Random Access procedure, with a consistent LBT failure triggered. -/
def bwpCourse : List Event := story 1 "UE MAC" ([
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, unpairedSpectrum "PCell"), (.fact, configured bwpInactivityTimer [10] "PCell"), (.fact, bwpRole initialDlBwp "PCell" "BWP 0"), (.fact, configured lbtFailureRecoveryConfig),
  (.fact, hoppingBwp "PCell" "BWP 9"), (.deed, considers "BWP" "activated" (bwpOf "PCell" "BWP 9")),
  (.cause, rrcSwitch "PCell" "BWP 0" "BWP 0"), (.deed, switchesBwp "PCell" downlink "BWP 0"), (.deed, switchesBwp "PCell" uplinkDir "BWP 0"), (.deed, sets lbtCounterVar 0 "PCell"), (.deed, monitors lbtIndications "PCell")] ++ onBwps "PCell" "BWP 0" ++ [
  (.deed, onBwp onPdcch "PCell" "BWP 0"), (.omission, onBwp onPdcch "PCell" "BWP 1"),
  (.fact, reportConfigNow "R1"), (.fact, grantOfReport "R1" "CG1" "PCell" "BWP 2"), (.omission, transmits reportIndication "PCell" pucch),
  (.fact, pendingFact consistentLbt "PCell"),
  (.cause, pdcchSwitch "PCell" "BWP 1" "BWP 1"), (.deed, cancelsReport consistentLbt "PCell"), (.noFact, pendingFact consistentLbt "PCell")] ++ moves "PCell" "BWP 0" "BWP 1" ++ [(.deed, starts bwpInactivityTimer "PCell"),
  (.cause, ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData]), (.deed, starts bwpInactivityTimer "PCell"),
  (.cause, expires bwpInactivityTimer "PCell")] ++ moves "PCell" "BWP 1" "BWP 0" ++ [
  (.fact, prachOccasionsOn "PCell" "BWP 0"),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, selects carrier nul), (.fact, pendingFact consistentLbt "PCell"),
  (.cause, rrcSwitch "PCell" "BWP 1" "BWP 1"), (.deed, cancelsReport consistentLbt "PCell"), (.noFact, pendingFact consistentLbt "PCell"), (.deed, stopsRa), (.fact, prachOccasionsOn "PCell" "BWP 1")] ++ moves "PCell" "BWP 0" "BWP 1" ++ [
  (.deed, initiates "PCell"), (.deed, selects carrier nul)])

/-- An SCell with a dormant BWP: it is activated, enters dormant BWP and leaves it again. -/
def dormancyCourse : List Event := story 1 "UE MAC" ([
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, cell sCell "SCell1"), (.fact, bwpRole dormantBwpId "SCell1" "BWP 3"), (.fact, bwpRole firstActiveDlBwpId "SCell1" "BWP 1"), (.fact, bwpRole firstActiveUlBwpId "SCell1" "BWP 1"),
  (.fact, bwpRole firstWithinBwpId "SCell1" "BWP 1"), (.fact, beamFailureConfigured "SCell1"),
  (.cause, fromUpper "activation of the SCell" "SCell1"), (.deed, activates sCell "SCell1"), (.deed, switchesBwp "SCell1" downlink "BWP 1"), (.deed, switchesBwp "SCell1" uplinkDir "BWP 1")] ++ onBwps "SCell1" "BWP 1" ++ [(.fact, activeCell "SCell1"),
  (.deed, onBwp onDlSch "SCell1" "BWP 1"),
  (.deed, starts bwpInactivityTimer "SCell1"),
  (.cause, pdcchDormancy "SCell1" entersDormancy), (.deed, switchesBwp "SCell1" downlink "BWP 3"), (.deed, stops bwpInactivityTimer "SCell1"), (.deed, clears configuredAssignment (bwpOf "SCell1" "BWP 1")),
  (.deed, clears configuredAssignment "SCell1"), (.deed, clears cgType2Grants "SCell1"), (.deed, suspends cgType1Grants "SCell1"), (.fact, activeBwp "SCell1" downlink "BWP 3"), (.fact, suspendedType1 "SCell1"),
  (.omission, onBwp onPdcch "SCell1" "BWP 3"), (.omission, onBwp onSrs "SCell1" "BWP 1"), (.deed, onBwp csiOther "SCell1" "BWP 3"), (.deed, onBwp beamFailureWork "SCell1" "BWP 3"),
  (.cause, pdcchDormancy "SCell1" leavesWithin), (.deed, switchesBwp "SCell1" downlink "BWP 1"), (.deed, clears configuredAssignment (bwpOf "SCell1" "BWP 3")), (.deed, initialisesConfigured cgType1Grants "SCell1"),
  (.fact, activeBwp "SCell1" downlink "BWP 1"), (.noFact, suspendedType1 "SCell1")])

/-- Two Random Access procedures. On the SpCell without PRACH occasions, its BWPs become the initial ones; a first PDCCH for BWP switching is ignored, a second one followed, with a new procedure after the switch. -/
def bwpRaCourse : List Event := story 1 "UE MAC" ([
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, bwpRole initialDlBwp "PCell" "BWP 0"), (.fact, bwpRole initialUlBwp "PCell" "BWP 0"), (.fact, prachOccasionsOn "PCell" "BWP 0"), (.fact, prachOccasionsOn "PCell" "BWP 2")] ++ onBwps "PCell" "BWP 1" ++ [
  (.cause, { verb := "receives a downlink assignment" }), (.deed, starts bwpInactivityTimer "PCell"),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, selects carrier nul), (.deed, switchesBwp "PCell" uplinkDir "BWP 0"), (.fact, activeBwp "PCell" uplinkDir "BWP 0"), (.deed, switchesBwp "PCell" downlink "BWP 0"), (.fact, activeBwp "PCell" downlink "BWP 0"),
  (.deed, stops bwpInactivityTimer "PCell"), (.deed, performsRaOn "PCell" nul "BWP 0" "BWP 0"),
  (.cause, pdcchSwitch "PCell" "BWP 2" "BWP 2"), (.deed, ignores switchOrder),
  (.cause, pdcchSwitch "PCell" "BWP 2" "BWP 2"), (.deed, stopsRa), (.deed, switchesBwp "PCell" downlink "BWP 2"), (.deed, switchesBwp "PCell" uplinkDir "BWP 2")] ++ onBwps "PCell" "BWP 2" ++ [
  (.deed, initiates "PCell"), (.deed, selects carrier nul), (.deed, performsRaOn "PCell" nul "BWP 2" "BWP 2")])
  ++ story 60 "RedCap UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, ueKind redCap), (.fact, inIdle), (.fact, bwpRole initialDlBwp "PCell" "BWP 0"), (.fact, bwpRole initialUlBwp "PCell" "BWP 0"), (.fact, bwpRole initialDlBwpRedCap "PCell" "BWP 0 RedCap"),
  (.fact, bwpRole initialUlBwpRedCap "PCell" "BWP 0 RedCap"), (.fact, raFor bySelf),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, selects carrier nul), (.deed, performsRaOn "PCell" nul "BWP 0 RedCap" "BWP 0 RedCap")]

/-- Beam failure of an SCell and of the SpCell, none with two BFD-RS sets. The SCell is recovered by its MAC CE, then deactivated; the SpCell by a Random Access procedure, which a new configuration restarts. -/
def beamFailureCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, cell sCell "SCell1"), (.fact, configured instanceMax [2] "SCell1"), (.fact, configured instanceMax [1] "PCell"),
  (.cause, beamFailureInstance "SCell1"), (.deed, starts beamFailureDetectionTimer "SCell1"), (.deed, sets bfiCounter 1 "SCell1"),
  (.cause, expires beamFailureDetectionTimer "SCell1"), (.deed, sets bfiCounter 0 "SCell1"),
  (.cause, beamFailureInstance "SCell1"), (.deed, starts beamFailureDetectionTimer "SCell1"), (.deed, sets bfiCounter 1 "SCell1"),
  (.cause, beamFailureInstance "SCell1"), (.deed, starts beamFailureDetectionTimer "SCell1"), (.deed, sets bfiCounter 2 "SCell1"), (.deed, triggersReport bfrWord "SCell1"), (.fact, pendingFact bfrWord "SCell1"),
  (.fact, candidatesEvaluated "SCell1"),
  (.cause, noResources), (.deed, triggersSr "SCell BFR" "SCell1" "SR2"), (.fact, fits truncatedBfrCe),
  (.cause, txInfo cRnti "PCell" "PCell HARQ 1" 1 14 0 false (-1) (-1) (-1) 100), (.deed, includes truncatedBfrCe),
  (.cause, pduSent cRnti [bfrInfoCe] "SCell1"), (.deed, cancelsReport bfrWord "SCell1"), (.noFact, pendingFact bfrWord "SCell1"), (.fact, bfrSentOn "SCell1" "PCell HARQ 1"),
  (.cause, ulGrantOn cRnti "PCell" "PCell HARQ 1" 1 [newData]), (.deed, sets bfiCounter 0 "SCell1"), (.deed, considers bfrProcedure successfully "SCell1"), (.noFact, bfrSentOn "SCell1" "PCell HARQ 1"),
  (.cause, sCellDeactivated "SCell1"), (.deed, sets bfiCounter 0 "SCell1"), (.deed, considers bfrProcedure successfully "SCell1"),
  (.fact, raFor forSpCellBfr),
  (.cause, beamFailureInstance "PCell"), (.deed, starts beamFailureDetectionTimer "PCell"), (.deed, sets bfiCounter 1 "PCell"), (.deed, initiates "PCell"), (.deed, starts beamFailureRecoveryTimer),
  (.cause, recoveryReconfigured "PCell"), (.deed, stopsRa), (.deed, initiates "PCell"),
  (.cause, pdcch cRnti "PCell" true), (.deed, considers raProcedure successfully), (.deed, sets bfiCounter 0 "PCell"), (.deed, stops beamFailureRecoveryTimer), (.deed, considers bfrProcedure successfully "PCell")]

/-- Beam failure of the SpCell with two BFD-RS sets: the first one is reported by the Enhanced BFR MAC CE; later both fail, and a Random Access procedure recovers them. -/
def beamFailureSetsCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, activeBwp "PCell" downlink "BWP 1"), (.fact, configured failureSet1 [] "PCell BWP 1"), (.fact, configured failureSet2 [] "PCell BWP 1"),
  (.fact, configured instanceMax [1] "PCell set 1"), (.fact, configured instanceMax [1] "PCell set 2"),
  (.cause, beamFailureInstance "PCell" 1), (.deed, starts beamFailureDetectionTimer "PCell set 1"), (.deed, sets bfiCounter 1 "PCell set 1"), (.deed, triggersReport bfrWord "PCell set 1"), (.fact, pendingFact bfrWord "PCell set 1"),
  (.fact, candidatesEvaluated "PCell set 1"), (.fact, fits enhancedBfrInfoCe),
  (.cause, txInfo cRnti "PCell" "PCell HARQ 1" 1 14 0 false (-1) (-1) (-1) 100), (.deed, includes enhancedBfrInfoCe),
  (.cause, pduSent cRnti [enhancedBfrInfoCe] "PCell set 1"), (.deed, cancelsReport bfrWord "PCell set 1"), (.noFact, pendingFact bfrWord "PCell set 1"), (.fact, bfrSentOn "PCell set 1" "PCell HARQ 1"),
  (.cause, ulGrantOn cRnti "PCell" "PCell HARQ 1" 1 [newData]), (.deed, sets bfiCounter 0 "PCell set 1"), (.deed, considers bfrProcedure successfully "PCell set 1"),
  (.cause, detectionChanged signalIndicated "PCell" "PCell set 1"), (.deed, sets bfiCounter 0 "PCell set 1"),
  (.cause, beamFailureInstance "PCell" 1), (.deed, starts beamFailureDetectionTimer "PCell set 1"), (.deed, sets bfiCounter 1 "PCell set 1"), (.deed, triggersReport bfrWord "PCell set 1"), (.fact, pendingFact bfrWord "PCell set 1"),
  (.fact, raFor forBothBfdSets),
  (.cause, beamFailureInstance "PCell" 2), (.deed, starts beamFailureDetectionTimer "PCell set 2"), (.deed, sets bfiCounter 1 "PCell set 2"), (.deed, triggersReport bfrWord "PCell set 2"), (.deed, initiates "PCell"), (.fact, pendingFact bfrWord "PCell set 2"),
  (.cause, pdcch cRnti "PCell" true), (.deed, considers raProcedure successfully), (.deed, sets bfiCounter 0 "PCell set 1"), (.deed, sets bfiCounter 0 "PCell set 2"), (.deed, considers bfrProcedure successfully "PCell")]

/-- The PSCell of a deactivated SCG with bfd-and-RLM: its beam failure is indicated to upper layers once, and nothing is sent nor monitored on its BWP. -/
def deactivatedScgCourse : List Event := story 1 "UE SCG" ([
  (.fact, macEntity), (.fact, cell spCell "PSCell"), (.fact, configured bfdAndRlm [1]), (.fact, configured instanceMax [1] "PSCell")] ++ onBwps "PSCell" "BWP 1" ++ [
  (.cause, fromUpper "SCG deactivation"), (.fact, groupDeactivated), (.deed, clears configuredAssignment (bwpOf "PSCell" "BWP 1")), (.deed, clears cgType2Grants (bwpOf "PSCell" "BWP 1")), (.deed, suspends cgType1Grants (bwpOf "PSCell" "BWP 1")),
  (.omission, onBwp onPdcch "PSCell" "BWP 1"), (.deed, detectsFailure "PSCell"),
  (.cause, beamFailureInstance "PSCell"), (.deed, starts beamFailureDetectionTimer "PSCell"), (.deed, sets bfiCounter 1 "PSCell"), (.deed, indicates upper psCellFailure), (.fact, psCellFailureTold),
  (.cause, beamFailureInstance "PSCell"), (.deed, starts beamFailureDetectionTimer "PSCell"), (.deed, sets bfiCounter 2 "PSCell")])

end FiveG.Mac
