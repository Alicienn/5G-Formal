import FiveG.Mac.Alignment
import FiveG.Mac.Initialization
import FiveG.Mac.Structure

/-! Subjects of NR MAC: the rules that work together, each with one course of events where all of them are at work. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- A contention-based Random Access procedure of 4-step RA type on the PCell, initiated by the MAC entity: one preamble, a Random Access Response, Msg3 and a contention resolution by the C-RNTI. -/
def fourStepCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, inTag "PCell" "TAG0"), (.fact, ptag "TAG0"), (.fact, raFor bySelf),
  (.fact, known "PCMAX,f,c" 2300 nul), (.fact, known "RSRP of the downlink pathloss reference" (-9000)), (.fact, configured "preambleTransMax" [10] "RACH-ConfigGeneric"),
  (.fact, configured "powerRampingStep" [200]), (.fact, configured "preambleReceivedTargetPower" [-10200]), (.fact, raSet plainSet), (.fact, configured "preambleTransMax" [10] "common"),
  (.fact, measured ssb 0 (-8000)), (.fact, configured "rsrp-ThresholdSSB" [-10000]), (.fact, preamblesOf groupA 0 [4, 5, 6]), (.fact, known deltaOfTable 0),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, flushes msg3Buffer), (.deed, flushes msgABuffer), (.deed, sets preambleTransmissionCounter 1), (.deed, sets rampingCounter 1),
  (.deed, sets preambleBackoff 0), (.deed, sets powerOffset2Step 0), (.deed, sets powerOffsetRoType 0), (.deed, selects carrier nul), (.deed, sets pcmax 2300), (.deed, performs "5.15"),
  (.deed, setsTo roType firstRo), (.deed, performs "5.1.1b"), (.deed, assumes featureMsg3 false), (.deed, considers "PRACH occasions of rach-ConfigAdapt" "applicable"), (.deed, selects resourceSet "common"),
  (.deed, setsTo raType fourStep), (.deed, performs "5.1.1a"), (.deed, sets rampingStep 200), (.deed, sets scalingFactorBi 100), (.deed, applies "preambleTransMax" [10]),
  (.deed, performs "5.1.2"), (.deed, selects ssb "" [0]), (.deed, selects preambleGroup groupA), (.deed, setsIndex 5 true), (.deed, selects prachOccasion "" (occasionAt 0 0 1 1 0 1 0)),
  (.deed, performs "5.1.3"), (.deed, sets deltaPreamble 0), (.deed, sets targetPower (-10200)), (.deed, transmitPreamble "RO" 15 5 (-10200)),
  (.deed, starts raResponseWindow "" (windowAt commonConfig firstAfterEnd)), (.deed, monitors forRaRnti),
  (.cause, pdcch raRnti "PCell" false true), (.cause, receivesPdu [2, 5, 4660, 12]), (.deed, sets preambleBackoff 0), (.deed, considers rarReception successful), (.deed, processes 12),
  (.deed, appliesTa "TAG0" [12]), (.deed, starts timeAlignmentTimer "TAG0"), (.deed, indicates lower powerAndRamping "" [-10200, 0]), (.deed, indicates lower ulGrant),
  (.deed, sets temporaryCRnti 4660), (.deed, indicates mux cRntiCe), (.deed, stores msg3Buffer fromMux), (.deed, stops raResponseWindow),
  (.deed, transmits msg3 "PCell"), (.deed, starts contentionResolutionTimer "" afterMsg3), (.deed, monitors forPdcch),
  (.cause, pdcch cRnti "PCell" true), (.deed, considers contentionResolution successful), (.deed, stops contentionResolutionTimer), (.deed, discards temporaryCRnti),
  (.deed, considers raProcedure successfully), (.deed, discards cfResources), (.deed, flushes msg3Harq), (.deed, flushes msgAHarq)]

def initializationSubject : Subject where
  title := "Initialization of a Random Access procedure"
  members := [⟨initialValues.watch⟩, ⟨rampingCounterAtInitiation.watch⟩, ⟨carrierAtInitiation.watch⟩, ⟨bwpAtInitiation.watch⟩, ⟨roTypeAtInitiation.watch⟩, ⟨raTypeAtInitiation.watch⟩, ⟨stepsOfInitiation.watch⟩,
    ⟨parametersOfSelectedSet.watch⟩, ⟨typeRampingStep.watch⟩, ⟨typeScalingFactor.watch⟩, ⟨typePreambleTransMax.watch⟩]
  scenario := fourStepCourse
  together := Or.inr (by decide +kernel)

def selectionSubject : Subject where
  title := "Set and resources of a 4-step Random Access procedure"
  members := [⟨msg3RepetitionApplicable.watch⟩, ⟨configAdaptOccasions.watch⟩, ⟨setSelection.watch⟩, ⟨beamSelection.watch⟩, ⟨preambleSelection.watch⟩, ⟨groupSelection.watch⟩,
    ⟨occasionSelection.watch⟩, ⟨transmissionFollows.watch⟩]
  scenario := fourStepCourse
  together := Or.inr (by decide +kernel)

def preambleSubject : Subject where
  title := "Preamble transmission and Random Access Response"
  members := [⟨rampingIncrement.watch⟩, ⟨deltaPreambleSelected.watch⟩, ⟨targetPowerFormula.watch⟩, ⟨physicalInstruction.watch⟩, ⟨responseWindow.watch⟩, ⟨backoffFromResponse.watch⟩,
    ⟨rarMatches.watch⟩, ⟨rarActions.watch⟩, ⟨rarOutcome.watch⟩, ⟨firstRarContent.watch⟩, ⟨noHarqForRar.watch⟩, ⟨mayStopWindow.watch⟩]
  scenario := fourStepCourse
  together := Or.inr (by decide +kernel)

def contentionSubject : Subject where
  title := "Contention resolution and completion"
  members := [⟨contentionTimerStart.watch⟩, ⟨resolvedByCRnti.watch⟩, ⟨completionCleanup.watch⟩, ⟨completionIndications.watch⟩, ⟨taInResponseOneTag.watch⟩, ⟨uplinkNeedsAlignment.watch⟩, ⟨noUplinkWithoutSync.watch⟩]
  scenario := fourStepCourse
  together := Or.inr (by decide +kernel)


/-- The beginning of a 4-step procedure on the PCell, up to its first preamble; `tail` follows. `roMax`: preambleTransMaxRO-Type applied, if any. -/
def fourStepStart (transMax : Int) (roMax : List Int) (extra : List (Saying × Act)) : List (Saying × Act) := [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, inTag "PCell" "TAG0"), (.fact, ptag "TAG0"), (.fact, raFor bySelf),
  (.fact, known "PCMAX,f,c" 2300 nul), (.fact, configured "preambleTransMax" [transMax] "RACH-ConfigGeneric"), (.fact, configured "powerRampingStep" [200]),
  (.fact, configured "preambleReceivedTargetPower" [-10200]), (.fact, raSet plainSet), (.fact, raSet { name := "second", combination := false, secondRo := true }),
  (.fact, measured ssb 0 (-8000)), (.fact, configured "rsrp-ThresholdSSB" [-10000]), (.fact, preamblesOf groupA 0 [4, 5, 6]), (.fact, known deltaOfTable 0)] ++ extra ++ [
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, sets preambleTransmissionCounter 1), (.deed, sets rampingCounter 1), (.deed, sets preambleBackoff 0),
  (.deed, setsTo roType firstRo), (.deed, performs "5.1.1b"), (.deed, selects resourceSet "common"), (.deed, setsTo raType fourStep), (.deed, performs "5.1.1a"), (.deed, sets rampingStep 200),
  (.deed, applies "preambleTransMax" [transMax])] ++ roMax.map (fun n => (.deed, applies "preambleTransMaxRO-Type" [n])) ++ [
  (.deed, performs "5.1.2"), (.deed, selects ssb "" [0]), (.deed, selects preambleGroup groupA), (.deed, setsIndex 5 true), (.deed, selects prachOccasion "" (occasionAt 0 0 1 1 0 1 0)),
  (.deed, performs "5.1.3"), (.deed, sets deltaPreamble 0), (.deed, sets targetPower (-10200)), (.deed, transmitPreamble "RO" 15 5 (-10200)),
  (.deed, starts raResponseWindow "" (windowAt commonConfig firstAfterEnd))]

/-- Two Random Access Response windows end unanswered, with preambleTransMax 2 and preambleTransMaxRO-Type 1: the RO type changes after the first, a Random Access problem is indicated after the second; then another procedure is triggered and the entity keeps the ongoing one. -/
def windowFailureCourse : List Event := story 1 "UE MAC" (fourStepStart 2 [1] [] ++ [
  (.cause, expires raResponseWindow), (.deed, considers rarReception notSuccessful), (.deed, sets preambleTransmissionCounter 2), (.omission, considers raProcedure unsuccessfully),
  (.deed, setsTo roType secondRo), (.deed, selects resourceSet "second"), (.deed, selects backoffTime "" [0]),
  (.deed, performs "5.1.2"), (.deed, selects ssb "" [0]), (.deed, selects preambleGroup groupA), (.deed, setsIndex 5 true), (.deed, selects prachOccasion "" (occasionAt 0 0 2 1 0 1 0)),
  (.deed, performs "5.1.3"), (.deed, sets rampingCounter 2), (.deed, sets deltaPreamble 0), (.deed, sets targetPower (-10000)), (.deed, transmitPreamble "RO" 15 5 (-10000)),
  (.deed, starts raResponseWindow "" (windowAt commonConfig firstAfterEnd)),
  (.cause, expires raResponseWindow), (.deed, considers rarReception notSuccessful), (.deed, sets preambleTransmissionCounter 3), (.deed, indicates upper raProblem),
  (.omission, considers raProcedure unsuccessfully), (.deed, selects backoffTime "" [0]), (.deed, performs "5.1.2"),
  (.cause, raTriggered), (.deed, keepsOngoing)])

def windowFailureSubject : Subject where
  title := "Random Access Response windows without answer"
  members := [⟨failureCounts.watch⟩, ⟨problemAtMaximum.watch⟩, ⟨unsuccessfulAtMaximum.watch⟩, ⟨nextAttempt.watch⟩, ⟨backoffBeforeRetry.watch⟩, ⟨failureMarks.watch⟩, ⟨roTypeChange.watch⟩,
    ⟨rampingIncrement.watch⟩, ⟨oneProcedureAtATime.watch⟩]
  scenario := windowFailureCourse
  together := Or.inr (by decide +kernel)

/-- The beginning of a 2-step procedure on the PCell up to its first MSGA. `ccch`: for the CCCH logical channel, else with a C-RNTI MAC CE. -/
def twoStepStart (ccch : Bool) (msgAMax : Int) (extra : List (Saying × Act)) : List (Saying × Act) := [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, inTag "PCell" "TAG0"), (.fact, ptag "TAG0"), (.fact, raFor bySelf)] ++ (if ccch then [(.fact, raFor forCcch), (.fact, ccchSdu 77)] else []) ++ [
  (.fact, known "PCMAX,f,c" 2300 nul), (.fact, resourcesFor twoStep), (.fact, raSet plainSet), (.fact, configured "msgA-PreamblePowerRampingStep" [200]), (.fact, configured "powerRampingStep" [200]),
  (.fact, configured "preambleTransMax" [10] "RACH-ConfigGenericTwoStepRA"), (.fact, configured "preambleTransMax" [10] "RACH-ConfigGeneric"), (.fact, configured "msgA-TransMax" [msgAMax] "RACH-ConfigCommonTwoStepRA"),
  (.fact, configured "msgA-RSRP-ThresholdSSB" [-10000]), (.fact, configured "rsrp-ThresholdSSB" [-10000]), (.fact, measured ssb 0 (-8000)), (.fact, preamblesOf (twoStepPool groupA) 0 [10, 11]),
  (.fact, preamblesOf groupA 0 [4, 5, 6]), (.fact, configured "msgA-PreambleReceivedTargetPower" [-10400]), (.fact, configured "preambleReceivedTargetPower" [-10200]), (.fact, known deltaOfTable 0)] ++ extra ++ [
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, sets preambleTransmissionCounter 1), (.deed, sets rampingCounter 1), (.deed, sets preambleBackoff 0), (.deed, sets powerOffset2Step 0),
  (.deed, setsTo roType firstRo), (.deed, performs "5.1.1b"), (.deed, selects resourceSet "common"), (.deed, setsTo raType twoStep), (.deed, performs "5.1.1a"), (.deed, sets rampingStep 200), (.deed, sets scalingFactorBi 100),
  (.deed, applies "preambleTransMax" [10]), (.deed, applies "msgA-TransMax" [msgAMax]), (.deed, sets msgARampingStep 200),
  (.deed, performs "5.1.2a"), (.deed, selects ssb "" [0]), (.deed, selects preambleGroup groupA), (.deed, setsIndex 10 true), (.deed, selects prachOccasion "" (occasionAt 0 0 1 1 0 2 0)),
  (.deed, selects pusch validOccasion), (.deed, deliversGrant), (.deed, performs "5.1.3a"), (.deed, sets deltaPreamble 0), (.deed, sets targetPower (-10400))]
  ++ (if ccch then [] else [(.deed, indicates mux cRntiCe)]) ++ [(.deed, stores msgABuffer fromMux), (.deed, transmitMsgA "RO" 29 17949 10 (-10400) (-10400) 0 true),
  (.deed, starts msgBResponseWindow "" atOccasion), (.deed, monitors forMsgbRnti)] ++ (if ccch then [] else [(.deed, monitors forCRnti)])

/-- A 2-step procedure for the CCCH logical channel: the MSGB brings a successRAR for its CCCH SDU. -/
def successRarCourse : List Event := story 1 "UE MAC" (twoStepStart true 4 [] ++ [
  (.cause, pdcch msgbRnti "PCell" false true), (.cause, receivesPdu [4, 77, 4660, 12]), (.deed, sets preambleBackoff 0), (.deed, stops msgBResponseWindow), (.deed, sets cRntiVariable 4660),
  (.deed, processes 12), (.deed, appliesTa "TAG0" [12]), (.deed, starts timeAlignmentTimer "TAG0"), (.deed, indicates lower powerAndRamping "" [-10400, 0]), (.deed, indicates lower successRarFields),
  (.deed, considers rarReception successful), (.deed, considers raProcedure successfully), (.deed, finishesDemultiplexing), (.deed, discards cfResources), (.deed, flushes msg3Harq), (.deed, flushes msgAHarq)])

def successRarSubject : Subject where
  title := "2-step Random Access with a successRAR"
  members := [⟨raTypeAtInitiation.watch⟩, ⟨typeMsgATransMax.watch⟩, ⟨typeMsgAStep.watch⟩, ⟨msgAGrant.watch⟩, ⟨firstMsgAContent.watch⟩, ⟨physicalInstruction.watch⟩, ⟨targetPowerFormula.watch⟩,
    ⟨responseWindow.watch⟩, ⟨successRar.watch⟩, ⟨backoffFromResponse.watch⟩, ⟨taInResponseOneTag.watch⟩]
  scenario := successRarCourse
  together := Or.inr (by decide +kernel)

/-- A 2-step procedure with a C-RNTI MAC CE and no time alignment: the answer is a MAC PDU for the C-RNTI with an Absolute Timing Advance Command. -/
def absoluteTaCourse : List Event := story 1 "UE MAC" (twoStepStart false 4 [] ++ [
  (.cause, pdcch cRnti "PCell" false true), (.cause, receivesPdu [6, 25, 0, 0]), (.deed, processes 25), (.deed, appliesTa "TAG0"), (.deed, starts timeAlignmentTimer "TAG0"),
  (.deed, considers rarReception successful), (.deed, stops msgBResponseWindow), (.deed, considers raProcedure successfully), (.deed, finishesDemultiplexing)])

def absoluteTaSubject : Subject where
  title := "2-step Random Access answered by an Absolute Timing Advance Command"
  members := [⟨firstMsgAContent.watch⟩, ⟨responseWindow.watch⟩, ⟨msgBByCRnti.watch⟩, ⟨absoluteTaCommand.watch⟩]
  scenario := absoluteTaCourse
  together := Or.inr (by decide +kernel)

/-- A 2-step procedure with lbt-FailureRecoveryConfig and msgA-TransMax 1: an LBT failure, a second MSGA, then an MSGB window without answer and the switch to 4-step RA type. -/
def switchCourse : List Event := story 1 "UE MAC" (twoStepStart false 1 [(.fact, configured "lbt-FailureRecoveryConfig")] ++ [
  (.cause, notified lbtFailure), (.deed, instructs cancelPayload), (.deed, performs "5.1.2a"), (.deed, selects ssb "" [0]), (.deed, selects preambleGroup groupA), (.deed, setsIndex 11 true),
  (.deed, selects prachOccasion "" (occasionAt 0 0 1 1 0 2 0)), (.deed, selects pusch validOccasion), (.deed, deliversGrant), (.deed, performs "5.1.3a"), (.deed, sets deltaPreamble 0), (.deed, sets targetPower (-10400)),
  (.deed, transmitMsgA "RO" 29 17949 11 (-10400) (-10400) 0 true), (.deed, starts msgBResponseWindow "" atOccasion),
  (.cause, expires msgBResponseWindow), (.deed, sets preambleTransmissionCounter 2), (.omission, considers raProcedure unsuccessfully), (.deed, setsTo raType fourStep), (.deed, performs "5.1.1a"),
  (.deed, sets rampingStep 200), (.deed, sets powerOffset2Step 0), (.deed, stores msg3Buffer fromMsgABuffer), (.deed, flushes msgAHarq), (.deed, discards cfTwoStep), (.deed, performs "5.1.2")])

def switchSubject : Subject where
  title := "From 2-step to 4-step Random Access"
  members := [⟨lbtFailureHandling.watch⟩, ⟨rampingIncrement.watch⟩, ⟨failureCounts.watch⟩, ⟨problemAtMaximum.watch⟩, ⟨unsuccessfulAtMaximum.watch⟩, ⟨switchToFourStep.watch⟩, ⟨nextAttempt.watch⟩,
    ⟨typeOffsetAfterSwitch.watch⟩, ⟨typeRampingStep.watch⟩]
  scenario := switchCourse
  together := Or.inr (by decide +kernel)

/-- A PDCCH order on an SCell with ra-PreambleIndex 9 and SSB 1; the Random Access Response completes the procedure, and its Timing Advance Command is applied for the TAG of the SCell. -/
def orderCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, cell sCell "SCell1"), (.fact, inTag "PCell" "TAG0"), (.fact, ptag "TAG0"), (.fact, inTag "SCell1" "STAG"), (.fact, withPusch "SCell1" nul),
  (.fact, raFor byPdcchOrder), (.fact, orderSays "ra-PreambleIndex" 9), (.fact, orderSays "SSB index" 1), (.fact, contentionFree byPdcch), (.fact, raSet plainSet),
  (.fact, configured "preambleReceivedTargetPower" [-10200]), (.fact, measured ssb 1 (-8000)), (.fact, configured "rsrp-ThresholdSSB" [-10000]),
  (.cause, raTriggered), (.deed, initiates "SCell1"), (.deed, sets preambleTransmissionCounter 1), (.deed, sets rampingCounter 1), (.deed, setsTo roType firstRo), (.deed, performs "5.1.1b"),
  (.deed, selects resourceSet "common"), (.deed, setsTo raType fourStep), (.deed, performs "5.1.1a"), (.deed, sets rampingStep 200),
  (.deed, performs "5.1.2"), (.deed, setsIndex 9 false), (.deed, selects ssb "" [1]), (.deed, selects prachOccasion "" (occasionAt 0 1 1 1 0 1 0)), (.deed, performs "5.1.3"),
  (.deed, sets deltaPreamble 0), (.deed, sets targetPower (-10200)), (.deed, transmitPreamble "RO" 15 9 (-10200)), (.deed, starts raResponseWindow "" (windowAt commonConfig firstAfterEnd)),
  (.cause, pdcch raRnti "PCell" false true), (.cause, receivesPdu [2, 9, 0, 7]), (.deed, considers rarReception successful), (.deed, processes 7), (.deed, appliesTa "STAG"), (.deed, starts timeAlignmentTimer "STAG"),
  (.deed, indicates lower powerAndRamping "" [-10200, 0]), (.deed, indicates lower ulGrant), (.deed, considers raProcedure successfully)]

def orderSubject : Subject where
  title := "Random Access on an SCell by PDCCH order"
  members := [⟨raOnSCellByOrder.watch⟩, ⟨roTypeAtInitiation.watch⟩, ⟨raTypeAtInitiation.watch⟩, ⟨setSelection.watch⟩, ⟨beamSelection.watch⟩, ⟨preambleSelection.watch⟩, ⟨rarMatches.watch⟩,
    ⟨rarActions.watch⟩, ⟨rarOutcome.watch⟩, ⟨taInResponseOneTag.watch⟩]
  scenario := orderCourse
  together := Or.inr (by decide +kernel)

/-- SpCell beam failure recovery with a contention-free preamble: a PDCCH on recoverySearchSpaceId for the C-RNTI ends it. -/
def recoveryCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, raFor forSpCellBfr), (.fact, bfrResources), (.fact, bfrResourcesForBwp), (.fact, configured "beamFailureRecoveryConfig"),
  (.fact, configured beamFailureRecoveryTimer), (.fact, configured "powerRampingStep" [400] "beamFailureRecoveryConfig"), (.fact, configured "preambleTransMax" [8] "beamFailureRecoveryConfig"),
  (.fact, configured "preambleReceivedTargetPower" [-10000] "beamFailureRecoveryConfig"), (.fact, configured "candidateBeamRSList" [0] ssb), (.fact, dedicated forBfr ssb 0 20),
  (.fact, measured ssb 0 (-8000)), (.fact, configured "rsrp-ThresholdSSB" [-10000]),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, sets preambleTransmissionCounter 1), (.deed, sets rampingCounter 1), (.deed, setsTo roType firstRo), (.deed, setsTo raType fourStep),
  (.deed, performs "5.1.1a"), (.deed, sets rampingStep 400), (.deed, sets scalingFactorBi 100), (.deed, applies "preambleTransMax" [8]), (.deed, starts beamFailureRecoveryTimer),
  (.deed, applies "preambleReceivedTargetPower" [-10000]), (.deed, performs "5.1.2"), (.deed, selects ssb "" [0]), (.deed, setsIndex 20 false), (.deed, selects prachOccasion "" (occasionAt 0 0 1 1 0 1 0)),
  (.deed, performs "5.1.3"), (.deed, transmitPreamble "RO" (-1) 20 (-10000)), (.deed, starts raResponseWindow "" (windowAt bfrConfig firstAfterEnd)), (.deed, monitors forRecovery),
  (.cause, pdcch cRnti "PCell" false false false recoverySpace), (.deed, considers raProcedure successfully)]

def recoverySubject : Subject where
  title := "Beam failure recovery by a contention-free preamble"
  members := [⟨roTypeAtInitiation.watch⟩, ⟨raTypeAtInitiation.watch⟩, ⟨typeRampingStep.watch⟩, ⟨typeScalingFactor.watch⟩, ⟨typePreambleTransMax.watch⟩, ⟨typeBfrParameters.watch⟩,
    ⟨beamSelection.watch⟩, ⟨preambleSelection.watch⟩, ⟨occasionSelection.watch⟩, ⟨responseWindow.watch⟩, ⟨recoveryResponse.watch⟩]
  scenario := recoveryCourse
  together := Or.inr (by decide +kernel)

/-- A PDCCH order for an LTM candidate cell: one preamble, without RA-RNTI, and the procedure is completed. -/
def ltmOrderCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, cell ltmCandidate "Cand2"), (.fact, raFor forLtmCandidate), (.fact, orderSays "ra-PreambleIndex" 7), (.fact, orderSays "SSB index" 2),
  (.fact, orderSays "initial transmission" 1), (.fact, configured "preambleReceivedTargetPower" [-10200]), (.fact, known deltaOfTable 0),
  (.cause, raTriggered), (.deed, initiates "Cand2"), (.deed, sets preambleTransmissionCounter 1), (.deed, sets rampingCounter 1), (.omission, performs "5.15"), (.deed, setsTo raType fourStep),
  (.deed, performs "5.1.2"), (.deed, setsIndex 7 false), (.deed, selects ssb "" [2]), (.deed, selects prachOccasion "" (occasionAt 0 2 1 1 0 1 0)), (.deed, performs "5.1.3"), (.deed, sets rampingStep 200),
  (.deed, sets deltaPreamble 0), (.deed, sets targetPower (-10200)), (.deed, transmitPreamble "RO" (-1) 7 (-10200)), (.deed, considers raProcedure completed)]

def ltmOrderSubject : Subject where
  title := "Random Access for an LTM candidate cell"
  members := [⟨raOnSCellByOrder.watch⟩, ⟨rampingCounterAtInitiation.watch⟩, ⟨bwpAtInitiation.watch⟩, ⟨beamSelection.watch⟩, ⟨preambleSelection.watch⟩, ⟨rampingIncrement.watch⟩,
    ⟨physicalInstruction.watch⟩, ⟨ltmOrderCompletes.watch⟩, ⟨completionIndications.watch⟩]
  scenario := ltmOrderCourse
  together := Or.inr (by decide +kernel)

/-- Sets with Msg1 repetition 4 and 8: the RSRP gives number 4, the set with 4 is selected; an SI request would meet the criteria with 4; after a window without answer, at preambleTransMax-Msg1-Repetition + 1, the set with 8. -/
def repetitionCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, raFor bySelf), (.fact, raSet plainSet), (.fact, raSet (repSet 4)), (.fact, raSet (repSet 8)),
  (.fact, known "RSRP of the downlink pathloss reference" (-12000)), (.fact, configured "rsrp-ThresholdMsg1-RepetitionNum8" [-12500]), (.fact, configured "rsrp-ThresholdMsg1-RepetitionNum4" [-11000]),
  (.fact, configured "si-RequestResourcesRepetitionNum4"), (.fact, configured "preambleTransMax-Msg1-Repetition" [1]),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, sets preambleTransmissionCounter 1), (.deed, sets preambleBackoff 0), (.deed, setsTo roType firstRo), (.deed, performs "5.1.1b"),
  (.deed, assumes featureMsg3 false), (.deed, assumes featureMsg1 true [4]), (.deed, considers resourceSet "available" "rep4"), (.deed, selects resourceSet "rep4"),
  (.deed, considers "criteria for Msg1 repetition for SI request" "met" "" [4]), (.deed, setsTo raType fourStep), (.deed, applies "preambleTransMax" [10]),
  (.cause, expires raResponseWindow), (.deed, considers rarReception notSuccessful), (.deed, sets preambleTransmissionCounter 2), (.deed, selects resourceSet "rep8"),
  (.deed, selects backoffTime "" [0]), (.deed, performs "5.1.2")]

def repetitionSubject : Subject where
  title := "Msg1 repetition"
  members := [⟨msg1RepetitionApplicable.watch⟩, ⟨featureSetSelection.watch⟩, ⟨setAvailability.watch⟩, ⟨siMsg1Repetition.watch⟩, ⟨msg1StepUp.watch⟩, ⟨failureCounts.watch⟩, ⟨nextAttempt.watch⟩]
  scenario := repetitionCourse
  together := Or.inr (by decide +kernel)

/-- Contention resolution for the CCCH: a MAC PDU with the UE Contention Resolution Identity of the CCCH SDU; then, for an eRedCap UE, a PDSCH too wide, and a timer that expires. -/
def ccchCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, raFor byRrc), (.fact, raFor forCcch), (.fact, ccchSdu 77), (.fact, applicable eRedCap),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, sets temporaryCRnti 4660), (.deed, transmits msg3 "PCell"), (.deed, starts contentionResolutionTimer "" afterMsg3),
  (.cause, pdcch tcRnti "PCell" false true), (.cause, receivesPdu [5, 77, 0, 0]), (.deed, stops contentionResolutionTimer), (.deed, considers contentionResolution successful), (.deed, finishesDemultiplexing),
  (.deed, sets cRntiVariable 4660), (.deed, discards temporaryCRnti), (.deed, considers raProcedure successfully),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, sets temporaryCRnti 4661), (.deed, transmits msg3 "PCell"), (.deed, starts contentionResolutionTimer "" afterMsg3),
  (.cause, pdcch tcRnti "PCell" false true), (.cause, notified largeBandwidth), (.deed, stops contentionResolutionTimer), (.deed, discards temporaryCRnti), (.deed, considers contentionResolution notSuccessful),
  (.deed, transmits msg3 "PCell"), (.deed, starts contentionResolutionTimer "" afterMsg3),
  (.cause, expires contentionResolutionTimer), (.deed, discards temporaryCRnti), (.deed, considers contentionResolution notSuccessful)]

def ccchSubject : Subject where
  title := "Contention resolution for the CCCH"
  members := [⟨contentionTimerStart.watch⟩, ⟨resolvedByIdentity.watch⟩, ⟨tooWidePdsch.watch⟩, ⟨contentionTimerExpiry.watch⟩]
  scenario := ccchCourse
  together := Or.inr (by decide +kernel)

/-- A Random Access Response for a PCell with two TAGs, after a contention-based preamble, starts the timer of the second TAG; contention resolution then fails and the timer stops. -/
def twoTagCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, inTag "PCell" "TAG0"), (.fact, inTag "PCell" "TAG1"), (.fact, ptag "TAG0"), (.fact, raFor bySelf), (.fact, configured "preambleTransMax" [10] "RACH-ConfigGeneric"),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, sets preambleTransmissionCounter 1), (.deed, sets preambleBackoff 0), (.deed, setsTo raType fourStep), (.deed, applies "preambleTransMax" [10]),
  (.deed, setsIndex 5 true), (.deed, transmitPreamble "RO" 15 5 (-10200)), (.deed, starts raResponseWindow "" (windowAt commonConfig firstAfterEnd)),
  (.cause, pdcch raRnti "PCell" false true), (.cause, receivesPdu [2, 5, 4660, 12] "TAG1"), (.deed, considers rarReception successful), (.deed, processes 12 "TAG1"), (.deed, appliesTa "TAG1"),
  (.deed, starts timeAlignmentTimer "TAG1"), (.deed, sets temporaryCRnti 4660), (.deed, stops raResponseWindow), (.deed, starts contentionResolutionTimer "" afterMsg3),
  (.cause, expires contentionResolutionTimer), (.deed, discards temporaryCRnti), (.deed, considers contentionResolution notSuccessful), (.deed, stops timeAlignmentTimer "TAG1"),
  (.deed, flushes msg3Harq), (.deed, sets preambleTransmissionCounter 2), (.omission, considers raProcedure unsuccessfully), (.deed, selects backoffTime "" [0]), (.deed, performs "5.1.2")]

def twoTagSubject : Subject where
  title := "Time alignment from a Random Access Response with two TAGs"
  members := [⟨taInResponseTwoTags.watch⟩, ⟨taAfterContention.watch⟩, ⟨contentionTimerExpiry.watch⟩, ⟨failureCounts.watch⟩, ⟨failureMarks.watch⟩, ⟨nextAttempt.watch⟩, ⟨backoffBeforeRetry.watch⟩]
  scenario := twoTagCourse
  together := Or.inr (by decide +kernel)

/-- A life of time alignment without Random Access: Timing Advance Commands, rach-LessHO, timers from upper layers, LTM, CLTM candidate cells, expiries, a timing difference, and UL synchronization lost and found. -/
def alignmentCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, cell sCell "SCell1"), (.fact, cell sCell "SCell2"), (.fact, inTag "PCell" "TAG0"), (.fact, ptag "TAG0"), (.fact, inTag "SCell1" "STAG"),
  (.fact, inTag "SCell2" "TAG2"), (.fact, inTag "SCell2" "TAG3"), (.fact, ntaMaintained "TAG0"), (.fact, ntaMaintained "STAG"), (.fact, ntaMaintained "TAG2"), (.fact, ntaMaintained "TAG3"),
  (.fact, cltmCandidate "Cand1"),
  (.cause, receivesCe taCommand [31] "TAG0"), (.deed, appliesTa "TAG0" [31]), (.deed, starts timeAlignmentTimer "TAG0"),
  (.cause, rachLessHo 12), (.deed, sets nta 12 "TAG0"), (.deed, starts timeAlignmentTimer "TAG0"),
  (.cause, fromUpper (startTimer posSrsTimer)), (.deed, starts posSrsTimer),
  (.cause, expires posSrsTimer), (.deed, indicates rrc releasePosSrs),
  (.cause, receivesCe ltmSwitch [20]), (.deed, appliesTa "TAG0" [20]), (.deed, starts timeAlignmentTimer "TAG0"),
  (.cause, receivesCe ltmCandidateTa [40] "Cand1"), (.deed, storesTa "Cand1" 40), (.deed, starts ltmTimer "Cand1"),
  (.cause, cltmSwitch "Cand1"), (.deed, appliesTa "TAG0" [] storedTa), (.deed, starts timeAlignmentTimer "TAG0" remaining),
  (.cause, fromUpper cltmReleased "Cand1"), (.deed, stops ltmTimer "Cand1"), (.deed, releasesTa "Cand1"),
  (.cause, receivesCe taCommand [5] "STAG"), (.deed, appliesTa "STAG" [5]), (.deed, starts timeAlignmentTimer "STAG"),
  (.cause, stopsForTiming "SCell1"), (.deed, considersExpired timeAlignmentTimer "STAG"),
  (.cause, receivesCe taCommand [5] "STAG"), (.deed, appliesTa "STAG" [5]), (.deed, starts timeAlignmentTimer "STAG"),
  (.cause, expires timeAlignmentTimer "STAG"), (.deed, flushes allHarq "SCell1"), (.deed, clears assignmentsAndGrants "SCell1"), (.deed, clears spCsiPusch "SCell1"), (.deed, maintainsNta "STAG"),
  (.cause, receivesCe taCommand [6] "TAG2"), (.deed, appliesTa "TAG2" [6]), (.deed, starts timeAlignmentTimer "TAG2"),
  (.cause, receivesCe taCommand [7] "TAG3"), (.deed, appliesTa "TAG3" [7]), (.deed, starts timeAlignmentTimer "TAG3"),
  (.cause, expires timeAlignmentTimer "TAG2"), (.deed, clears assignmentsOfTag "SCell2"), (.deed, clears grantsOfTag "SCell2"), (.deed, clears spCsiOfTag "SCell2"), (.deed, maintainsNta "TAG2"),
  (.fact, cgSdtOngoing), (.cause, fromUpper (startTimer cgSdtTimer)), (.deed, starts cgSdtTimer),
  (.cause, expires cgSdtTimer), (.deed, clears configuredUplinkGrants), (.deed, considers cgSdtProcedure terminated), (.deed, indicates upper cgSdtExpiry), (.deed, flushes allHarq), (.deed, maintainsNta ""),
  (.noFact, cgSdtOngoing),
  (.cause, fromUpper ulSyncLossSatellite "PCell"), (.cause, fromUpper ulSync "PCell"), (.deed, sets nta 0 "TAG0"), (.deed, indicates lower differentialKoffset "" [0]), (.deed, allowsUplink "PCell"),
  (.cause, fromUpper ulSyncLoss "PCell"), (.deed, flushes allHarq),
  (.cause, fromUpper ulSync "PCell"), (.deed, allowsUplink "PCell"),
  (.cause, expires timeAlignmentTimer "TAG0"), (.deed, flushes allHarq), (.deed, clears assignmentsAndGrants), (.deed, clears spCsiPusch), (.deed, considersExpired allRunningTats), (.deed, maintainsNta "TAG0")]

def alignmentSubject : Subject where
  title := "Maintenance of time alignment and UL synchronization"
  members := [⟨taCommandCe.watch⟩, ⟨rachLessHandover.watch⟩, ⟨upperLayerTimers.watch⟩, ⟨posSrsTimerExpiry.watch⟩, ⟨ltmSwitchTa.watch⟩, ⟨candidateTaCommand.watch⟩, ⟨cltmSwitchTa.watch⟩,
    ⟨cltmRelease.watch⟩, ⟨timingDifferenceStop.watch⟩, ⟨sCellTimerExpiry.watch⟩, ⟨twoTagTimerExpiry.watch⟩, ⟨cgSdtTimerExpiry.watch⟩, ⟨uplinkSyncRegained.watch⟩, ⟨uplinkSyncLost.watch⟩, ⟨ptagTimerExpiry.watch⟩]
  scenario := alignmentCourse
  together := Or.inr (by decide +kernel)

/-- An SI request answered by a RAPID-only subPDU. -/
def siRequestCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, raFor forSiRequest), (.fact, siResources), (.fact, measured ssb 0 (-8000)), (.fact, configured "rsrp-ThresholdSSB" [-10000]),
  (.fact, preamblesOf siPool 0 [60, 61]),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, sets preambleTransmissionCounter 1), (.deed, setsTo raType fourStep), (.deed, performs "5.1.2"), (.deed, selects ssb "" [0]),
  (.deed, setsIndex 60 false), (.deed, transmitPreamble "RO" 15 60 (-10200)), (.deed, starts raResponseWindow "" (windowAt commonConfig firstAfterEnd)),
  (.cause, pdcch raRnti "PCell" false true), (.cause, receivesPdu [1, 60, 0, 0]), (.deed, sets preambleBackoff 0), (.deed, considers rarReception successful), (.deed, considers raProcedure successfully),
  (.deed, indicates upper siAck)]

def siRequestSubject : Subject where
  title := "SI request by Msg1"
  members := [⟨beamSelection.watch⟩, ⟨preambleSelection.watch⟩, ⟨backoffFromResponse.watch⟩, ⟨rarMatches.watch⟩, ⟨rapidOnlyResponse.watch⟩, ⟨noHarqForRar.watch⟩]
  scenario := siRequestCourse
  together := Or.inr (by decide +kernel)

/-- A 2-step procedure with a C-RNTI MAC CE answered by a fallbackRAR: the MAC PDU of the MSGA goes to the Msg3 buffer. -/
def fallbackCourse : List Event := story 1 "UE MAC" (twoStepStart false 4 [(.fact, cell sCell "SCell9")] ++ [
  (.cause, pdcch msgbRnti "PCell" false true), (.cause, receivesPdu [3, 10, 4660, 12]), (.deed, sets preambleBackoff 0), (.deed, considers rarReception successful), (.deed, processes 12),
  (.deed, appliesTa "TAG0"), (.deed, starts timeAlignmentTimer "TAG0"), (.deed, indicates lower powerAndRamping "" [-10400, 0]), (.deed, sets temporaryCRnti 4660), (.deed, stores msg3Buffer fromMsgABuffer),
  (.deed, indicates lower ulGrant), (.deed, stops msgBResponseWindow)])

def fallbackSubject : Subject where
  title := "2-step Random Access falling back to Msg3"
  members := [⟨fallbackRar.watch⟩, ⟨mayStopWindow.watch⟩, ⟨backoffFromResponse.watch⟩, ⟨taInResponseOneTag.watch⟩]
  scenario := fallbackCourse
  together := Or.inr (by decide +kernel)

end FiveG.Mac
