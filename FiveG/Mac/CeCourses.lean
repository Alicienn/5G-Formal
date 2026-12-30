import FiveG.Mac.CeHandlingIab

/-! The courses of events of the subjects in `CeSubjects`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- A UE gets its configurations, MAC CEs that go to lower layers, commands for gaps and PRS processing windows, and reconfigurations with sync, one of them by LTM. -/
def ceActivationCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, configured spSrsSets [] "PCell"), (.fact, configured spCsiPucch [] "PCell"), (.fact, configured pathlossOffsets [] "PCell"), (.fact, configured onDemandSsb [] "PCell"),
  (.fact, configured pdschTciStates [] "PCell"), (.fact, withSubConfigs "PCell"), (.fact, withPrediction "PCell"), (.fact, configured positioningGap [] "Gap 1"), (.fact, configured ppwWord [] "PPW 1"),
  (.fact, ppwOfBwp "PCell" "BWP 1" "PPW 1"), (.fact, configured "discardTimerForLowImportance" [] "DRB 1"), (.fact, candidateHas candidateTciStates "Cand1" "Cand1 TCI 3"), (.fact, candidateHas candidateTciStates "Cand1" "Cand1 TCI 4"),
  (.fact, candidateHas candidateCsiSets "Cand1" "Set 1"), (.fact, candidateHas candidateCsiSets "Cand2" "Set 2"), (.fact, setForTargetCsi "Set 1"),
  (.cause, reconfigures spSrsSets "PCell"), (.deed, deactivates spSrsSets "PCell"),
  (.cause, reconfigures candidateTciStates "Cand1"), (.deed, deactivates candidateTciStates "Cand1 TCI 3"), (.deed, deactivates candidateTciStates "Cand1 TCI 4"),
  (.cause, ceFor "SP SRS Activation/Deactivation" [1, 4] "PCell"), (.deed, indicates lower "SP SRS Activation/Deactivation" "PCell" [1, 4]),
  (.cause, ceFor "TCI States Activation/Deactivation for UE-specific PDSCH" [7] "PCell" "simultaneousTCI-UpdateList1"), (.deed, indicates lower "TCI States Activation/Deactivation for UE-specific PDSCH" "PCell" [7]),
  (.cause, ceFor enhSpCsiPucchCe [1, 2] "PCell"), (.deed, indicates lower enhSpCsiPucchCe "PCell" [1, 2]),
  (.cause, ceFor spCsiPucchCe [0] "PCell"), (.deed, indicates lower spCsiPucchCe "PCell" [0]),
  (.cause, ceFor pathlossOffsetCe [5] "PCell"), (.deed, indicates lower pathlossOffsetCe "PCell" [5]), (.omission, changesRrcValue pathlossOffsets "PCell"),
  (.cause, ceFor onDemandSsbCe [1] "PCell"), (.deed, indicates upper onDemandSsbCe "PCell" [1]), (.deed, indicates lower onDemandSsbCe "PCell" [1]),
  (.cause, receivesCe candidateTciCe [3] "PCell" "Cand1"), (.deed, indicates lower candidateTciCe "PCell" [3]), (.deed, activates candidateTciStates "Cand1 TCI 3"), (.deed, deactivates candidateTciStates "Cand1 TCI 4"),
  (.cause, receivesCe gapCommand [1] "Gap 1"), (.deed, activates positioningGap "Gap 1"), (.deed, performs "5.14"),
  (.cause, receivesCe gapCommand [0] "Gap 1"), (.deed, deactivates positioningGap "Gap 1"),
  (.fact, activeBwp "PCell" downlink "BWP 1"), (.deed, considers ppwWord deactivatedVerdict "PPW 1"),
  (.cause, receivesCe ppwCommand [1] "PPW 1"), (.deed, activates ppwWord "PPW 1"), (.deed, performs "5.24"),
  (.cause, ppwReconfigured "PCell" "BWP 1"), (.deed, considers ppwWord deactivatedVerdict "PPW 1"),
  (.cause, receivesCe psiDiscardCe [1, 1, 2, 0]), (.deed, indicates upper (activationOf psiDiscard) "DRB 1"),
  (.cause, syncByLtm "Cand1"), (.deed, deactivates spSrsSets "PCell"), (.deed, deactivates spCsiPucch "PCell"), (.deed, deactivates pdschTciStates "PCell"), (.deed, deactivates candidateCsiSets "Set 2"),
  (.deed, reports targetCsi "Cand1"), (.deed, deactivates candidateCsiSets "Set 1"),
  (.cause, syncReconfigured), (.deed, deactivates spSrsSets "PCell"), (.deed, deactivates spCsiPucch "PCell"), (.deed, deactivates pdschTciStates "PCell"), (.deed, deactivates candidateTciStates "Cand1 TCI 3")]

/-- The network recommends bit rates, upper layers ask for queries, and two transmissions carry them: the second one while the prohibit timers run. -/
def ceRateCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, configured bitRateProhibitTimer [1000] (rateKey "LCH1" "uplink")), (.fact, fits ulRateItem), (.fact, fitsFor recommendedQueryItem (rateKey "LCH1" "uplink")),
  (.cause, receivesCe recommendedBitRateCe [20] (rateKey "LCH1" "uplink")), (.deed, indicates upper recommendedBitRateCe (rateKey "LCH1" "uplink") [20]),
  (.cause, receivesCe ulRateControlCe [3, 50, 4, 60]), (.deed, indicates upper ulRateControlCe (flowName 3) [50]), (.deed, indicates upper ulRateControlCe (flowName 4) [60]),
  (.cause, asksQuery bitRateQuery (rateKey "LCH1" "uplink") 40), (.deed, triggersQuery bitRateQuery (rateKey "LCH1" "uplink") 40), (.fact, pendingRate bitRateQuery (rateKey "LCH1" "uplink") 40),
  (.cause, asksQuery ulRateQuery (flowName 3) 80), (.deed, triggersQuery ulRateQuery (flowName 3) 80), (.fact, pendingRate ulRateQuery (flowName 3) 80),
  (.cause, asksQuery ulRateQuery (flowName 3) 90), (.omission, triggersQuery ulRateQuery (flowName 3) 90),
  (.cause, txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100), (.deed, addsQuery (flowName 3) 80), (.deed, includesFor recommendedQueryItem (rateKey "LCH1" "uplink")), (.deed, starts bitRateProhibitTimer (rateKey "LCH1" "uplink")),
  (.deed, cancelsReport bitRateQuery (rateKey "LCH1" "uplink")), (.deed, includesFor ulRateItem "" [3, 80]), (.deed, starts ulRateProhibitTimer (flowName 3)), (.deed, cancelsReport ulRateQuery (flowName 3)),
  (.noFact, pendingFact bitRateQuery (rateKey "LCH1" "uplink")), (.noFact, pendingFact ulRateQuery (flowName 3)),
  (.cause, asksQuery ulRateQuery (flowName 3) 90), (.deed, triggersQuery ulRateQuery (flowName 3) 90), (.fact, pendingRate ulRateQuery (flowName 3) 90),
  (.cause, asksQuery bitRateQuery (rateKey "LCH1" "uplink") 45), (.deed, triggersQuery bitRateQuery (rateKey "LCH1" "uplink") 45), (.fact, pendingRate bitRateQuery (rateKey "LCH1" "uplink") 45),
  (.cause, txInfo cRnti "PCell" "PCell HARQ 1" 1 14 0 false (-1) (-1) (-1) 100), (.omission, addsQuery (flowName 3) 90), (.omission, includesFor recommendedQueryItem (rateKey "LCH1" "uplink"))]

/-- The MAC entity of the MCG is told to switch with a Timing Advance; then it is that of the SCG, told to switch without one, which it measured. -/
def ceLtmCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, configured "ltm-Config"), (.fact, configured measuresTa), (.fact, known noSecurityChange 2), (.fact, known servingNoSecurityChange 1), (.fact, ltmCommanded),
  (.fact, ltmEnhanced), (.fact, ltmSays ltmTarget [2]), (.fact, ltmSays ltmNcc [5]), (.fact, ltmSays taCommand [20]), (.fact, ltmSays ltmSr [3]), (.fact, ltmSays ltmTci [7]),
  (.cause, receivesCe ltmSwitch [20]), (.deed, indicates upper ltmTriggered "" [2, 5]),
  (.cause, fromUpper "reset of the MAC entity"), (.deed, performs "5.12"), (.deed, processesTa receivedTa), (.deed, considers ltmCellSwitch rachLessOngoing), (.deed, considers srForSrb1 "3"), (.deed, indicates lower ltmTci "" [7]),
  (.fact, ofScg), (.noFact, ltmEnhanced), (.noFact, ltmSays ltmSr []), (.noFact, ltmSays ltmNcc []), (.fact, ltmSays taCommand [4095]), (.fact, taMeasured),
  (.cause, receivesCe ltmSwitch [4095]), (.deed, indicates upper ltmTriggered "" [2]),
  (.cause, fromUpper "reset of the MAC entity"), (.deed, performs "5.12"), (.deed, processesTa measuredTa), (.deed, considers ltmCellSwitch rachLessOngoing), (.deed, indicates upper skipRandomAccess), (.deed, indicates lower ltmTci "" [7])]

/-- An IAB node receives the MAC CEs of its parent, and sends two of the three queries that it triggered. -/
def iabCourse : List Event := story 1 "IAB-MT MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, configured iabResource [2, 3] "4"), (.fact, configured iabResource [8] "5"),
  (.cause, receivesCe timingDelta [30]), (.deed, applies "Tdelta" [30] "38.213"),
  (.cause, receivesCe case7Offset [12]), (.deed, applies "Toffset,2" [12] "38.213"),
  (.cause, receivesCe timingCase [4, 6]), (.deed, applies timingCase [2, 3]),
  (.cause, receivesCe dlTxPower [6, 1]),
  (.cause, receivesCe providedGuard [1, 3, 2, 9, 1] "PCell"), (.deed, indicatesGuard "MT Tx to DU Tx" "PCell" 2 1), (.deed, indicatesGuard "MT Tx (Case-6) to DU Tx (Case-1)" "PCell" 1 1),
  (.deed, triggersReport "Case-6 Timing Request query" "PCell"), (.fact, pendingFact "Case-6 Timing Request query" "PCell"),
  (.deed, triggersReport "Desired Guard Symbol query" "PCell"), (.fact, pendingFact "Desired Guard Symbol query" "PCell"),
  (.deed, triggersReport "Desired IAB-MT PSD range query" "PCell"), (.fact, pendingFact "Desired IAB-MT PSD range query" "PCell"),
  (.fact, fitsFor "MAC CE for Case-6 Timing Request" "PCell"), (.fact, fitsFor "MAC CE for the number of Desired Guard Symbols" "PCell"),
  (.cause, txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100), (.deed, includesFor "MAC CE for the number of Desired Guard Symbols" "PCell"), (.deed, cancelsReport "Desired Guard Symbol query" "PCell"),
  (.deed, includesFor "MAC CE for Case-6 Timing Request" "PCell"), (.deed, cancelsReport "Case-6 Timing Request query" "PCell")]

/-- An NCR-node receives the three beam indications. -/
def ncrCourse : List Event := story 1 "NCR-MT MAC" [
  (.fact, macEntity), (.cause, receivesCe ncrDownlinkBeam [2]), (.deed, indicates ncrFwd ncrDownlinkBeam "" [2]), (.cause, receivesCe ncrUplinkBeam [3]), (.deed, indicates ncrFwd ncrUplinkBeam "" [3]),
  (.cause, receivesCe ncrAccessBeam [9]), (.deed, applies ncrAccessBeam [9] forwardingLists), (.deed, applies ncrAccessBeam [9] ncrFwd)]

end FiveG.Mac
