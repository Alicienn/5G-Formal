import FiveG.Mac.DrxMbs

/-! The courses of events of the subjects in `DrxSubjects`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- A UE sleeps, wakes with a Long DRX cycle, receives and transmits by PDCCH and by configured assignments and grants, also on the sidelink, and gets a DRX Command that puts it on the Short DRX cycle. -/
def drxCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, configured drxLongParam [40, 3]), (.fact, configured drxShortParam [10]), (.deed, usesDrxCycle drxOnlyGroup drxLong),
  (.cause, drxPdcchOccasion cRnti "PCell"),
  (.cause, drxSubframe 4 2),
  (.cause, drxSubframe 4 3), (.deed, starts drxOnDurationTimer drxOnlyGroup drxAfterSlotOffset),
  (.cause, drxPdcchOccasion cRnti "PCell"), (.deed, monitors (drxPdcchFor cRnti) "PCell"),
  (.cause, drxPdcch cRnti "PCell" "PCell HARQ 0" [drxDl, newTx]), (.deed, starts drxInactivityTimer drxOnlyGroup drxAfterPdcch), (.deed, starts drxRttDl "PCell HARQ 0" drxAfterFeedback),
  (.cause, drxPdcch cRnti "PCell" "PCell HARQ 1" [drxUl, newTx]), (.deed, starts drxInactivityTimer drxOnlyGroup drxAfterPdcch), (.deed, starts drxRttUl "PCell HARQ 1" drxAfterFirst),
  (.cause, expires drxRttDl "PCell HARQ 0"), (.deed, starts drxRetxDl "PCell HARQ 0" drxAfterExpiry),
  (.cause, expires drxRttUl "PCell HARQ 1"), (.deed, starts drxRetxUl "PCell HARQ 1" drxAfterExpiry),
  (.cause, drxPdcch cRnti "PCell" "PCell HARQ 0" [drxDl]), (.deed, stops drxRetxDl "PCell HARQ 0"), (.deed, starts drxRttDl "PCell HARQ 0" drxAfterFeedback),
  (.cause, harqFeedback "PCell HARQ 1" true), (.deed, stops drxRetxUl "PCell HARQ 1"),
  (.cause, receivesTb "PCell" "PCell HARQ 2" configuredUnicast), (.deed, starts drxRttDl "PCell HARQ 2" drxAfterFeedback),
  (.cause, performed "PCell HARQ 3" configuredGrant "CG0" [newTx]), (.deed, starts drxRttUl "PCell HARQ 3" drxAfterFirst),
  (.fact, drxSlPucch "PCell SL HARQ 0"),
  (.cause, drxSlSent "PCell SL HARQ 0"), (.deed, starts drxRttSl "PCell SL HARQ 0" drxAfterPucch),
  (.cause, expires drxRttSl "PCell SL HARQ 0"),
  (.fact, drxDecoded "PCell HARQ 0"),
  (.cause, expires drxRttDl "PCell HARQ 0"),
  (.cause, receivesCe drxCommandCe [] cRnti), (.deed, stops drxOnDurationTimer drxOnlyGroup), (.deed, stops drxInactivityTimer drxOnlyGroup),
  (.deed, starts drxShortCycleTimer drxOnlyGroup drxAfterCommand), (.deed, usesDrxCycle drxOnlyGroup drxShort),
  (.cause, drxSubframe 5 3), (.deed, starts drxOnDurationTimer drxOnlyGroup drxAfterSlotOffset),
  (.cause, expires drxShortCycleTimer drxOnlyGroup), (.deed, usesDrxCycle drxOnlyGroup drxLong)]

/-- A UE with two DRX groups, a cycle that is not a whole number of ms, and LP-WUS: its counter, its wake-up, and what it transmits in Active Time and out of it. -/
def drxWakeCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, cell sCell "SCell1"), (.fact, inDrxGroup "PCell" "A"), (.fact, inDrxGroup "SCell1" "B"),
  (.fact, configured drxNonIntegerLongParam [100, 3, 0]), (.fact, drxLpwus), (.fact, configured lpwusTimer [] "A"), (.fact, configured drxCsiMask),
  (.cause, drxReconfigured true 300), (.deed, sets drxSfnCounter 1),
  (.cause, drxSfnWrap), (.deed, sets drxSfnCounter 2),
  (.cause, fromLower drxLpwusIndication), (.deed, starts lpwusTimer "A" drxAtLpwusSlot),
  (.cause, drxPdcchOccasion cRnti "PCell"), (.deed, monitors (drxPdcchFor cRnti) "PCell"),
  (.cause, drxPdcchOccasion cRnti "SCell1"),
  (.fact, drxLpwusCame),
  (.cause, drxSubframe 2 0), (.deed, starts drxOnDurationTimer "B" drxAfterSlotOffset),
  (.fact, drxDueActive "A"), (.fact, drxDueOnDuration "A"),
  (.cause, drxExpected drxFeedbackTx "PCell"), (.deed, transmits drxFeedbackTx "PCell"), (.deed, transmits drxPeriodicSrs "PCell"), (.deed, transmits drxOtherCsi "PCell"),
  (.noFact, drxDueActive "A"), (.noFact, drxDueOnDuration "A"),
  (.cause, drxExpected drxAperiodicSrs "PCell"), (.deed, transmits drxAperiodicSrs "PCell")]

/-- A UE without DRX for unicast receives broadcast and multicast, each G-RNTI and G-CS-RNTI with a DRX of its own. -/
def drxMbsCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, configured drxPtmParam [40, 3] "G-RNTI 1"), (.fact, configured drxPtmParam [80, 3] "G-RNTI 2"), (.fact, configured drxPtmParam [40, 5] "G-CS-RNTI 3"),
  (.fact, multicastMtch "G-RNTI 2"), (.fact, configured drxCfrMulticast [] "PCell"), (.fact, configured csRnti), (.fact, drxPtmProcess "PCell HARQ 3" "G-RNTI 2"), (.fact, drxPtmProcess "PCell HARQ 4" "G-CS-RNTI 3"),
  (.cause, drxPdcchOccasion "G-RNTI 1" "PCell"),
  (.cause, drxSubframe 8 3), (.deed, starts drxOnDurationPtm "G-RNTI 1" drxAfterSlotOffset), (.deed, starts drxOnDurationPtm "G-RNTI 2" drxAfterSlotOffset),
  (.cause, drxPdcchOccasion "G-RNTI 1" "PCell"), (.deed, monitors (drxPdcchFor "G-RNTI 1") "PCell"),
  (.cause, drxPdcchOccasion cRnti "PCell"), (.deed, monitors (drxPdcchFor cRnti) "PCell"),
  (.cause, drxPdcch "G-RNTI 1" "PCell" "" [drxDl]), (.deed, starts drxInactivityPtm "G-RNTI 1" drxAfterPdcch),
  (.cause, drxPdcch "G-RNTI 2" "PCell" "PCell HARQ 3" [drxDl, newTx]), (.deed, starts drxRttPtm "PCell HARQ 3" drxAfterFeedback), (.deed, starts drxRttDl "PCell HARQ 3" drxAfterFeedback), (.deed, starts drxInactivityPtm "G-RNTI 2" drxAfterPdcch),
  (.cause, expires drxRttPtm "PCell HARQ 3"), (.deed, starts drxRetxPtm "PCell HARQ 3" drxAfterExpiry),
  (.cause, drxPdcch cRnti "PCell" "PCell HARQ 3" [drxDl]), (.deed, stops drxRetxPtm "PCell HARQ 3"),
  (.cause, receivesTb "PCell" "PCell HARQ 4" configuredMulticast), (.deed, starts drxRttPtm "PCell HARQ 4" drxAfterFeedback), (.deed, starts drxRttDl "PCell HARQ 4" drxAfterFeedback),
  (.cause, receivesCe drxCommandCe [] "G-RNTI 2"), (.deed, stops drxOnDurationPtm "G-RNTI 2"), (.deed, stops drxInactivityPtm "G-RNTI 2")]

/-- A UE with DRX for unicast receives multicast for a G-RNTI without multicast DRX, while its unicast retransmission timer runs for the same HARQ process. -/
def drxMixedCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, configured drxLongParam [40, 3]), (.fact, multicastMtch "G-RNTI 2"), (.fact, configured drxCfrMulticast [] "PCell"),
  (.cause, expires drxRttDl "PCell HARQ 3"), (.deed, starts drxRetxDl "PCell HARQ 3" drxAfterExpiry),
  (.cause, drxPdcchOccasion "G-RNTI 2" "PCell"), (.deed, monitors (drxPdcchFor "G-RNTI 2") "PCell"),
  (.cause, drxPdcchOccasion cRnti "PCell"), (.deed, monitors (drxPdcchFor cRnti) "PCell"),
  (.cause, drxPdcch "G-RNTI 2" "PCell" "PCell HARQ 3" [drxDl, newTx]), (.deed, stops drxRetxDl "PCell HARQ 3"), (.deed, starts drxRttDl "PCell HARQ 3" drxAfterFeedback)]

end FiveG.Mac
