import FiveG.Mac.Configured

/-! The courses of events of the subjects in `ConfiguredSubjects`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- An SPS and an MBS SPS are activated on the PCell one after the other, their occurrences are placed across the end of the SFN cycle, the SPS is deactivated and released; then the UE is in RRC_INACTIVE when a duration of the MBS SPS comes. -/
def spsCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, inTag "PCell" "TAG0"), (.fact, feedbackCell "PCell"), (.fact, known "numberOfSlotsPerFrame" 20 "PCell"),
  (.fact, configured "periodicity" [10] "SPS0"), (.fact, configured "periodicity" [5, 8] "SPS1"),
  (.cause, setsUpMbsSps "PCell" "SPS1"), (.fact, mbsSpsOf "SPS1" "PCell"),
  (.cause, dlAssignment csRnti "PCell" "PCell HARQ 0" 0 [spsActivation]), (.deed, keepsConfigured "downlink assignment" "PCell"), (.deed, initialisesConfigured configuredAssignment "PCell" "SPS0"),
  (.fact, activeConfigured configuredAssignment "SPS0" "PCell"), (.fact, initialisedAt "SPS0" [1022, 3]),
  (.deed, placesAssignment "SPS0" "PCell" 0 1022 3), (.deed, placesAssignment "SPS0" "PCell" 1 1023 3), (.deed, placesAssignment "SPS0" "PCell" 2 0 3),
  (.cause, dlAssignment (gCsRnti "1") "PCell" "PCell HARQ 1" 0 [spsActivation]), (.deed, keepsConfigured "downlink assignment" "PCell"), (.deed, initialisesConfigured configuredAssignment "PCell" "SPS1"),
  (.fact, activeConfigured configuredAssignment "SPS1" "PCell"), (.fact, initialisedAt "SPS1" [5, 0]), (.deed, placesAssignment "SPS1" "PCell" 4 5 5),
  (.cause, dlAssignment csRnti "PCell" "PCell HARQ 0" 0 [spsDeactivation]), (.deed, clears configuredAssignment "PCell"), (.noFact, activeConfigured configuredAssignment "SPS0" "PCell"),
  (.cause, fromUpper (releaseOf spsWord) "SPS0"), (.deed, releasesConfigurations "SPS0"),
  (.fact, rrcInactive), (.cause, configuredDl "PCell" "SPS1" 10 0 false)]

/-- RRC gives a multi-PUSCH configured grant Type 1 on a BWP that has one of Type 2, then one for CG-SDT on the initial BWP. The occurrences of two periods are placed, with an additional allocation; an activation of Type 2 on the SCell leaves the PCell alone, its deactivation is confirmed and then clears the grant; the first configuration is released. -/
def cgLifeCourse : List Event := story 1 "UE MAC" ([(.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, inTag "PCell" "TAG0"), (.fact, inTag "SCell1" "TAG0")] ++ exampleTypeOne.map (Saying.fact, ·) ++ [
  (.fact, configured "timeReferenceSFN" [512] "CG0"), (.fact, configured "nrofSlotsInCG-Period" [2] "CG0"), (.fact, configured "cg-nrofSlots" [2] "CG1"), (.fact, grantOfType "CG1" cgTypeTwo), (.fact, grantOnBwp "CG1" "PCell BWP 1"),
  (.cause, { verb := "receives a Timing Advance Command" }), (.deed, starts timeAlignmentTimer "TAG0"),
  (.cause, setsUpGrant cgTypeOne "PCell" "CG0" 1 2000 1), (.deed, takesReference "timeReferenceSFN" "CG0" 1536), (.deed, { keepsConfigured uplinkGrant "PCell" with value := "PCell BWP 1" }),
  (.deed, { initialisesConfigured configuredGrant "PCell" "CG0" with numbers := [143388, 140] }), (.fact, activeConfigured configuredGrant "CG0" "PCell"),
  (.deed, placesGrant "CG0" "PCell" 0 1 0 512 2 0), (.deed, placesGrant "CG0" "PCell" 0 2 0 512 3 0), (.deed, placesGrant "CG0" "PCell" 1 1 0 512 12 0),
  (.fact, grantFor "CG2" cgSdtProcedure), (.cause, setsUpGrant cgTypeOne "PCell" "CG2" 0), (.deed, { keepsConfigured uplinkGrant "PCell" with value := "PCell BWP 0" }), (.deed, initialisesConfigured configuredGrant "PCell" "CG2"),
  (.cause, ulGrantOn csRnti "PCell" "PCell HARQ 1" 0 [cgActivation]), (.deed, triggersReport cgConfirmation), (.deed, keepsConfigured uplinkGrant "PCell"), (.deed, initialisesConfigured configuredGrant "PCell"),
  (.cause, reaches additionalAllocation "CG1"), (.deed, considers configuredGrant occurring "CG1"),
  (.cause, ulGrantOn csRnti "SCell1" "SCell1 HARQ 1" 0 [cgDeactivation]), (.deed, triggersReport cgConfirmation), (.fact, pendingFact cgConfirmation), (.fact, deactivationToConfirm "CG3"),
  (.cause, txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100), (.deed, asksForCe cgConfirmationCe), (.deed, cancelsReport cgConfirmation), (.noFact, pendingFact cgConfirmation),
  (.cause, confirmationTransmitted cgConfirmationCe), (.deed, clears configuredUplinkGrants "CG3"), (.noFact, deactivationToConfirm "CG3"),
  (.cause, fromUpper (releaseOf configuredGrant) "CG0"), (.deed, releasesConfigurations "CG0"), (.deed, clears configuredUplinkGrants "CG0")])

/-- Configured grants in use: with UTO-UCI, the entity says that the next occasion is used and the second one is not, and leaves the second out; a retransmission on a configured grant with cg-RetransmissionTimer; the configured grant of mode-B reports comes and generates no MAC PDU. -/
def cgUseCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, configured "nrofBitsInUTO-UCI" [3] "CG0"), (.fact, configured cgRetxTimer [2] "CG1"), (.fact, previousUl "PCell HARQ 1" configuredGrant), (.fact, modeBGrant "CG3" "PCell" 3),
  (.cause, { verb := "receives data from upper layers" }), (.deed, determinesUse "CG0" 1 true true true), (.deed, indicatesUse "CG0" 1 true), (.deed, determinesUse "CG0" 2 false true true), (.deed, indicatesUse "CG0" 2 false),
  (.cause, grantComes "CG0"), (.deed, considers configuredGrant availableForUse "CG0"), (.deed, countsGrant "CG0"),
  (.cause, grantComes "CG0" [saidUnused]), (.omission, considers configuredGrant availableForUse "CG0"),
  (.cause, configuredUl "PCell" "CG1" 1 10 0 0 0), (.deed, toProcess grantAndRv "PCell HARQ 1"), (.deed, instructsProcess retx "PCell HARQ 1"),
  (.cause, configuredUl "PCell" "CG3" 1 12 0 0 0)]

/-- CG-SDT: the initial transmission with an SSB above the threshold, its retransmission with the same SSB, a new transmission after a PDCCH, and a Random Access procedure when no SSB is good. Then a RACH-less LTM cell switch, and a RACH-less handover that finds no good SSB. -/
def cgSsbCourse : List Event := story 1 "UE MAC" ([
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, cgSdtOngoing), (.fact, configured sdtThreshold [-10000]), (.fact, configured hoThreshold [-10000]), (.fact, ssRsrpOf 1 (-11000)), (.fact, ssRsrpOf 2 (-9000)),
  (.cause, ssbGrantComes cgSdtProcedure "CG0" [1, 2])] ++ (takesSsb "CG0" 2).map (Saying.deed, ·) ++ [(.fact, ssbOfFirst cgSdtProcedure 2), (.fact, ssbOfPrevious 2),
  (.cause, ssbGrantComes cgSdtProcedure "CG0" [1]),
  (.cause, ssbGrantComes cgSdtProcedure "CG0" [2])] ++ (takesSsb "CG0" 2).map (Saying.deed, ·) ++ [(.fact, cgSdtAnswered),
  (.cause, ssbGrantComes cgSdtProcedure "CG0" [1, 2])] ++ (takesSsb "CG0" 2).map (Saying.deed, ·) ++ [(.fact, sdtRbData),
  (.cause, measuresSsbs cgSdtProcedure [1, -11000, 2, -10000]), (.deed, initiates "PCell"), (.noFact, cgSdtOngoing), (.noFact, cgSdtAnswered),
  (.fact, rachLessLtmOngoing), (.fact, ssbOfCommand 4), (.cause, ssbGrantComes ltmCellSwitch "CG1" [3]), (.deed, considers configuredGrant notValidWord "CG1"),
  (.cause, ssbGrantComes ltmCellSwitch "CG1" [4])] ++ (takesSsb "CG1" 4).map (Saying.deed, ·) ++ [(.noFact, rachLessLtmOngoing),
  (.fact, rachLessHoOngoing), (.cause, ssbGrantComes rachLessHoName "CG2" [1]), (.cause, measuresSsbs rachLessHoName [1, -11000]), (.deed, initiates "PCell")])

/-- A cell with a supplementary uplink: a DCI moves the uplink to it; a grant that indicates a switch during a Random Access procedure is ignored. -/
def sulCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, inTag "PCell" "TAG0"), (.fact, withSul "PCell"),
  (.cause, { verb := "receives a Timing Advance Command" }), (.deed, starts timeAlignmentTimer "TAG0"),
  (.fact, sulSwitch "PCell"), (.cause, ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData]), (.deed, switchesCarrier "PCell" sul byDci), (.deed, delivers ulInfo "PCell" "PCell HARQ 0"), (.noFact, sulSwitch "PCell"),
  (.fact, raFor bySelf), (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, switchesCarrier "PCell" nul raProcedure),
  (.fact, sulSwitch "PCell"), (.cause, ulGrantOn cRnti "PCell" "PCell HARQ 0" 0 [newData]), (.deed, ignores uplinkGrant), (.noFact, sulSwitch "PCell")]

end FiveG.Mac
