import FiveG.NrRrc.SiValidity
import FiveG.NrRrc.SiBlocks

/-! The rules of 5.2.2 that a UE, or a network, respects together, each subject with a scenario. In a scenario each UE meets one or two situations; where a rule reads a table, the turn goes through the whole table. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act story starts stops expires ignores)
open FiveG.NrIdle (inRrc ntnAccess redCapUe twoRxXrUe npnCapable mbsBroadcastCapable wantsMbs inSib1)

/-- A UE in RRC_IDLE selects a cell with NTN access and takes what it lacks; a connected one wants an MBS broadcast service; an L2 U2N Remote UE asks its relay, or looks on Uu itself. -/
def siHoldingScenario : List Event := siCourse
  [siPlain (meetsInRrc "cell selection") [inRrc idleState, ntnAccess, siHolds "SIB3", siHolds "SIB4"] [siAcquires, siAcquires mib, siAcquires inSib1, siAcquires "SIB2", siAcquires "SIB19"],
   siPlain (meetsInRrc "need of system information") [inConnected, mbsBroadcastCapable, wantsMbs] [siAcquires "SIB20"],
   siPlain (meetsInRrc "need of system information") [inRrc inactiveState, remoteUe] [siTellsParent, siFromParent, siAcquires]]
def siHoldingSubject : Subject where
  title := "The system information that a UE must hold"
  members := [⟨siHoldsEssential.watch⟩, ⟨siHoldsInAnyState.watch⟩, ⟨siAcquiresUponOccasions.watch⟩, ⟨siRemoteMayUseUu.watch⟩, ⟨siRemoteMayAskParent.watch⟩]
  scenario := siHoldingScenario
  together := Or.inr (by decide +kernel)

/-- A UE stores a SIB, then a posSIB, with their contexts; another uses a stored SIB3 in a new cell, and neither SIB6 nor a SIB4 that is no longer valid; 3 hours later it deletes one; a third compares a SIB and a posSIB with the SIB1 of a cell. -/
def siStoringScenario : List Event := siCourse
  [siPlay (siAcquired "SIB2" [("valueTag", "3")]) [] siSibContext [] [siStoresSib] ++ siPlay (siAcquired "posSIB" [("areaScope", "true")]) [] siPosSibContext [] [siStoresPosSib],
   siPlain (meetsInRrc "cell re-selection") [siHolds "SIB3", siHolds "SIB6"] [siUsesStored "SIB3"] [siUsesStored "SIB6", siUsesStored "SIB4"] ++ uponCause siThreeHoursOn [siDeletesStored],
   siPlain (siAcquired inSib1 [(siPlmn, "00101"), ("cellIdentity", "9"), ("valueTag", "3")]) [] [siTakesSibAsValid, siTakesPosSibAsValid] [] [(siKept siPlmn, "00101"), (siKept "cellIdentity", "9"), (siKept "valueTag", "3")]]
def siStoringSubject : Subject where
  title := "Stored system information"
  members := [⟨siStoresSibContext.watch⟩, ⟨siStoresPosSibContext.watch⟩, ⟨siMayUseStored.watch⟩, ⟨siNoOtherStoredUse.watch⟩, ⟨siDeletesAfterThreeHours.watch⟩, ⟨siSibValidity.watch⟩, ⟨siPosSibValidity.watch⟩]
  scenario := siStoringScenario
  together := Or.inr (by decide +kernel)

/-- A UE with a long eDRX cycle sees frames start, and a Short Message; a UE capable of CMAS monitors its paging occasions and is paged for a warning; a remote UE learns of a change through its relay. -/
def siChangeScenario : List Event := siCourse
  [siPlain (siFrame 0 1024 64) [inRrc idleState, siEdrxLonger] [siPeriodStarts, siEdrxPeriodStarts] ++ uponCause (siFrame 0 1025 64) [siPeriodStarts] [siEdrxPeriodStarts] ++ uponCause (siFrame 3 1025 64) [] [siPeriodStarts] ++
     siTurn (siShortMessage [siChangeBit, siEdrxChangeBit]) [inRrc idleState, siEdrxLonger] siShortMessageCases,
   siPlay (meetsInRrc "a paging occasion") [inRrc idleState, supporting "CMAS", siSearchForBoth, siScheduled "SIB8"] (siChangeCases ++ siPwsCases) ++
     siTurn (siShortMessage [siPwsBit]) [inRrc idleState, supporting "CMAS", siSearchForBoth, siScheduled "SIB8"] siShortMessageCases,
   siPlain siRelayChange [inRrc inactiveState, remoteUe] [siUpdateFromRelay]]
def siChangeSubject : Subject where
  title := "Modification periods and notice of a change"
  members := [⟨siModificationBoundary.watch⟩, ⟨siEdrxBoundary.watch⟩, ⟨siMonitorsChange.watch⟩, ⟨siMonitorsPws.watch⟩, ⟨siRemoteUpdatedByRelay.watch⟩, ⟨siActsOnShortMessage.watch⟩]
  scenario := siChangeScenario
  together := Or.inr (by decide +kernel)

/-- A network repeats its change indication, broadcasts the update in the period that follows, and sends no indication when only posSIBs change. -/
def siNetworkChangeScenario : List Event :=
  story 1 "NW" (aNetwork ++ uponCause (meetsInRrc "coming change of system information") [siSendsChange, siRepeatsChange] ++ knowing [siIndicatedBefore] ++ uponCause siPeriodTurns [siBroadcastsUpdate] ++ uponCause siPosSibChange [] [siSendsChange] ++ settling)
def siNetworkChangeSubject : Subject where
  title := "Notice of a change by the network"
  members := [⟨siUpdateAfterIndication.watch⟩, ⟨siMayRepeatIndication.watch⟩, ⟨siNoIndicationForPosSib.watch⟩]
  scenario := siNetworkChangeScenario
  together := Or.inr (by decide +kernel)

/-- A UE in RRC_IDLE acquires the MIB, SIB1 and an SI message, whose window it places; another has to ask for SIB1; a third fails to acquire the MIB; a fourth gets the last SIB it had asked for. -/
def siAcquisitionScenario : List Event := siCourse
  [siPlay (siStartsAcquisition siOnOther) [inRrc idleState, siSib1Required, siSib1Scheduled] siMibSib1Cases ++ siTurn (siAcquired mib) [inRrc idleState] siOutcomeCases ++ siTurn (siAcquired inSib1) [inRrc idleState] siOutcomeCases ++
     siTurn (siSchedules siPosList 3 5 20 4 0) [inRrc idleState] siOccasionCases ++ [(.deed, siWindowStart 10 1), (.deed, siMapsOccasion 6 2 4)] ++ uponCause siWindowOpens [siReceivesWindow] ++ uponCause siWindowOver [siReceivesNext],
   siPlay (siStartsAcquisition siOnOther) [inRrc idleState, siSib1Required, siOdConfigStored] siMibSib1Cases, siPlay siMibFails [inRrc idleState] siOutcomeCases,
   siPlay siMessageAcquired [inConnected, siAllAsked, timerRuns t350] siMessageCases]
def siAcquisitionSubject : Subject where
  title := "Acquisition of MIB, SIB1 and SI messages"
  members := [⟨siTakesMibAndSib1.watch⟩, ⟨siFollowsAcquisition.watch⟩, ⟨siWindowPlace.watch⟩, ⟨siOccasionsBySearchSpace.watch⟩, ⟨siOccasionToSsb.watch⟩, ⟨siReceivesSiMessage.watch⟩, ⟨siAfterSiMessage.watch⟩]
  scenario := siAcquisitionScenario
  together := Or.inr (by decide +kernel)

/-- A connected UE asks for a SIB with DedicatedSIBRequest; another loses the MIB, which bars nothing for it, one in RRC_IDLE does too, which bars the cell; T430 expires, then SIB19 has come and the UE is synchronised again. -/
def siOnDemandScenario : List Event := siCourse
  [siPlay siLacksSome [inConnected, siNeedsSibOffAir, siOtherSearch, siOnDemand] siConnectedCases [] [] [{ name := dedicatedSibRequest, fields := [("requestedSIB-List", "SIB12")] }],
   siPlain siMibFails [inConnected] [] [siCellBarred, siReselectsSameFrequency], siPlain siMibFails [inRrc idleState] [siCellBarred, siReselectsSameFrequency],
   siPlain (expires t430) [inConnected, timerRuns t430] [siUplinkLost, siAcquires "SIB19"] ++ siPlain siUplinkObtained [siUplinkWasLost, siSib19Since] [siUplinkBack]]
def siOnDemandSubject : Subject where
  title := "System information on demand in RRC_CONNECTED, and what is missing"
  members := [⟨siOnDemandInConnected.watch⟩, ⟨siDedicatedRequestContent.watch⟩, ⟨siBarsWithoutEssential.watch⟩, ⟨siLosesUplink.watch⟩, ⟨siRegainsUplink.watch⟩]
  scenario := siOnDemandScenario
  together := Or.inr (by decide +kernel)

/-- A UE asks for SI messages with a preamble, gets the acknowledgement; another sends RRCSystemInfoRequest and re-selects a cell before the answer; a third asks for positioning; a fourth asks for SIB1; a fifth, in SDT, does not. -/
def siRequestScenario : List Event := siCourse
  [siPlay (siNeedsRequest siForCell) [inRrc idleState, sibHas inSib1 "si-RequestConfig", siNulChosen] (siRequestCases "si-") ++ uponCause siAcknowledged [siTakesAsked],
   siPlay (siNeedsRequest siForCell) [inRrc idleState, siRequires "2", siOffAir "2"] (siRequestCases "si-") [] [] [{ name := rrcSystemInfoRequest, fields := [("requested-SI-List", "2")] }] ++ siPlay establishmentReselection [siWaitsByMessage] siMovedCases,
   siPlay (siNeedsRequest siForPositioning) [inRrc idleState, sibHas inSib1 "posSI-RequestConfigSUL", siSulChosen] (siRequestCases "posSI-"),
   siPlay siNeedsSib1 [inRrc idleState, siOdBand, siOdEmission, siOdWidth, siNulChosen] siOdCases ++ siTurn siSib1Acknowledged [] siSib1AnswerCases,
   siPlain siNeedsSib1 [inRrc inactiveState, sdtOngoing] [] [siPreamble siNormal "sib1-RequestConfig"]]
def siRequestSubject : Subject where
  title := "Request of SI messages and of SIB1"
  members := [⟨siRequestsSiMessage.watch⟩, ⟨siRequestsPosSiMessage.watch⟩, ⟨siAcquiresWhenAcknowledged.watch⟩, ⟨siMovesWhileWaiting.watch⟩, ⟨siSystemInfoRequestContent.watch⟩, ⟨siRequestsSib1.watch⟩, ⟨siNoSib1RequestInSdt.watch⟩, ⟨siAfterSib1Request.watch⟩]
  scenario := siRequestScenario
  together := Or.inr (by decide +kernel)

/-- A RedCap UE gets a MIB that bars the cell and still takes SIB1, which bars it too; a 2Rx XR UE has to evaluate the barring; a UE with ATG access finds no cellBarredATG, and does nothing more in the cell. -/
def siBarringScenario : List Event := siCourse
  [siPlay (siAcquired mib [("cellBarred", "barred")]) [inRrc idleState, redCapUe, siSib1Scheduled] (siMibCases ++ [(storing "the acquired MIB", siAlways), (siTakesSib1, siAlways)]) ++ siTurn (siAcquired inSib1) [inRrc idleState, redCapUe, siSib1Scheduled] siSib1BarCases,
   siPlain (siAcquired inSib1 [("cellBarred2RxXR", "barred")]) [inRrc idleState, twoRxXrUe] [siEvaluatesBarring, siCellBarred, siReselectsSameFrequency],
   siPlain (siAcquired inSib1) [inRrc idleState, FiveG.NrIdle.atgAccess] [siCellBarred, siReselectsSameFrequency] (siReselectsNotAllowed :: siServingDeeds)]
def siBarringSubject : Subject where
  title := "Cells barred by the MIB or SIB1"
  members := [⟨siMibBarring.watch⟩, ⟨siMibSteps.watch⟩, ⟨siSib1Barring.watch⟩, ⟨siEvaluatesSib1Bar.watch⟩, ⟨siStopsWhenBarred.watch⟩]
  scenario := siBarringScenario
  together := Or.inr (by decide +kernel)

/-- A UE in RRC_INACTIVE camps on a cell outside its RNA, where a SIB that it needs is not broadcast, and where a feature it is configured for is not supported; a connected UE gets SIB1. -/
def siServingScenario : List Event := siCourse
  [siPlay (siAcquired inSib1 [("trackingAreaCode", "1"), ("ims-EmergencySupport", "true")]) (siFitting.tail ++ [inRrc inactiveState, siOutsideRna, siNeedsSibOffAir, siPlmnSelected, siUnsupportedFeature])
     (siRadioCases ++ siCampForwardCases ++ siCampUpdateCases ++ siFetchCases ++ siIdentityCases ++ [(siUsesUnsupported, fun _ => false)]),
   siPlay (siAcquired inSib1 [("frequencyBandList", "n78")]) [inConnected, siSibStored, siNeedsPosOffAir, siPlmnSelected] (siConnectedSib1Cases ++ siIdentityCases)]
def siServingSubject : Subject where
  title := "SIB1 of a cell that is not barred"
  members := [⟨siAppliesRadio.watch⟩, ⟨siForwardsFromSib1.watch⟩, ⟨siResumesFromSib1.watch⟩, ⟨siFetchesAfterSib1.watch⟩, ⟨siIdentitiesOfCell.watch⟩, ⟨siNotUsingUnsupported.watch⟩, ⟨siSib1InConnected.watch⟩]
  scenario := siServingScenario
  together := Or.inr (by decide +kernel)

/-- A UE in RRC_IDLE acquires SIB2, SIB4, SIB6, SIB7, SIB8 and SIB9, one after the other. -/
def siBlocksScenario : List Event := siCourse
  [siPlay (siAcquired "SIB2") [inRrc idleState, siListEmission, siPmaxThere] siPowerCases ++ siPlay (siAcquired "SIB4") [timerRuns t331] [(actsAs "5.7.8.1a", siAlways)] ++
     siTurn (siAcquired "SIB6") [] siPassCases,
   siPlay (siAcquired "SIB4") [inRrc idleState, siListEmission] siCarrierCases, siPlay (siAcquired "SIB7" [(siMessageId, "4352"), (siSerial, "1")]) [] siSib7Cases, siPlay (siAcquired "SIB8") [siWarningComplete] siSib8Cases,
   siPlay (siAcquired "SIB9" [("referenceTimeInfo", present), (siEvent, "5")]) [siEventAsked] (siSib9Cases ++ [(actsAs "5.7.1.3", siAlways), (ignores "all further referenceTimeInfo in SIB9", fun _ => false)])]
def siBlocksSubject : Subject where
  title := "SIB2, SIB4, warnings, SIB9 and the blocks passed on"
  members := [⟨siPowerFromSib2.watch⟩, ⟨siIdleMeasurementsUpdate.watch⟩, ⟨siPassesOn.watch⟩, ⟨siPowerFromSib4.watch⟩, ⟨siSib7Warning.watch⟩, ⟨siSib8Warning.watch⟩, ⟨siMayUseReferenceTime.watch⟩, ⟨siKeepsHearingTime.watch⟩, ⟨siClockQuality.watch⟩]
  scenario := siBlocksScenario
  together := Or.inr (by decide +kernel)

/-- A remote UE gets the last segment of SIB12 and receives sidelink communication; another gets SIB23 and transmits SL-PRS; then it changes cell, and 3 hours pass without a whole block; a third gets SIB19 in an NTN cell, then SIB26. -/
def siSegmentsScenario : List Event := siCourse
  [siPlay (siAcquired "SIB12" [("sl-FreqInfoList", present), (siRelayTimers, present)]) [siBlockWhole, siListens12, remoteUe] (siSegmentCases ++ siSib12Cases ++ siTimerCases),
   siPlay (siAcquired "SIB23" [("sl-PosFreqInfoList", present)]) [siBlockWhole, siSendsPrs] (siSegmentCases ++ siSib23Cases) ++ uponCause establishmentSelection (siSegmented.map fun b => discarding ("stored segments of " ++ b)) ++
     uponCause (siIncompleteFor3Hours "SIB17") [siStaleSegments],
   siPlain (siAcquired "SIB19") [inConnected, FiveG.NrIdle.onNtnCell] [starts t430, siT430Value] ++ uponCause (siAcquired "SIB26") siSib26Deeds]
def siSegmentsSubject : Subject where
  title := "Blocks in segments, SIB12, SIB19, SIB23 and SIB26"
  members := [⟨siSegments.watch⟩, ⟨siDropsSegmentsInNewCell.watch⟩, ⟨siDropsStaleSegments.watch⟩, ⟨siUsesSib12.watch⟩, ⟨siRemoteTimers.watch⟩, ⟨siUsesSib23.watch⟩, ⟨siStartsT430.watch⟩, ⟨siKeepsSib26.watch⟩]
  scenario := siSegmentsScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
