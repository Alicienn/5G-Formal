import FiveG.NrRrc.AssistRest
import FiveG.NrRrc.Story

/-! The rules on UE assistance information (38.331 5.7.4) in subjects, each with a scenario. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act)

/-- UEs that each have one thing to tell, and tell it: their messages have what they have to tell and nothing else. -/
def assistContentsScenario : List Event := siCourse
  [assistSaying (assistOnlyAsked.respected.retag []),
   assistSaying (assistSubmits.respected.retag []),
   assistSaying (assistTakesWay.respected.retag []),
   assistSaying (assistDelayTold.respected.retag []),
   assistSaying (assistReleaseTold.respected.retag []),
   assistSaying (assistConnectedOnlyAsked.respected.retag []),
   assistSaying (assistChoiceTold.respected.retag []),
   assistSaying (assistUlGapTold.respected.retag []),
   assistSaying (assistHeatTold.respected.retag []),
   assistSaying (assistDrxTold.respected.retag []),
   assistSaying (assistBandwidthTold.respected.retag []),
   assistSaying (assistCarriersTold.respected.retag []),
   assistSaying (assistLayersTold.respected.retag []),
   assistSaying (assistOffsetTold.respected.retag []),
   assistSaying (assistWakeUpTold.respected.retag []),
   assistSaying (assistOnlyServedRanges.respected.retag []),
   assistSaying (assistNotAboveActive.respected.retag []),
   assistSaying (assistNoZeroBandwidth.respected.retag []),
   assistSaying (assistDrxConsistent.respected.retag []),
   assistSaying (assistOffsetLongEnough.respected.retag [])]
def assistContentsSubject : Subject where
  title := "UEAssistanceInformation: when it is sent, its way, overheating and the preferences for power saving"
  members := [⟨assistOnlyAsked.watch⟩, ⟨assistSubmits.watch⟩, ⟨assistTakesWay.watch⟩, ⟨assistDelayTold.watch⟩, ⟨assistReleaseTold.watch⟩, ⟨assistConnectedOnlyAsked.watch⟩, ⟨assistChoiceTold.watch⟩, ⟨assistUlGapTold.watch⟩, ⟨assistHeatTold.watch⟩, ⟨assistDrxTold.watch⟩, ⟨assistBandwidthTold.watch⟩, ⟨assistCarriersTold.watch⟩, ⟨assistLayersTold.watch⟩, ⟨assistOffsetTold.watch⟩, ⟨assistWakeUpTold.watch⟩, ⟨assistOnlyServedRanges.watch⟩, ⟨assistNotAboveActive.watch⟩, ⟨assistNoZeroBandwidth.watch⟩, ⟨assistDrxConsistent.watch⟩, ⟨assistOffsetLongEnough.watch⟩]
  scenario := assistContentsScenario
  together := Or.inr (by decide +kernel)

/-- A UE in (NG)EN-DC that is overheated asks for less bandwidth on FR1. -/
def assistScgScenario : List Event := siCourse
  [assistSaying (assistScgHeatTold.respected.retag [])]
def assistScgSubject : Subject where
  title := "Overheating of a UE told for the SCG in (NG)EN-DC"
  members := [⟨assistScgHeatTold.watch⟩]
  scenario := assistScgScenario
  together := Or.inr (by decide +kernel)

/-- UEs with IDC problems, with gaps or restrictions wanted for a second subscription, and one with gaps that collide. -/
def assistConflictsScenario : List Event := siCourse
  [assistSaying (assistFreqsTold.respected.retag []),
   assistSaying (assistCombosTold.respected.retag []),
   assistSaying (assistRangesTold.respected.retag []),
   assistSaying (assistAnyBandwidth.respected.retag []),
   assistSaying (assistTdmTold.respected.retag []),
   assistSaying (assistGapsTold.respected.retag []),
   assistSaying (assistPrioritiesTold.respected.retag []),
   assistSaying (assistLeaveTold.respected.retag []),
   assistSaying (assistCellLimitsTold.respected.retag []),
   assistSaying (assistBandLimitsTold.respected.retag []),
   assistSaying (assistWithinCapability.respected.retag []),
   assistSaying (assistGapNeedsTold.respected.retag []),
   assistSaying (assistColliding.respected.retag [])]
def assistConflictsSubject : Subject where
  title := "UEAssistanceInformation: IDC problems and MUSIM"
  members := [⟨assistFreqsTold.watch⟩, ⟨assistCombosTold.watch⟩, ⟨assistRangesTold.watch⟩, ⟨assistAnyBandwidth.watch⟩, ⟨assistTdmTold.watch⟩, ⟨assistGapsTold.watch⟩, ⟨assistPrioritiesTold.watch⟩, ⟨assistLeaveTold.watch⟩, ⟨assistCellLimitsTold.watch⟩, ⟨assistBandLimitsTold.watch⟩, ⟨assistWithinCapability.watch⟩, ⟨assistGapNeedsTold.watch⟩, ⟨assistColliding.watch⟩]
  scenario := assistConflictsScenario
  together := Or.inr (by decide +kernel)

/-- UEs that each have one thing to tell of their measurements, their data or what they have configured. -/
def assistReportsScenario : List Event := siCourse
  [assistSaying (assistRlmTold.respected.retag []),
   assistSaying (assistBfdTold.respected.retag []),
   assistSaying (assistSdtTold.respected.retag []),
   assistSaying (assistPresenceTold.respected.retag []),
   assistSaying (assistDelaysTold.respected.retag []),
   assistSaying (assistFlowTimers.respected.retag []),
   assistSaying (assistTrafficTold.respected.retag []),
   assistSaying (assistTrafficConsistent.respected.retag []),
   assistSaying (assistRelaysTold.respected.retag []),
   assistSaying (assistRatioTold.respected.retag []),
   assistSaying (assistSidelinkTold.respected.retag []),
   assistSaying (assistApplicabilityTold.respected.retag []),
   assistSaying (assistCollectionTold.respected.retag []),
   assistSaying (assistLoggingTold.respected.retag []),
   assistSaying (assistLocationsTold.respected.retag [])]
def assistReportsSubject : Subject where
  title := "UEAssistanceInformation: measurements, data, traffic, relays, applicability and data collection"
  members := [⟨assistRlmTold.watch⟩, ⟨assistBfdTold.watch⟩, ⟨assistSdtTold.watch⟩, ⟨assistPresenceTold.watch⟩, ⟨assistDelaysTold.watch⟩, ⟨assistFlowTimers.watch⟩, ⟨assistTrafficTold.watch⟩, ⟨assistTrafficConsistent.watch⟩, ⟨assistRelaysTold.watch⟩, ⟨assistRatioTold.watch⟩, ⟨assistSidelinkTold.watch⟩, ⟨assistApplicabilityTold.watch⟩, ⟨assistCollectionTold.watch⟩, ⟨assistLoggingTold.watch⟩, ⟨assistLocationsTold.watch⟩]
  scenario := assistReportsScenario
  together := Or.inr (by decide +kernel)

/-- A UE whose SS-RSRP has dropped little meets the criterion; another, whose SS-RSRP has risen, moves its reference. -/
def assistStationaryScenario : List Event := siCourse
  [assistSaying (assistCriterion.respected.retag []),
   assistSaying (assistReference.respected.retag [])]
def assistStationarySubject : Subject where
  title := "Relaxed measurement criterion for a stationary UE"
  members := [⟨assistCriterion.watch⟩, ⟨assistReference.watch⟩]
  scenario := assistStationaryScenario
  together := Or.inr (by decide +kernel)

/-- A course of several networks, each with its own turn. -/
def assistNetworks (turns : List (List (FiveG.Nas.Saying × Act))) : List Event :=
  turns.zipIdx.flatMap fun (t, i) => FiveG.Nas.story (1 + 1000 * i) ("network" ++ toString i) (aNetwork ++ t ++ settling)
/-- A network that configures within what a UE told for MUSIM, one that gets no wish on the long DRX cycle, and one that has not heard of the PSIs of a flow. -/
def assistNetworkScenario : List Event := assistNetworks
  [assistSaying (assistNetworkRespects.respected.retag []),
   assistSaying (assistSilenceMeans.respected.retag []),
   assistSaying (assistAbilityUnknown.respected.retag [])]
def assistNetworkSubject : Subject where
  title := "What the network makes of UEAssistanceInformation"
  members := [⟨assistNetworkRespects.watch⟩, ⟨assistSilenceMeans.watch⟩, ⟨assistAbilityUnknown.watch⟩]
  scenario := assistNetworkScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
