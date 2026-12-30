import FiveG.Mac.AccessDetails
import FiveG.Mac.Subjects

/-! Subjects of the rules of `AccessDetails.lean`, each with a course of events where all its members are at work. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- An SI request on the PCell with an association period configured, then a 2-step procedure with contention-free resources for an SSB. -/
def occasionCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, raFor forSiRequest), (.fact, configured "ra-AssociationPeriodIndex" [2]), (.fact, configured "si-RequestPeriod" [4]),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, performs "5.1.2"), (.deed, selects ssb "" [0]), (.deed, selects prachOccasion "" (periodOccasion (occasionAt 0 0 1 1 0 3 0) 2 true)),
  (.deed, transmitPreamble "RO" 31 8 (-10200)),
  (.noFact, raFor forSiRequest), (.fact, raFor byRrc), (.fact, configured "msgA-PUSCH-Resource-Index" [1] (beamKey ssb 1)),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, performs "5.1.2a"), (.deed, selects ssb "" [1]), (.deed, setsIndex 7 false), (.deed, selects prachOccasion "" (occasionAt 0 1 1 1 0 4 0)),
  (.deed, selects pusch "" (cfraOccasion 4 1)), (.deed, deliversGrant)]

def occasionSubject : Subject where
  title := "PRACH occasion of a request in its association period, and PUSCH occasion of a contention-free MSGA"
  members := [⟨occasionInPeriod.watch⟩, ⟨cfraPuschOccasion.watch⟩]
  scenario := occasionCourse
  together := Or.inr (by decide +kernel)

/-- A Random Access Response window ends unanswered with sbfd-RACH-DualConfig: the RO type changes, and the step of the second set applies. -/
def roReinitCourse : List Event := story 1 "UE MAC" (fourStepStart 2 [1] [(.fact, configured "sbfd-RACH-DualConfig"), (.fact, configured "powerRampingStep" [300] "second")] ++ [
  (.cause, expires raResponseWindow), (.deed, considers rarReception notSuccessful), (.deed, sets preambleTransmissionCounter 2),
  (.deed, setsTo roType secondRo), (.deed, selects resourceSet "second"), (.deed, sets previousRoTypeStep 200), (.deed, sets rampingStep 300), (.deed, sets scalingFactorBi 100), (.deed, sets powerOffsetRoType 0),
  (.deed, selects backoffTime "" [0]), (.deed, performs "5.1.2")])

def roReinitSubject : Subject where
  title := "Variables after a change of RO type"
  members := [⟨roTypeReinit.watch⟩, ⟨roTypeChange.watch⟩]
  scenario := roReinitCourse
  together := Or.inr (by decide +kernel)

/-- A contention-based SI request: the Random Access Response starts the timeAlignmentTimer, the contention resolution succeeds, and the timer stops after the HARQ feedback. -/
def siStopCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, inTag "PCell" "TAG0"), (.fact, ptag "TAG0"), (.fact, raFor forSiRequest), (.fact, raFor forCcch), (.fact, ccchSdu 77), (.fact, ntaMaintained "TAG0"),
  (.cause, raTriggered), (.deed, initiates "PCell"), (.deed, setsIndex 5 true), (.deed, transmitPreamble "RO" 15 5 (-10200)),
  (.cause, pdcch raRnti "PCell" false true), (.cause, receivesPdu [2, 5, 4660, 12]), (.deed, considers rarReception successful), (.deed, processes 12), (.deed, appliesTa "TAG0" [12]), (.deed, starts timeAlignmentTimer "TAG0"),
  (.deed, starts contentionResolutionTimer "" afterMsg3),
  (.cause, pdcch tcRnti "PCell" false true), (.cause, receivesPdu [5, 77, 0, 0]), (.deed, stops contentionResolutionTimer), (.deed, considers contentionResolution successful), (.deed, sendsHarqFeedback),
  (.deed, stops timeAlignmentTimer "TAG0")]

def siStopSubject : Subject where
  title := "Stop of the timeAlignmentTimer after an SI request"
  members := [⟨tatStopAfterFeedback.watch⟩, ⟨taAfterContention.watch⟩]
  scenario := siStopCourse
  together := Or.inr (by decide +kernel)

/-- A PCell with the multi-panel SDM scheme and two TAGs, both aligned, sends a PUSCH. -/
def sdmCourse : List Event := story 1 "UE MAC" [
  (.fact, macEntity), (.fact, cell spCell "PCell"), (.fact, inTag "PCell" "TAG0"), (.fact, inTag "PCell" "TAG1"), (.fact, ptag "TAG0"), (.fact, configured "multipanelSchemeSDM" [] "PCell"),
  (.fact, sdmFirstTag "PCell" "TAG0"), (.fact, sdmSecondTag "PCell" "TAG1"),
  (.cause, receivesCe taCommand [20] "TAG0"), (.deed, starts timeAlignmentTimer "TAG0"), (.cause, receivesCe taCommand [20] "TAG1"), (.deed, starts timeAlignmentTimer "TAG1"),
  (.cause, { verb := "receives an uplink grant" }), (.deed, transmits pusch "PCell" "TAG0"), (.deed, transmits pusch "PCell" "TAG1")]

def sdmSubject : Subject where
  title := "PUSCH of the multi-panel SDM scheme"
  members := [⟨sdmNeedsAlignment.watch⟩, ⟨uplinkNeedsAlignment.watch⟩]
  scenario := sdmCourse
  together := Or.inr (by decide +kernel)

end FiveG.Mac
