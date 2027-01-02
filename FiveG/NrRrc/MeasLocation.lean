import FiveG.NrRrc.MeasTriggering

/-! The location measurement indication (38.331 5.5.6), and the scaling of timeToTrigger with the speed of the UE (38.331 5.5.7.1).

A turn of 5.5.6 starts when upper layers say that a kind of measurement starts or stops, `measUpperStarts` or `measUpperStops`. What the UE has of measurement gaps at that moment is said by facts before it. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

/-! ## When the UE asks for gaps, and when it says that it no longer needs them -/

/-- The three operations of 5.5.6: the RSTD for E-UTRA, the PRS for NR, the detection of the subframe and slot timing of E-UTRA. -/
def measRstd := "RSTD measurements towards E-UTRA"
def measPrs := "positioning measurements towards NR"
def measFineTiming := "subframe and slot timing detection towards E-UTRA"
def measPlacings : List String := [measRstd, measPrs, measFineTiming]
def measUpperStarts (what : String) : Act := meetsInRrc "start indicated by upper layers" what
def measUpperStops (what : String) : Act := meetsInRrc "stop indicated by upper layers" what
/-- Cause: the gaps that the network gave are not sufficient for a frequency of the target RAT, and the UE repeats its indication in the same PCell. No rule here judges this turn. -/
def measAsksAgain := meetsInRrc "gaps given after the location measurement indication insufficient"
/-- Facts. The UE needs measurement gaps for the operation. The gaps that it has configured, if any, are sufficient for it. Preconfigured gaps for positioning are configured. One of them is sufficient once activated, in the judgment of the UE. One of them is activated. The UE triggered the MAC CE that asks for the activation of gaps. A gap used for positioning is configured, which is not an activated preconfigured gap for positioning. -/
def measNeedsGaps := fact "requiring measurement gaps for the location measurements"
def measGapsEnough := fact "with configured measurement gaps sufficient for the location measurements"
def measPosGaps := configuredWith "preconfigured measurement gaps for positioning"
def measPosRequest := configuredWith "posMG-Request"
def measPosEnough := fact "with a preconfigured measurement gap for positioning sufficient when activated"
def measPosActivated := fact "with an activated preconfigured measurement gap for positioning"
def measAskedByMac := fact "with a triggered UL MAC CE for the activation of measurement gaps for positioning"
def measOtherPosGap := configuredWith "measurement gap used for positioning, other than the activated preconfigured one"

/-- Deeds: what the UE tells its lower layers to do as 38.321 says. -/
def measTellsLower (what : String) : Act := { verb := "makes lower layers carry out", name := what }
def measAsksGap := measTellsLower "request by UL MAC CE for the activation of a measurement gap"
def measCancelsAsking := measTellsLower "cancellation of the UL MAC CE for the activation of a measurement gap"
def measStopsGaps := measTellsLower "deactivation of all the activated measurement gaps for positioning"
/-- Deeds: the UE initiates the procedure of 5.5.6.3 to indicate a start, or a stop. -/
def measIndicates (way : String) : Act := initiates "5.5.6.3" way
def measStarting (x : RrcDeed []) : Bool := measPlacings.any fun p => x.after (measUpperStarts p)
def measStopping (x : RrcDeed []) : Bool := measPlacings.any fun p => x.after (measUpperStops p)
def measLacksGaps (x : RrcDeed []) : Bool := measStarting x && x.is measNeedsGaps && x.isNot measGapsEnough
def measByMac (x : RrcDeed []) : Bool := x.is measPosGaps && x.is measPosRequest && x.is measPosEnough
def measIndicationCases : List (Act × SiCase) :=
  [(measAsksGap, fun x => measLacksGaps x && measByMac x), (measIndicates "start", fun x => measLacksGaps x && !measByMac x),
   (measCancelsAsking, fun x => measStopping x && x.isNot measPosActivated && x.is measAskedByMac), (measStopsGaps, fun x => measStopping x && x.is measPosActivated), (measIndicates "stop", fun x => measStopping x && x.is measOtherPosGap)]
/-- When upper layers say that location measurements towards E-UTRA or NR start, or the detection of the subframe and slot timing of E-UTRA, and the UE needs measurement gaps for it while none is configured or those that are do not suffice: if preconfigured gaps for positioning and posMG-Request are configured, and the UE considers that one of these gaps would be sufficient once activated, the UE makes lower layers ask for the activation of a gap by a MAC CE; otherwise it initiates the procedure of 5.5.6.3 to indicate a start.
    When upper layers say that one of these operations stops: if no preconfigured gap for positioning is activated and the UE had triggered this MAC CE, it makes lower layers cancel it; if one is activated, it makes them deactivate all the activated gaps for positioning. Besides, if a gap used for positioning is configured that is not the activated preconfigured one, it initiates the procedure of 5.5.6.3 to indicate a stop.
    It does none of these on another occasion. The repetition of the indication when the gaps given are insufficient is not judged, nor anything before AS security. -/
abbrev measLocationGaps : Rule (RrcDeed (measIndicationCases.map (·.1))) where
  sources := [⟨"38.331", "5.5.6.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is asSecurityOn ∧ x.after measAsksAgain = false
  demands x := x.done = siDue x measIndicationCases
  respected := siOn (measUpperStarts measPrs) (measIndicates "start") [asSecurityOn, measNeedsGaps, measPosGaps, measPosEnough]
  broken := siOn (measUpperStarts measPrs) (measIndicates "start") [asSecurityOn, measNeedsGaps, measGapsEnough]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measLocationGaps.watch : Watch measLocationGaps where read := rrcDeeds (measIndicationCases.map (·.1))

/-- The UE does not initiate the location measurement indication, and does not submit its message, before AS security is activated. -/
abbrev measLocationSecured : Rule (RrcDeed [initiates "5.5.6.3" "start", initiates "5.5.6.3" "stop", submission locationMeasurementIndication]) where
  sources := [⟨"38.331", "5.5.6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot asSecurityOn
  demands x := x.done = false
  respected := siOn (measUpperStarts measPrs) (measIndicates "start") [measNeedsGaps] false
  broken := siOn (measUpperStarts measPrs) (measIndicates "start") [measNeedsGaps]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measLocationSecured.watch : Watch measLocationSecured where read := rrcDeeds [initiates "5.5.6.3" "start", initiates "5.5.6.3" "stop", submission locationMeasurementIndication]

/-! ## The message -/

/-- The operation that upper layers started, with the choice of measurementIndication for it. -/
def measIndications : List (String × String) := [(measRstd, "eutra-RSTD"), (measPrs, "nr-PRS-Measurement"), (measFineTiming, "eutra-FineTimingDetection")]
def measIndicationOf {l : List Act} (x : RrcDeed l) : Option String :=
  if measPlacings.any fun p => x.after (measUpperStops p) then some "release" else (measIndications.find? fun p => x.after (measUpperStarts p.1)).map (·.2)
def measIndicatesNow {l : List Act} (x : RrcDeed l) : Bool := x.didEarlier (measIndicates "start") || x.didEarlier (measIndicates "stop")
/-- The stored value that has the information of upper layers on the measurements, and the field of the message that has it. -/
def measUpperInfo := "information of upper layers on the location measurements"
/-- Once the UE has initiated the procedure of 5.5.6.3, it submits a LocationMeasurementIndication to lower layers. Its measurementIndication is, for a start, eutra-RSTD for RSTD measurements towards E-UTRA and nr-PRS-Measurement for positioning measurements towards NR, each with the information received from upper layers, and eutra-FineTimingDetection for the detection of the subframe and slot timing; for a stop, release. It does not submit this message when it has not initiated the procedure. -/
abbrev measLocationMessage : Rule (RrcDeed [submission locationMeasurementIndication]) where
  sources := [⟨"38.331", "5.5.6.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is asSecurityOn ∧ x.after measAsksAgain = false
  demands x := if measIndicatesNow x then x.done = true ∧ x.sent.get "measurementIndication" = measIndicationOf x ∧ (["eutra-RSTD", "nr-PRS-Measurement"].any (x.sent.says "measurementIndication") = true → x.sent.get measUpperInfo = x.value measUpperInfo) else x.done = false
  respected := siWithValues (measAt (measUpperStarts measPrs) (submitsRrc { name := locationMeasurementIndication, fields := [("measurementIndication", "nr-PRS-Measurement"), (measUpperInfo, "a")] }) [asSecurityOn] true [measIndicates "start"]) [(measUpperInfo, "a")]
  broken := measAt (measUpperStops measFineTiming) (submitsRrc { name := locationMeasurementIndication, fields := [("measurementIndication", "eutra-FineTimingDetection")] }) [asSecurityOn] true [measIndicates "stop"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measLocationMessage.watch : Watch measLocationMessage where read := rrcDeeds [submission locationMeasurementIndication]

/-! ## The speed of the UE -/

/-- Fact: the speedStatePars of the VarMeasConfig of this cell group, with the scale factors of the time to trigger. -/
def measSpeedKind := "speedStatePars"
def measSpeed (group high medium : String) : Act := measHolds measSpeedKind group [("sf-High", high), ("sf-Medium", medium)] []
/-- Facts: the mobility state that the UE detected. In neither, its state is normal. -/
def measHighSpeed := fact "in high mobility state, as detected in RRC_CONNECTED"
def measMediumSpeed := fact "in medium mobility state, as detected in RRC_CONNECTED"
/-- Cause: the UE determines its mobility state for the speedStatePars of this cell group. -/
def measSpeedTime (group : String) : Act := meetsInRrc "time to determine the mobility state for speedStatePars" group
def measSpeedDetection := "mobility state detection of 38.304"
/-- Deed: the UE performs this detection, counting these changes of cell, with these parameters. -/
def measDetectsSpeed (group counted parameters : String) : Act := rcfAct measSpeedDetection group [("counted", counted), ("parameters", parameters)]
/-- A UE with speedStatePars in VarMeasConfig detects its mobility state as 38.304 says, with two changes: it counts handovers, and not cell reselections, and it takes the parameters for RRC_CONNECTED that are in speedStatePars. -/
abbrev measSpeedDetected : Rule (RrcDeed [rcfKind measSpeedDetection]) where
  sources := [⟨"38.331", "5.5.7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is inConnected ∧ x.after (measSpeedTime x.cause.value) ∧ measHas x measSpeedKind x.cause.value
  demands x := x.done = ((rcfEntry x).get "counted" == some "handovers" && (rcfEntry x).get "parameters" == some "speedStatePars of VarMeasConfig")
  respected := siOn (measSpeedTime "MCG") (measDetectsSpeed "MCG" "handovers" "speedStatePars of VarMeasConfig") [inConnected, measSpeed "MCG" "oDot5" "oDot75"]
  broken := siOn (measSpeedTime "MCG") (measDetectsSpeed "MCG" "cell reselections" "speedStatePars of VarMeasConfig") [inConnected, measSpeed "MCG" "oDot5" "oDot75"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measSpeedDetected.watch : Watch measSpeedDetected where read := rrcDeeds [rcfKind measSpeedDetection]

/-- The scale factors, in hundredths. -/
def measScales : List (String × Nat) := [("oDot25", 25), ("oDot5", 50), ("oDot75", 75), ("lDot0", 100)]
def measScaleOf {l : List Act} (x : RrcDeed l) : Option Nat :=
  let s := measHeld x measSpeedKind (measGroup x.cause.value)
  let named (f : String) : Option Nat := (s.get f).bind fun v => (measScales.find? (·.1 == v)).map (·.2)
  if x.is measHighSpeed then named "sf-High" else if x.is measMediumSpeed then named "sf-Medium" else some 100
def measWaiting := "timeToTrigger applied to an event"
/-- Deed: for this measId the UE applies this time to trigger, in hundredths of a millisecond. -/
def measWaits (id : String) (hundredths : Nat) : Act := rcfAct measWaiting id [] [("hundredths of ms", hundredths)]
/-- In the evaluation of an event the UE applies the timeToTrigger of the report configuration, multiplied by sf-High in high mobility state, by sf-Medium in medium mobility state, both of the speedStatePars of VarMeasConfig, and without scaling in another state. It applies no other time. -/
abbrev measTimeScaled : Rule (RrcDeed [rcfKind measWaiting]) where
  sources := [⟨"38.331", "5.5.7.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measEvaluating x ∧ (rcfEntry x).name = x.cause.value ∧ ((measReportOf x x.cause.value).number "timeToTrigger").isSome = true ∧ (measScaleOf x).isSome = true
  demands x := x.done = ((rcfEntry x).number "hundredths of ms" == some (((measReportOf x x.cause.value).number "timeToTrigger").getD 0 * (measScaleOf x).getD 0))
  respected := siOn (measEvaluates "MCG 3") (measWaits "MCG 3" 16000) [measHighSpeed, measSpeed "MCG" "oDot5" "oDot75", reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("eventId", "eventA3")] [("timeToTrigger", 320)]]
  broken := siOn (measEvaluates "MCG 3") (measWaits "MCG 3" 16000) [measSpeed "MCG" "oDot5" "oDot75", reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("eventId", "eventA3")] [("timeToTrigger", 320)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measTimeScaled.watch : Watch measTimeScaled where read := rrcDeeds [rcfKind measWaiting]

/-! ## The subjects -/

/-- A UE starts to measure the PRS without gaps, and stops with a gap activated; before AS security, it says nothing. -/
def measLocationScenario : List Event :=
  let prs := submitsRrc { name := locationMeasurementIndication, fields := [("measurementIndication", "nr-PRS-Measurement"), (measUpperInfo, "a")] }
  let over := submitsRrc { name := locationMeasurementIndication, fields := [("measurementIndication", "release")] }
  siCourse
  [siPlain (measUpperStarts measPrs) [measNeedsGaps] [] [measIndicates "start", submission locationMeasurementIndication],
   siPlain (measUpperStarts measPrs) [asSecurityOn, measNeedsGaps] [measIndicates "start", prs] [measAsksGap] [(measUpperInfo, "a")],
   siPlain (measUpperStops measPrs) [asSecurityOn, measPosActivated, measOtherPosGap] [measStopsGaps, measIndicates "stop", over] [measCancelsAsking]]
def measLocationSubject : Subject where
  title := "Location measurement indication"
  members := [⟨measLocationGaps.watch⟩, ⟨measLocationSecured.watch⟩, ⟨measLocationMessage.watch⟩]
  scenario := measLocationScenario
  together := Or.inr (by decide +kernel)

/-- A UE in high mobility state detects it, and waits half of the time to trigger. -/
def measSpeedScenario : List Event := siCourse
  [siPlain (measSpeedTime "MCG") [inConnected, measSpeed "MCG" "oDot5" "oDot75"] [measDetectsSpeed "MCG" "handovers" "speedStatePars of VarMeasConfig"],
   siPlain (measEvaluates "MCG 3") [measHighSpeed, measSpeed "MCG" "oDot5" "oDot75", reconfMeasId "MCG 3" "MCG 1" "MCG 2", measReport "MCG 1" [("eventId", "eventA3")] [("timeToTrigger", 320)]] [measWaits "MCG 3" 16000]]
def measSpeedSubject : Subject where
  title := "Time to trigger and speed of the UE"
  members := [⟨measSpeedDetected.watch⟩, ⟨measTimeScaled.watch⟩]
  scenario := measSpeedScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
