import FiveG.NrIdle.Reading

/-! Which measurements the UE has to make or may relax, as far as no level is needed (38.304 5.2.4.2, 5.2.4.3.0, 5.2.4.12). -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Nas

/-- If t-Service of the serving cell is in SIB19 and the UE supports time-based measurement initiation, it performs intra-frequency, inter-frequency or inter-RAT measurements before the t-Service, whatever the distance and the level of the serving cell. -/
abbrev measuresBeforeEndOfService : Rule (IdleDeed [measuresBeforeTService]) where
  sources := [⟨"38.304", "5.2.4.2"⟩, ⟨"38.304", "5.2.4.7.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is tServicePresent ∧ x.is supportsTimeBasedMeasurement
  demands x := x.done = true
  respected := { deed := measuresBeforeTService, known := [supportsTimeBasedMeasurement, tServicePresent] }
  broken := { deed := measuresBeforeTService, done := false, known := [supportsTimeBasedMeasurement, tServicePresent] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measuresBeforeEndOfService.watch : Watch measuresBeforeEndOfService where read := occasions [measuresBeforeTService]

/-- The UE may relax its measurements further as 5.2.4.9 says, if it supports it and relaxedMeasurement is in SIB2. If it supports LP-WUS, it may relax serving and neighbouring cell measurements as 5.2.4.12.1 says if relaxedMeasurementForServingAndNeighboringCell is in SIB2, and offload those of the serving cell as 5.2.4.12.3 says if offloadMeasurementForServingCell is. -/
abbrev mayRelaxOrOffload : Rule (IdleDeed [relaxesAs5249, relaxesAs52412, offloadsAs52412]) where
  sources := [⟨"38.304", "5.2.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := ((x.deed = relaxesAs5249) ∧ x.is supportsRelaxedMeasurement ∧ x.is relaxedMeasurementPresent) ∨ ((x.deed = relaxesAs52412) ∧ x.is supportsLpWus ∧ x.is relaxedServingPresent) ∨ ((x.deed = offloadsAs52412) ∧ x.is supportsLpWus ∧ x.is offloadPresent)
  demands x := x.done = true
  respected := { deed := relaxesAs5249, known := [supportsRelaxedMeasurement, relaxedMeasurementPresent] }
  broken := { deed := relaxesAs5249, done := false, known := [supportsRelaxedMeasurement, relaxedMeasurementPresent] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRelaxOrOffload.watch : Watch mayRelaxOrOffload where read := occasions [relaxesAs5249, relaxesAs52412, offloadsAs52412]

/-- An Aerial UE within an altitude range of ssb-ToMeasureAltitudeBasedList may prioritize the measurements on the SSBs that the list gives for this range. -/
abbrev mayPrioritizeListedSsbs : Rule (IdleDeed [prioritizesAltitudeSsbs]) where
  sources := [⟨"38.304", "5.2.4.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is aerialUe ∧ x.is altitudeListConfigured ∧ x.is withinListedAltitude ∧ x.is ssbListedForAltitude
  demands x := x.done = true
  respected := { deed := prioritizesAltitudeSsbs, known := [aerialUe, altitudeListConfigured, withinListedAltitude, ssbListedForAltitude] }
  broken := { deed := prioritizesAltitudeSsbs, done := false, known := [aerialUe, altitudeListConfigured, withinListedAltitude, ssbListedForAltitude] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayPrioritizeListedSsbs.watch : Watch mayPrioritizeListedSsbs where read := occasions [prioritizesAltitudeSsbs]

/-- If ssb-ToMeasureAltitudeBasedList is configured for the frequency, an Aerial UE measures on all SS-blocks within an altitude range for which the list gives no SSBs, and applies ssb-ToMeasure without suffix outside all the ranges. -/
abbrev ssbsOtherwise : Rule (IdleDeed [measuresAllSsbs, usesOrdinarySsbList]) where
  sources := [⟨"38.304", "5.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is aerialUe ∧ x.is altitudeListConfigured ∧ (((x.deed = measuresAllSsbs) ∧ x.is withinListedAltitude ∧ ¬ x.is ssbListedForAltitude) ∨ ((x.deed = usesOrdinarySsbList) ∧ ¬ x.is withinListedAltitude))
  demands x := x.done = true
  respected := { deed := usesOrdinarySsbList, known := [aerialUe, altitudeListConfigured] }
  broken := { deed := usesOrdinarySsbList, done := false, known := [aerialUe, altitudeListConfigured] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ssbsOtherwise.watch : Watch ssbsOtherwise where read := occasions [measuresAllSsbs, usesOrdinarySsbList]

/-- The UE determines its mobility state if TCRmax, NCR_H, NCR_M, TCRmaxHyst and cellEquivalentSize are broadcast for the serving cell, and only then. -/
abbrev mobilityIsDetermined : Rule (IdleDeed [determinesMobility]) where
  sources := [⟨"38.304", "5.2.4.3.0"⟩]
  strength := .must
  actors := ["UE"]
  applies _ := True
  demands x := x.done = true ↔ x.is mobilityParametersBroadcast
  respected := { deed := determinesMobility, known := [mobilityParametersBroadcast] }
  broken := { deed := determinesMobility }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mobilityIsDetermined.watch : Watch mobilityIsDetermined where read := occasions [determinesMobility]

/-- absThreshSS-BlocksConsolidation and nrofSS-BlocksToAverage are read from the serving cell: those of SIB2 for the serving frequency, those of SIB4 for the corresponding inter-frequency. -/
abbrev beamParametersOfTheFrequency : Rule (IdleDeed [beamParametersFromSib2, beamParametersFromSib4]) where
  sources := [⟨"38.304", "5.2.4.7.0"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.done = true ∧ (x.is aboutIntraFrequency ∨ x.is aboutInterFrequency)
  demands x := if x.deed = beamParametersFromSib2 then x.is aboutIntraFrequency else x.is aboutInterFrequency
  respected := { deed := beamParametersFromSib2, known := [aboutIntraFrequency] }
  broken := { deed := beamParametersFromSib2, known := [aboutInterFrequency] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def beamParametersOfTheFrequency.watch : Watch beamParametersOfTheFrequency where read := occasions [beamParametersFromSib2, beamParametersFromSib4]

/-- To support manual CAG selection, the UE reports the available CAG-IDs with their PLMNs when NAS requests it. What the report says of each is in `manualSelectionReport`. -/
abbrev reportsCagsOnRequest : Rule (IdleDeed [reportsAvailableCags]) where
  sources := [⟨"38.304", "5.1.1.2"⟩, ⟨"38.304", "4.1"⟩]
  strength := .must
  actors := ["AS"]
  applies x := x.is cagsRequested ∧ x.is cagsFound
  demands x := x.done = true
  respected := { deed := reportsAvailableCags, known := [cagsRequested, cagsFound] }
  broken := { deed := reportsAvailableCags, done := false, known := [cagsRequested, cagsFound] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportsCagsOnRequest.watch : Watch reportsCagsOnRequest where read := occasions [reportsAvailableCags]

/-- If the UE supports LR measurements based on LP-SS and on SSB, and thresholds are configured for both, it may choose either for the criteria of relaxation and offloading, and for the entry and exit conditions of LP-WUS monitoring. -/
abbrev mayChooseLrSignal : Rule (IdleDeed [usesLpSs, usesSsbOnLr]) where
  sources := [⟨"38.304", "5.2.4.12.2"⟩, ⟨"38.304", "5.2.4.12.4"⟩, ⟨"38.304", "7.5.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is bothTypesConfigured
  demands x := x.done = true
  respected := { deed := usesLpSs, known := [bothTypesConfigured] }
  broken := { deed := usesLpSs, done := false, known := [bothTypesConfigured] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayChooseLrSignal.watch : Watch mayChooseLrSignal where read := occasions [usesLpSs, usesSsbOnLr]

/-- The UE may evaluate the low mobility criterion for LP-WUS on MR or on LR. -/
abbrev mayChooseMrOrLr : Rule (IdleDeed [lowMobilityOnMr, lowMobilityOnLr]) where
  sources := [⟨"38.304", "5.2.4.12.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := ¬ (x.is relaxationEntryFulfilled ∧ x.is lrAvailable)
  demands x := x.done = true
  respected := { deed := lowMobilityOnMr }
  broken := { deed := lowMobilityOnMr, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayChooseMrOrLr.watch : Watch mayChooseMrOrLr where read := occasions [lowMobilityOnMr, lowMobilityOnLr]

/-- When the entry condition for serving cell and further neighbouring cell measurement relaxation is fulfilled and measurements on LR are available, the UE uses LR measurements for the low mobility criterion for LP-WUS. -/
abbrev usesLrWhenRelaxed : Rule (IdleDeed [lowMobilityOnMr, lowMobilityOnLr]) where
  sources := [⟨"38.304", "5.2.4.12.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is relaxationEntryFulfilled ∧ x.is lrAvailable
  demands x := x.done = true ↔ (x.deed = lowMobilityOnLr)
  respected := { deed := lowMobilityOnLr, known := [relaxationEntryFulfilled, lrAvailable] }
  broken := { deed := lowMobilityOnMr, known := [relaxationEntryFulfilled, lrAvailable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesLrWhenRelaxed.watch : Watch usesLrWhenRelaxed where read := occasions [lowMobilityOnMr, lowMobilityOnLr]

/-- One UE for each rule above: an occasion for the rule, and what the UE makes of it. -/
def measurementOptionsScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, supportsTimeBasedMeasurement), (.fact, tServicePresent), (.deed, measuresBeforeTService)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, supportsRelaxedMeasurement), (.fact, relaxedMeasurementPresent), (.deed, relaxesAs5249)] ++
  story 9 "ue 3" [(.fact, isUe), (.fact, aerialUe), (.fact, altitudeListConfigured), (.fact, withinListedAltitude), (.fact, ssbListedForAltitude), (.deed, prioritizesAltitudeSsbs)] ++
  story 15 "ue 4" [(.fact, isUe), (.fact, aerialUe), (.fact, altitudeListConfigured), (.deed, usesOrdinarySsbList)] ++
  story 19 "ue 5" [(.fact, isUe), (.fact, mobilityParametersBroadcast), (.deed, determinesMobility)] ++
  story 22 "ue 6" [(.fact, isUe), (.fact, bothTypesConfigured), (.deed, usesLpSs)] ++
  story 25 "ue 7" [(.fact, isUe), (.deed, lowMobilityOnMr)] ++
  story 27 "ue 8" [(.fact, isUe), (.fact, relaxationEntryFulfilled), (.fact, lrAvailable), (.deed, lowMobilityOnLr)] ++
  story 31 "ue 9" [(.fact, isUe), (.fact, aboutInterFrequency), (.deed, beamParametersFromSib4)] ++
  story 34 "ue 10" [(.fact, isUe), (.fact, cagsFound), (.cause, cagsRequested), (.deed, reportsAvailableCags)]

def measurementOptionsSubject : Subject where
  title := "38.304: options and duties in measurements"
  members := [⟨measuresBeforeEndOfService.watch⟩, ⟨mayRelaxOrOffload.watch⟩, ⟨mayPrioritizeListedSsbs.watch⟩, ⟨ssbsOtherwise.watch⟩,
    ⟨mobilityIsDetermined.watch⟩, ⟨mayChooseLrSignal.watch⟩, ⟨mayChooseMrOrLr.watch⟩, ⟨usesLrWhenRelaxed.watch⟩, ⟨beamParametersOfTheFrequency.watch⟩,
    ⟨reportsCagsOnRequest.watch⟩]
  scenario := measurementOptionsScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
