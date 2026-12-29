import FiveG.NetworkSelection.Events

/-! Areas in which a phone has no service: cause #12, SoLSA exclusive cells, what it may ask for there, and the borders between registration areas (23.122 3.2, 3.3, 3.4.2). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-- When a location registration is answered with cause #12, the phone stores the forbidden area in the list of the mode in which the message was received: the "forbidden location areas for regional provision of service" in A/Gb or Iu mode, the "forbidden tracking areas for regional provision of service" in S1 mode, the "5GS forbidden tracking areas for regional provision of service" in N1 mode. -/
abbrev areaAfterCause12 : Rule (IdleDeed [addsTo laRegional, addsTo taRegional, addsTo ta5Regional]) where
  sources := [⟨"23.122", "3.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is (isRejected cause12) ∧ ((x.deed = addsTo laRegional ∧ (x.is inAGb ∨ x.is inIu)) ∨ (x.deed = addsTo taRegional ∧ x.is inS1) ∨ (x.deed = addsTo ta5Regional ∧ x.is inN1))
  demands x := x.done = true
  respected := { deed := addsTo laRegional, known := [isRejected cause12, inAGb] }
  broken := { deed := addsTo laRegional, done := false, known := [isRejected cause12, inAGb] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def areaAfterCause12.watch : Watch areaAfterCause12 where read := occasions [addsTo laRegional, addsTo taRegional, addsTo ta5Regional]

/-- After cause #12, the phone enters the limited service state. -/
abbrev limitedAfterCause12 : Rule (IdleDeed [entersLimitedService]) where
  sources := [⟨"23.122", "3.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is (isRejected cause12)
  demands x := x.done = true
  respected := { deed := entersLimitedService, known := [isRejected cause12] }
  broken := { deed := entersLimitedService, done := false, known := [isRejected cause12] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitedAfterCause12.watch : Watch limitedAfterCause12 where read := occasions [entersLimitedService]

/-- In A/Gb mode, a phone camps normally on a cell reserved for SoLSA exclusive access only if it has a Localised Service Area subscription to the cell. -/
abbrev solsaCampsWithSubscription : Rule (IdleDeed [campsNormallyOnExclusive]) where
  sources := [⟨"23.122", "3.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inAGb ∧ x.is solsaExclusiveCell ∧ x.done = true
  demands x := x.is hasLsaSubscription
  respected := { deed := campsNormallyOnExclusive, known := [inAGb, solsaExclusiveCell, hasLsaSubscription] }
  broken := { deed := campsNormallyOnExclusive, known := [inAGb, solsaExclusiveCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def solsaCampsWithSubscription.watch : Watch solsaCampsWithSubscription where read := occasions [campsNormallyOnExclusive]

/-- In A/Gb mode, a phone without this subscription may enter the limited service state on such a cell. -/
abbrev solsaOthersLimited : Rule (IdleDeed [entersLimitedService]) where
  sources := [⟨"23.122", "3.2"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is inAGb ∧ x.is solsaExclusiveCell ∧ ¬ x.is hasLsaSubscription
  demands x := x.done = true
  respected := { deed := entersLimitedService, known := [inAGb, solsaExclusiveCell] }
  broken := { deed := entersLimitedService, done := false, known := [inAGb, solsaExclusiveCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def solsaOthersLimited.watch : Watch solsaOthersLimited where read := occasions [entersLimitedService]

/-- On a cell of an area of the "forbidden location areas" or "forbidden tracking areas for regional provision of service", the phone does not initiate a CM connection except for an emergency call, and does not request GPRS services except for emergency bearer services or access to RLOS. On a cell of a tracking area of the 5GS list, it does not request 5GS services except emergency services. -/
abbrev regionalAreaServices : Rule (IdleDeed [cmConnectionRequest, gprsServicesRequest, fiveGsServicesRequest]) where
  sources := [⟨"23.122", "3.4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ¬ x.is requestIsEmergency ∧ ((x.deed = cmConnectionRequest ∧ x.is regionalArea) ∨ (x.deed = gprsServicesRequest ∧ x.is regionalArea ∧ ¬ x.is requestIsRlos) ∨ (x.deed = fiveGsServicesRequest ∧ x.is inRegionallyForbiddenArea))
  demands x := x.done = false
  respected := { deed := cmConnectionRequest, done := false, known := [regionalArea] }
  broken := { deed := cmConnectionRequest, known := [regionalArea] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def regionalAreaServices.watch : Watch regionalAreaServices where read := occasions [cmConnectionRequest, gprsServicesRequest, fiveGsServicesRequest]

/-- On a cell of an area of the "forbidden location areas" or "forbidden tracking areas for regional provision of service", the phone may respond to paging. -/
abbrev regionalAreaPaging : Rule (IdleDeed [pagingAnswer]) where
  sources := [⟨"23.122", "3.4.2"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is regionalArea
  demands x := x.done = true
  respected := { deed := pagingAnswer, known := [regionalArea] }
  broken := { deed := pagingAnswer, done := false, known := [regionalArea] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def regionalAreaPaging.watch : Watch regionalAreaPaging where read := occasions [pagingAnswer]

/-- The access stratum provides a mechanism to limit the effect of a phone that repeatedly changes between cells of different registration areas in a border area. -/
abbrev bordersAreCalmed : Rule (IdleDeed [borderMechanism]) where
  sources := [⟨"23.122", "3.3"⟩]
  strength := .must
  actors := ["AS"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := borderMechanism }
  broken := { deed := borderMechanism, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bordersAreCalmed.watch : Watch bordersAreCalmed where read := occasions [borderMechanism]

def regionalServiceScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, inAGb), (.cause, isRejected cause12), (.deed, addsTo laRegional)] ++
  story 5 "ue 2" [(.fact, isUe), (.cause, isRejected cause12), (.deed, entersLimitedService)] ++
  story 8 "ue 3" [(.fact, isUe), (.fact, inAGb), (.fact, solsaExclusiveCell), (.fact, hasLsaSubscription), (.deed, campsNormallyOnExclusive)] ++
  story 13 "ue 4" [(.fact, isUe), (.fact, inAGb), (.fact, solsaExclusiveCell), (.deed, entersLimitedService)] ++
  story 17 "ue 5" [(.fact, isUe), (.fact, regionalArea), (.omission, cmConnectionRequest)] ++
  story 20 "ue 6" [(.fact, isUe), (.fact, regionalArea), (.deed, pagingAnswer)] ++
  story 23 "network 7" [(.fact, isUe), (.deed, borderMechanism)]

def regionalServiceSubject : Subject where
  title := "23.122: regional provision of service"
  members := [⟨areaAfterCause12.watch⟩, ⟨limitedAfterCause12.watch⟩, ⟨solsaCampsWithSubscription.watch⟩, ⟨solsaOthersLimited.watch⟩,
    ⟨regionalAreaServices.watch⟩, ⟨regionalAreaPaging.watch⟩, ⟨bordersAreCalmed.watch⟩]
  scenario := regionalServiceScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
