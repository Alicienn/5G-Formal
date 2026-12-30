import FiveG.NetworkSelection.Events

/-! What a phone does when it is switched on, camps, registers or cannot; the states of the processes; the definitions that ask for something of the phone (23.122 1.2, 2, 4.2, 4.3, 4.4.1, 4.4.2, 4.4.5). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## Idle mode in general, limited service and eCall -/

/-- A phone that loses coverage of its cell, or finds a more suitable one, reselects onto the most suitable cell of the selected PLMN or SNPN and camps on it. -/
abbrev reselectsBestCell : Rule (IdleDeed [bestCellReselection]) where
  sources := [⟨"23.122", "2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is servingCellLost ∨ x.is betterCellFound
  demands x := x.done = true
  respected := { deed := bestCellReselection, known := [servingCellLost] }
  broken := { deed := bestCellReselection, done := false, known := [servingCellLost] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reselectsBestCell.watch : Watch reselectsBestCell where read := occasions [bestCellReselection]

/-- If the phone finds no suitable cell to camp on, has no SIM (or, in SNPN access operation mode, no valid entry in the list of subscriber data), or receives certain responses to a location registration such as illegal MS, it attempts to camp on a cell irrespective of the PLMN or SNPN identity, and enters limited service. -/
abbrev limitedServiceEntered : Rule (IdleDeed [campsOnAnyNetwork, entersLimitedService]) where
  sources := [⟨"23.122", "2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is noSuitableCellDetected ∨ x.is registrationExcluded ∨ (x.is noSim ∧ ¬ x.is snpnMode) ∨ (x.is noSubscriberEntry ∧ x.is snpnMode)
  demands x := x.done = true
  respected := { deed := campsOnAnyNetwork, known := [noSuitableCellDetected] }
  broken := { deed := campsOnAnyNetwork, done := false, known := [noSuitableCellDetected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitedServiceEntered.watch : Watch limitedServiceEntered where read := occasions [campsOnAnyNetwork, entersLimitedService]

/-- In limited service, the phone attempts nothing else than emergency calls and access to RLOS. -/
abbrev onlyEmergencyInLimitedService : Rule (IdleDeed [otherServiceAttempt]) where
  sources := [⟨"23.122", "2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inLimitedService
  demands x := x.done = false
  respected := { deed := otherServiceAttempt, done := false, known := [inLimitedService] }
  broken := { deed := otherServiceAttempt, known := [inLimitedService] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyEmergencyInLimitedService.watch : Watch onlyEmergencyInLimitedService where read := occasions [otherServiceAttempt]

/-- In NB-S1 mode, the phone never attempts to make emergency calls or to access RLOS; in N1 mode, it never attempts to access RLOS. -/
abbrev noEmergencyInNbS1 : Rule (IdleDeed [emergencyCallAttempt, rlosAccessAttempt]) where
  sources := [⟨"23.122", "2"⟩, ⟨"23.122", "3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inNbS1 ∨ (x.is inN1 ∧ x.deed = rlosAccessAttempt)
  demands x := x.done = false
  respected := { deed := emergencyCallAttempt, done := false, known := [inNbS1] }
  broken := { deed := emergencyCallAttempt, known := [inNbS1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEmergencyInNbS1.watch : Watch noEmergencyInNbS1 where read := occasions [emergencyCallAttempt, rlosAccessAttempt]

/-- In eCall only mode, the phone attempts to camp on a suitable cell; if it cannot find one, on an acceptable cell. -/
abbrev eCallPhoneCamps : Rule (IdleDeed [suitableCellSearch, acceptableCellSearch]) where
  sources := [⟨"23.122", "2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is eCallOnly ∧ ((x.deed = suitableCellSearch ∧ ¬ x.is noSuitableCellDetected) ∨ (x.deed = acceptableCellSearch ∧ x.is noSuitableCellDetected))
  demands x := x.done = true
  respected := { deed := suitableCellSearch, known := [eCallOnly] }
  broken := { deed := suitableCellSearch, done := false, known := [eCallOnly] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallPhoneCamps.watch : Watch eCallPhoneCamps where read := occasions [suitableCellSearch, acceptableCellSearch]

/-- A phone in eCall only mode that has camped on a suitable or an acceptable cell enters the eCall inactive state. -/
abbrev eCallInactiveEntered : Rule (IdleDeed [entersECallInactive]) where
  sources := [⟨"23.122", "2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is eCallOnly ∧ (x.is onSuitableCell ∨ x.is onAcceptableCell)
  demands x := x.done = true
  respected := { deed := entersECallInactive, known := [eCallOnly, onSuitableCell] }
  broken := { deed := entersECallInactive, done := false, known := [eCallOnly, onSuitableCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallInactiveEntered.watch : Watch eCallInactiveEntered where read := occasions [entersECallInactive]

/-- In eCall inactive state, the phone attempts only an eCall over IMS or, unless it is in limited service on an acceptable cell, a call to a non-emergency MSISDN or URI for test or terminal reconfiguration services. -/
abbrev eCallInactiveServices : Rule (IdleDeed [otherThanECall, testCall]) where
  sources := [⟨"23.122", "2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is eCallInactive ∧ (x.deed = otherThanECall ∨ (x.deed = testCall ∧ x.is onAcceptableCell))
  demands x := x.done = false
  respected := { deed := otherThanECall, done := false, known := [eCallInactive] }
  broken := { deed := otherThanECall, known := [eCallInactive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallInactiveServices.watch : Watch eCallInactiveServices where read := occasions [otherThanECall, testCall]

/-- In A/Gb mode, a CTS MS in CTS mode only, or in automatic mode with CTS preferred, starts by attempting to find a CTS fixed part on which it is enrolled. -/
abbrev ctsFirst : Rule (IdleDeed [ctsFixedPartSearch]) where
  sources := [⟨"23.122", "2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inAGb ∧ x.is ctsMode
  demands x := x.done = true
  respected := { deed := ctsFixedPartSearch, known := [inAGb, ctsMode] }
  broken := { deed := ctsFixedPartSearch, done := false, known := [inAGb, ctsMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ctsFirst.watch : Watch ctsFirst where read := occasions [ctsFixedPartSearch]

/-- In A/Gb mode, the phone makes the initial CTS fixed part selection only if it is enrolled on at least one fixed part. -/
abbrev ctsEnrolled : Rule (IdleDeed [ctsFixedPartSelection]) where
  sources := [⟨"23.122", "2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inAGb ∧ x.done = true
  demands x := x.is ctsEnrolment
  respected := { deed := ctsFixedPartSelection, known := [inAGb, ctsEnrolment] }
  broken := { deed := ctsFixedPartSelection, known := [inAGb] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ctsEnrolled.watch : Watch ctsEnrolled where read := occasions [ctsFixedPartSelection]

/-- EMM-IDLE mode and 5GMM-IDLE mode with suspend indication are considered the same as idle mode. -/
abbrev suspendIsIdle : Rule (IdleDeed [idleTreatment]) where
  sources := [⟨"23.122", "2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is emmSuspended ∨ x.is suspended
  demands x := x.done = true
  respected := { deed := idleTreatment, known := [suspended] }
  broken := { deed := idleTreatment, done := false, known := [suspended] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendIsIdle.watch : Watch suspendIsIdle where read := occasions [idleTreatment]

def overviewScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.cause, servingCellLost), (.deed, bestCellReselection)] ++
  story 4 "ue 2" [(.fact, isUe), (.cause, noSuitableCellDetected), (.deed, campsOnAnyNetwork)] ++
  story 7 "ue 3" [(.fact, isUe), (.fact, inLimitedService), (.omission, otherServiceAttempt)] ++
  story 10 "ue 4" [(.fact, isUe), (.fact, inNbS1), (.omission, emergencyCallAttempt)] ++
  story 13 "ue 5" [(.fact, isUe), (.fact, eCallOnly), (.deed, suitableCellSearch)] ++
  story 16 "ue 6" [(.fact, isUe), (.fact, eCallOnly), (.fact, onSuitableCell), (.deed, entersECallInactive)] ++
  story 20 "ue 7" [(.fact, isUe), (.fact, eCallInactive), (.omission, otherThanECall)] ++
  story 23 "ue 8" [(.fact, isUe), (.fact, inAGb), (.fact, ctsMode), (.deed, ctsFixedPartSearch)] ++
  story 27 "ue 9" [(.fact, isUe), (.fact, inAGb), (.fact, ctsEnrolment), (.deed, ctsFixedPartSelection)] ++
  story 31 "ue 10" [(.fact, isUe), (.fact, suspended), (.deed, idleTreatment)]

def overviewSubject : Subject where
  title := "23.122: idle mode in general, limited service and eCall"
  members := [⟨reselectsBestCell.watch⟩, ⟨limitedServiceEntered.watch⟩, ⟨onlyEmergencyInLimitedService.watch⟩, ⟨noEmergencyInNbS1.watch⟩,
    ⟨eCallPhoneCamps.watch⟩, ⟨eCallInactiveEntered.watch⟩, ⟨eCallInactiveServices.watch⟩, ⟨ctsFirst.watch⟩,
    ⟨ctsEnrolled.watch⟩, ⟨suspendIsIdle.watch⟩]
  scenario := overviewScenario
  together := Or.inr (by decide +kernel)

/-! ## Registration on a PLMN, and which process runs -/

/-- The phone performs the PLMN selection process unless it operates in SNPN access operation mode over 3GPP access; then it does not. -/
abbrev plmnSelectionProcess : Rule (IdleDeed [performs plmnSelection]) where
  sources := [⟨"23.122", "4.4.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.done = !x.is snpnMode
  respected := { deed := performs plmnSelection }
  broken := { deed := performs plmnSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plmnSelectionProcess.watch : Watch plmnSelectionProcess where read := occasions [performs plmnSelection]

/-- A phone that is capable of services which require registration registers on the PLMN; in eCall inactive state it does not. The same holds for the SNPN in SNPN access operation mode. -/
abbrev registersOnPlmn : Rule (IdleDeed [locationRegistration]) where
  sources := [⟨"23.122", "4.4.2"⟩, ⟨"23.122", "2"⟩, ⟨"23.122", "4.9.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is campsOnSelected ∧ ¬ x.is onlyServicesWithoutRegistration ∧ ¬ x.is eCallInactive
  demands x := x.done = true
  respected := { deed := locationRegistration, known := [campsOnSelected] }
  broken := { deed := locationRegistration, done := false, known := [campsOnSelected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersOnPlmn.watch : Watch registersOnPlmn where read := occasions [locationRegistration]

/-- In eCall inactive state, the phone performs no location registration with the PLMN of its cell. -/
abbrev noRegistrationInECallInactive : Rule (IdleDeed [locationRegistration]) where
  sources := [⟨"23.122", "2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is eCallInactive
  demands x := x.done = false
  respected := { deed := locationRegistration, done := false, known := [campsOnSelected, eCallInactive] }
  broken := { deed := locationRegistration, known := [campsOnSelected, eCallInactive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRegistrationInECallInactive.watch : Watch noRegistrationInECallInactive where read := occasions [locationRegistration]

/-- Once it has selected the registered or an equivalent PLMN at switch-on, at recovery from lack of coverage or when it stops operating in SNPN access operation mode, the phone attempts a location registration if necessary. The same holds for the registered or an equivalent SNPN, also when the phone starts operating in this mode. -/
abbrev registersAfterReturn : Rule (IdleDeed [locationRegistration]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩, ⟨"23.122", "4.9.3.1.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is returnedToRegistered ∧ x.is registrationNecessary ∧ ¬ x.is onlyServicesWithoutRegistration ∧ ¬ x.is eCallInactive
  demands x := x.done = true
  respected := { deed := locationRegistration, known := [returnedToRegistered, registrationNecessary] }
  broken := { deed := locationRegistration, done := false, known := [returnedToRegistered, registrationNecessary] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersAfterReturn.watch : Watch registersAfterReturn where read := occasions [locationRegistration]

/-- A phone has successfully registered on a PLMN when it has found a suitable cell of it to camp on and a location registration request has been accepted in the registration area of this cell; not otherwise. The same holds for an SNPN. -/
abbrev registeredWhen : Rule (IdleDeed [takesItselfAsRegistered]) where
  sources := [⟨"23.122", "4.4.2"⟩, ⟨"23.122", "4.9.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies _ := True
  demands x := x.done = (x.is lrAccepted && x.is onSuitableCell)
  respected := { deed := takesItselfAsRegistered, known := [lrAccepted, onSuitableCell] }
  broken := { deed := takesItselfAsRegistered, done := false, known := [lrAccepted, onSuitableCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredWhen.watch : Watch registeredWhen where read := occasions [takesItselfAsRegistered]

/-- Whether a phone in this state of attachment uses this procedure for location registration. -/
def usesFor (known : List Act) (procedure : Act) : Bool :=
  if procedure = locationUpdating then known.contains attachedNonGprsOnly || (known.contains attachedBoth && known.contains networkModeII)
  else if procedure = routingAreaUpdate then ((known.contains attachedGprsOnly || known.contains attachedBoth) && known.contains networkModeI) || (known.contains attachedBoth && known.contains networkModeII)
  else if procedure = trackingAreaUpdate then known.contains attachedEutran else known.contains (registered .gpp)

/-- Location registration is performed by location updating for a phone attached to non-GPRS services only; by routing area update only, for one attached to GPRS services, or to both, in network operation mode I; by both, independently, for one attached to both in network operation mode II, so that a phone in MS operation mode A or B makes combined or separate requests as the network operation mode of the system information says; by tracking area update when attached via the E-UTRAN; by the registration procedure for mobility and periodic registration update when registered via the NG-RAN. -/
abbrev procedureOfRegistration : Rule (IdleDeed [locationUpdating, routingAreaUpdate, trackingAreaUpdate, mobilityRegistration]) where
  sources := [⟨"23.122", "1.2"⟩, ⟨"23.122", "4.5.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is attachedNonGprsOnly ∨ (x.is attachedGprsOnly ∧ x.is networkModeI) ∨ (x.is attachedBoth ∧ (x.is networkModeI ∨ x.is networkModeII)) ∨ x.is attachedEutran ∨ x.is (registered .gpp)
  demands x := x.done = usesFor x.known x.deed
  respected := { deed := locationUpdating, known := [attachedNonGprsOnly] }
  broken := { deed := locationUpdating, done := false, known := [attachedNonGprsOnly] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def procedureOfRegistration.watch : Watch procedureOfRegistration where read := occasions [locationUpdating, routingAreaUpdate, trackingAreaUpdate, mobilityRegistration]

/-- In a shared network, the registered PLMN is the one of the PLMN identity of the core network operator that has accepted the location registration; in SNPN access operation mode, the registered SNPN is the one of the SNPN identity of this operator. -/
abbrev registeredPlmnIsOperator : Rule (IdleDeed [takesAcceptingOperator, takesAcceptingSnpnOperator]) where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is lrAccepted ∧ x.is inSharedNetwork ∧ ((x.deed = takesAcceptingOperator ∧ ¬ x.is snpnMode) ∨ (x.deed = takesAcceptingSnpnOperator ∧ x.is snpnMode))
  demands x := x.done = true
  respected := { deed := takesAcceptingOperator, known := [lrAccepted, inSharedNetwork] }
  broken := { deed := takesAcceptingSnpnOperator, done := false, known := [lrAccepted, inSharedNetwork, snpnMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredPlmnIsOperator.watch : Watch registeredPlmnIsOperator where read := occasions [takesAcceptingOperator, takesAcceptingSnpnOperator]

/-- In a shared network, a cell belongs to all PLMNs given in its system information; an E-UTRA cell connected to 5GCN or an NR cell, to all PLMNs and all SNPNs given there. -/
abbrev cellBelongsToAll : Rule (IdleDeed [takesCellAsOfPlmn, takesCellAsOfSnpn]) where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is inSharedNetwork ∧ x.is networkInSystemInformation ∧ (x.deed = takesCellAsOfSnpn → x.is cellOf5gc)
  demands x := x.done = true
  respected := { deed := takesCellAsOfPlmn, known := [inSharedNetwork, networkInSystemInformation] }
  broken := { deed := takesCellAsOfPlmn, done := false, known := [inSharedNetwork, networkInSystemInformation] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellBelongsToAll.watch : Watch cellBelongsToAll where read := occasions [takesCellAsOfPlmn, takesCellAsOfSnpn]

/-- For a phone in eCall only mode, a cell is suitable or acceptable only if it also satisfies the criteria of 4.4.3.1.1: its PLMN advertises support for eCall over IMS, or is available in GERAN or UTRAN. -/
abbrev eCallCellCriteria : Rule (IdleDeed [takenSuitable, takenAcceptable]) where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is eCallOnly ∧ x.done = true
  demands x := x.is advertisesECall ∨ x.is plmnInGeranOrUtran
  respected := { deed := takenSuitable, known := [eCallOnly, advertisesECall] }
  broken := { deed := takenSuitable, known := [eCallOnly] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eCallCellCriteria.watch : Watch eCallCellCriteria where read := occasions [takenSuitable, takenAcceptable]

/-- For the selection of a PLMN, a phone that attempts to find a cell that supports EC-GSM-IoT considers any such cell to be received with high quality signal; one that attempts to find a cell that supports enhanced coverage in WB-S1 or WB-N1 mode, any such cell that satisfies the coverage specific quality signal limit of its CE mode. -/
abbrev alwaysHighQuality : Rule (IdleDeed [takesAsHighQuality]) where
  sources := [⟨"23.122", "1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is seeksEcGsmIot ∧ x.is foundEcGsmIot) ∨ (x.is seeksEnhancedCoverage ∧ x.is foundEnhancedCoverage)
  demands x := x.done = true
  respected := { deed := takesAsHighQuality, known := [seeksEcGsmIot, foundEcGsmIot] }
  broken := { deed := takesAsHighQuality, done := false, known := [seeksEcGsmIot, foundEcGsmIot] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alwaysHighQuality.watch : Watch alwaysHighQuality where read := occasions [takesAsHighQuality]

def overviewSecondScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.deed, performs plmnSelection)] ++
  story 3 "ue 2" [(.fact, isUe), (.cause, campsOnSelected), (.deed, locationRegistration)] ++
  story 6 "ue 3" [(.fact, isUe), (.fact, eCallInactive), (.cause, campsOnSelected), (.omission, locationRegistration)] ++
  story 10 "ue 4" [(.fact, isUe), (.fact, registrationNecessary), (.cause, returnedToRegistered), (.deed, locationRegistration)] ++
  story 14 "ue 5" [(.fact, isUe), (.fact, onSuitableCell), (.cause, lrAccepted), (.deed, takesItselfAsRegistered)] ++
  story 18 "ue 6" [(.fact, isUe), (.fact, attachedNonGprsOnly), (.deed, locationUpdating)] ++
  story 21 "ue 7" [(.fact, isUe), (.fact, inSharedNetwork), (.cause, lrAccepted), (.deed, takesAcceptingOperator)] ++
  story 9100 "ue 70" [(.fact, isUe), (.fact, snpnMode), (.fact, inSharedNetwork), (.cause, lrAccepted), (.deed, takesAcceptingSnpnOperator)] ++
  story 25 "ue 8" [(.fact, isUe), (.fact, inSharedNetwork), (.fact, networkInSystemInformation), (.deed, takesCellAsOfPlmn)] ++
  story 29 "ue 9" [(.fact, isUe), (.fact, eCallOnly), (.fact, advertisesECall), (.deed, takenSuitable)] ++
  story 33 "ue 10" [(.fact, isUe), (.fact, seeksEcGsmIot), (.fact, foundEcGsmIot), (.deed, takesAsHighQuality)]

def overviewSecondSubject : Subject where
  title := "23.122: registration on a PLMN, and which process runs"
  members := [⟨plmnSelectionProcess.watch⟩, ⟨registersOnPlmn.watch⟩, ⟨noRegistrationInECallInactive.watch⟩, ⟨registersAfterReturn.watch⟩,
    ⟨registeredWhen.watch⟩, ⟨procedureOfRegistration.watch⟩, ⟨registeredPlmnIsOperator.watch⟩, ⟨cellBelongsToAll.watch⟩,
    ⟨eCallCellCriteria.watch⟩, ⟨alwaysHighQuality.watch⟩]
  scenario := overviewSecondScenario
  together := Or.inr (by decide +kernel)

/-! ## States of PLMN selection and of location registration -/

/-- The states of the PLMN selection process in automatic mode, and in manual mode, each with what the phone then is. -/
def automaticStates : List (String × Act) := [("A1 Trying RPLMN", tryingRegistered), ("A2 On PLMN", registeredOnPlmn), ("A3 Trying PLMN", tryingListed), ("A4 Wait for PLMNs to appear", waitingForPlmns), ("A5 HPLMN search in progress", searchingHome), ("A6 No SIM", withoutUsableSim)]
def manualStates : List (String × Act) := [("M1 Trying registered PLMN", tryingRegistered), ("M2 On PLMN", registeredOnPlmn), ("M3 Not on PLMN", failedOnSelected), ("M4 Trying PLMN", tryingUserSelected), ("M5 No SIM", withoutUsableSim)]

/-- The state of the PLMN selection process is, in automatic mode, one of A1 to A6, and in manual mode one of M1 to M5, each with its description: the phone enters a state when it is as the state describes, and no state that does not fit it. -/
abbrev selectionStates : Rule (IdleDeed ((automaticStates ++ manualStates).map fun s => entersSelectionState s.1)) where
  sources := [⟨"23.122", "4.3.1.1"⟩, ⟨"23.122", "4.3.1.2"⟩, ⟨"23.122", "4.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is automaticMode ∨ x.is manualMode
  demands x := x.done = ((if x.is automaticMode then automaticStates else manualStates).any fun s => x.deed == entersSelectionState s.1 && x.is s.2)
  respected := { deed := entersSelectionState "A1 Trying RPLMN", known := [automaticMode, tryingRegistered] }
  broken := { deed := entersSelectionState "A1 Trying RPLMN", done := false, known := [automaticMode, tryingRegistered] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionStates.watch : Watch selectionStates where read := occasions ((automaticStates ++ manualStates).map fun s => entersSelectionState s.1)

/-- The answers that lead to the state "Idle, No IMSI", and to "Roaming not allowed", each with the services whose update state is concerned. -/
def noImsiCauses : List (String × List String) := [(imsiUnknown, [nonGprs]), (illegalMe, [gprs, nonGprs]), (illegalMs, [gprs, nonGprs]), (gprsNotAllowed, [gprs]), (gprsAndNonGprsNotAllowed, [gprs, nonGprs])]
def roamingCauses : List (String × List String) := (gprsNotAllowedInPlmn, [gprs]) :: ([plmnNotAllowed, laNotAllowed, taNotAllowedCause, roamingNotAllowedInLa, roamingNotAllowedInTa, noSuitableCellsInLa, noSuitableCellsInTa, notAuthorizedForCsg] : List String).map (·, [gprs, nonGprs])
/-- Whether this answer brings these services to the state of the table. -/
def concerns (table : List (String × List String)) (known : List Act) (services : String) : Bool := table.any fun r => known.contains (isRejected r.1) && r.2.contains services

/-- A rejected location registration brings the update state to Idle, No IMSI for IMSI unknown in HLR (non-GPRS only), illegal ME, illegal MS, GPRS services not allowed (GPRS only) and GPRS and non-GPRS services not allowed, or if there is no SIM; to Roaming not allowed for the causes a) to i) of state L3, GPRS services not allowed in this PLMN being for GPRS only. This holds for individual and combined signalling, and the other update state is not influenced. -/
abbrev rejectionStates : Rule (IdleDeed [entersUpdateState gprs idleNoImsi, entersUpdateState nonGprs idleNoImsi, entersUpdateState gprs roamingNotAllowedState, entersUpdateState nonGprs roamingNotAllowedState]) where
  sources := [⟨"23.122", "4.3.3"⟩, ⟨"23.122", "4.5.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is noSim ∨ (noImsiCauses ++ roamingCauses).any (fun r => x.is (isRejected r.1))
  demands x := x.done = (if x.deed.value = idleNoImsi then x.is noSim || concerns noImsiCauses x.known x.deed.name else concerns roamingCauses x.known x.deed.name)
  respected := { deed := entersUpdateState nonGprs idleNoImsi, known := [isRejected imsiUnknown] }
  broken := { deed := entersUpdateState nonGprs idleNoImsi, done := false, known := [isRejected imsiUnknown] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectionStates.watch : Watch rejectionStates where read := occasions [entersUpdateState gprs idleNoImsi, entersUpdateState nonGprs idleNoImsi, entersUpdateState gprs roamingNotAllowedState, entersUpdateState nonGprs roamingNotAllowedState]

/-- The other states of location registration, each with what leads to it. -/
def otherUpdateStates : List (String × Act) := [("Null", isOff), (updatedState, lrAccepted), (notUpdatedState, otherLrFailure), ("LR request", lrNeeded), ("LR pending", lrStarted)]

/-- The location registration process is in Null when the phone is switched off, in Updated if a request is accepted, in Not updated after any failure not specified for Idle, No IMSI or Roaming not allowed, in LR request when the phone determines that a request is to be made, and in LR pending once it has started the registration and waits for the outcome. -/
abbrev otherStates : Rule (IdleDeed (otherUpdateStates.map fun s => entersUpdateState servicesConcerned s.1)) where
  sources := [⟨"23.122", "4.3.3"⟩, ⟨"23.122", "4.2"⟩, ⟨"23.122", "4.5.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := otherUpdateStates.any (fun s => x.is s.2)
  demands x := x.done = otherUpdateStates.any fun s => x.deed == entersUpdateState servicesConcerned s.1 && x.is s.2
  respected := { deed := entersUpdateState servicesConcerned updatedState, known := [lrAccepted] }
  broken := { deed := entersUpdateState servicesConcerned updatedState, done := false, known := [lrAccepted] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherStates.watch : Watch otherStates where read := occasions (otherUpdateStates.map fun s => entersUpdateState servicesConcerned s.1)

/-- The update status of the services concerned is set to UPDATED when the request is accepted, and to NOT UPDATED after a failure not specified for the states L2 and L3. -/
abbrev statusOfOutcome : Rule (IdleDeed [setsStatus servicesConcerned statusUpdated, setsStatus servicesConcerned statusNotUpdated]) where
  sources := [⟨"23.122", "4.3.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is lrAccepted ∨ x.is otherLrFailure
  demands x := x.done = (if x.deed = setsStatus servicesConcerned statusUpdated then x.is lrAccepted else x.is otherLrFailure)
  respected := { deed := setsStatus servicesConcerned statusUpdated, known := [lrAccepted] }
  broken := { deed := setsStatus servicesConcerned statusUpdated, done := false, known := [lrAccepted] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusOfOutcome.watch : Watch statusOfOutcome where read := occasions [setsStatus servicesConcerned statusUpdated, setsStatus servicesConcerned statusNotUpdated]

/-- GPRS services not allowed sets the GPRS update status to ROAMING NOT ALLOWED, GPRS and non-GPRS services not allowed both statuses; illegal ME and illegal MS those that the location registration procedure concerns. If a SIM is present and the non-GPRS update state becomes Idle, No IMSI, the non-GPRS update status of the SIM is set to ROAMING NOT ALLOWED. -/
abbrev statusAfterNoImsi : Rule (IdleDeed [setsStatus gprs statusRoaming, setsStatus nonGprs statusRoaming, setsStatus servicesConcerned statusRoaming]) where
  sources := [⟨"23.122", "4.3.3"⟩, ⟨"23.122", "4.5.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed = setsStatus gprs statusRoaming ∧ (x.is (isRejected gprsNotAllowed) ∨ x.is (isRejected gprsAndNonGprsNotAllowed))) ∨ (x.deed = setsStatus nonGprs statusRoaming ∧ (x.is (isRejected gprsAndNonGprsNotAllowed) ∨ (¬ x.is noSim ∧ concerns noImsiCauses x.known nonGprs = true))) ∨ (x.deed = setsStatus servicesConcerned statusRoaming ∧ (x.is (isRejected illegalMe) ∨ x.is (isRejected illegalMs)))
  demands x := x.done = true
  respected := { deed := setsStatus gprs statusRoaming, known := [isRejected gprsNotAllowed] }
  broken := { deed := setsStatus gprs statusRoaming, done := false, known := [isRejected gprsNotAllowed] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusAfterNoImsi.watch : Watch statusAfterNoImsi where read := occasions [setsStatus gprs statusRoaming, setsStatus nonGprs statusRoaming, setsStatus servicesConcerned statusRoaming]

def overviewThirdScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, automaticMode), (.fact, tryingRegistered), (.deed, entersSelectionState "A1 Trying RPLMN")] ++
  story 5 "ue 2" [(.fact, isUe), (.cause, isRejected imsiUnknown), (.deed, entersUpdateState nonGprs idleNoImsi)] ++
  story 8 "ue 3" [(.fact, isUe), (.cause, lrAccepted), (.deed, entersUpdateState servicesConcerned updatedState)] ++
  story 11 "ue 4" [(.fact, isUe), (.cause, lrAccepted), (.deed, setsStatus servicesConcerned statusUpdated)] ++
  story 14 "ue 5" [(.fact, isUe), (.cause, isRejected gprsNotAllowed), (.deed, setsStatus gprs statusRoaming)]

def overviewThirdSubject : Subject where
  title := "23.122: states of PLMN selection and of location registration"
  members := [⟨selectionStates.watch⟩, ⟨rejectionStates.watch⟩, ⟨otherStates.watch⟩, ⟨statusOfOutcome.watch⟩,
    ⟨statusAfterNoImsi.watch⟩]
  scenario := overviewThirdScenario
  together := Or.inr (by decide +kernel)

/-! ## Which selection procedure follows -/

/-- PLMN not allowed, and roaming not allowed in this location area or tracking area, start the network selection procedure of the mode in which the phone is, automatic or manual; so does GPRS services not allowed in this PLMN for a GPRS MS in MS operation mode C. -/
abbrev procedureAfterRefusal : Rule (IdleDeed [automaticProcedure, manualProcedure]) where
  sources := [⟨"23.122", "4.3.3"⟩, ⟨"23.122", "4.4.5"⟩, ⟨"23.122", "5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ((x.deed = automaticProcedure ∧ x.is automaticMode) ∨ (x.deed = manualProcedure ∧ x.is manualMode)) ∧ (x.is (isRejected plmnNotAllowed) ∨ x.is (isRejected roamingNotAllowedInLa) ∨ x.is (isRejected roamingNotAllowedInTa) ∨ (x.is (isRejected gprsNotAllowedInPlmn) ∧ x.is operationModeC))
  demands x := x.done = true
  respected := { deed := automaticProcedure, known := [isRejected plmnNotAllowed, automaticMode] }
  broken := { deed := automaticProcedure, done := false, known := [isRejected plmnNotAllowed, automaticMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def procedureAfterRefusal.watch : Watch procedureAfterRefusal where read := occasions [automaticProcedure, manualProcedure]

/-- If there is no registered PLMN, if registration is not possible because the PLMN is unavailable or registration fails, or if signal level enhanced network selection is applicable and the registered and equivalent PLMNs are below the threshold in all access technologies, the phone follows the procedure of its PLMN selection mode, unless it uses one of the options that the text gives instead. -/
abbrev procedureWithoutRegistered : Rule (IdleDeed [automaticProcedure, manualProcedure]) where
  sources := [⟨"23.122", "4.4.3.1.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ((x.deed = automaticProcedure ∧ x.is automaticMode) ∨ (x.deed = manualProcedure ∧ x.is manualMode ∧ ¬ x.is attemptsHomeInManual)) ∧ ¬ x.is keepsLooking ∧ (x.is noRegisteredPlmn ∨ x.is registeredUnavailable ∨ x.is registrationFails ∨ x.is registeredTooWeak)
  demands x := x.done = true
  respected := { deed := automaticProcedure, known := [noRegisteredPlmn, automaticMode] }
  broken := { deed := automaticProcedure, done := false, known := [noRegisteredPlmn, automaticMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def procedureWithoutRegistered.watch : Watch procedureWithoutRegistered where read := occasions [automaticProcedure, manualProcedure]

/-- A phone in automatic mode that found no available and allowable PLMN, and waits, repeats the procedure when a new PLMN is available and allowable. -/
abbrev procedureRepeated : Rule (IdleDeed [automaticProcedure, manualProcedure]) where
  sources := [⟨"23.122", "4.4.3.1.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.deed = automaticProcedure ∧ x.is automaticMode ∧ x.is waitingForPlmns ∧ x.is newPlmnAvailable
  demands x := x.done = true
  respected := { deed := automaticProcedure, known := [newPlmnAvailable, automaticMode, waitingForPlmns] }
  broken := { deed := automaticProcedure, done := false, known := [newPlmnAvailable, automaticMode, waitingForPlmns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def procedureRepeated.watch : Watch procedureRepeated where read := occasions [automaticProcedure, manualProcedure]

/-- When the user of a phone in manual mode requests a reselection, the Manual Network Selection Mode Procedure is followed. -/
abbrev procedureOfUserReselection : Rule (IdleDeed [automaticProcedure, manualProcedure]) where
  sources := [⟨"23.122", "4.4.3.2.2"⟩, ⟨"23.122", "4.4.3.2.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.deed = manualProcedure ∧ x.is manualMode ∧ x.is reselectionAsked
  demands x := x.done = true
  respected := { deed := manualProcedure, known := [reselectionAsked, manualMode] }
  broken := { deed := manualProcedure, done := false, known := [reselectionAsked, manualMode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def procedureOfUserReselection.watch : Watch procedureOfUserReselection where read := occasions [automaticProcedure, manualProcedure]

/-- A phone that is registered on a PLMN selected by the user and present in the lower selection-priority list should perform the automatic network selection procedure once it exits manual mode. -/
abbrev procedureAfterManualLsp : Rule (IdleDeed [automaticProcedure, manualProcedure]) where
  sources := [⟨"23.122", "4.4.3.1.2"⟩]
  strength := .should
  actors := ["MS", "UE"]
  applies x := x.deed = automaticProcedure ∧ x.is manualModeEnds ∧ x.is onLspPlmn ∧ x.is onUserSelected
  demands x := x.done = true
  respected := { deed := automaticProcedure, known := [manualModeEnds, onLspPlmn, onUserSelected] }
  broken := { deed := automaticProcedure, done := false, known := [manualModeEnds, onLspPlmn, onUserSelected] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def procedureAfterManualLsp.watch : Watch procedureAfterManualLsp where read := occasions [automaticProcedure, manualProcedure]

/-- In automatic mode, a phone in the not updated state with one or more suitable cells to camp on may continue or start the user reselection procedure after the maximum allowed unsuccessful location registration requests. In automatic SNPN selection mode, this is the user reselection procedure of 4.9.3.2.1. -/
abbrev procedureMayContinue : Rule (IdleDeed [userReselectionProcedure]) where
  sources := [⟨"23.122", "4.4.4.1"⟩, ⟨"23.122", "4.9.4"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is attemptsExhausted ∧ x.is automaticMode ∧ x.is inNotUpdated ∧ x.is suitableAvailable
  demands x := x.done = true
  respected := { deed := userReselectionProcedure, known := [attemptsExhausted, automaticMode, inNotUpdated, suitableAvailable] }
  broken := { deed := userReselectionProcedure, done := false, known := [attemptsExhausted, automaticMode, inNotUpdated, suitableAvailable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def procedureMayContinue.watch : Watch procedureMayContinue where read := occasions [userReselectionProcedure]

def overviewFourthScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, automaticMode), (.cause, isRejected plmnNotAllowed), (.deed, automaticProcedure)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, automaticMode), (.cause, noRegisteredPlmn), (.deed, automaticProcedure)] ++
  story 9 "ue 3" [(.fact, isUe), (.fact, automaticMode), (.fact, waitingForPlmns), (.cause, newPlmnAvailable), (.deed, automaticProcedure)] ++
  story 14 "ue 4" [(.fact, isUe), (.fact, manualMode), (.cause, reselectionAsked), (.deed, manualProcedure)] ++
  story 18 "ue 5" [(.fact, isUe), (.fact, onLspPlmn), (.fact, onUserSelected), (.cause, manualModeEnds), (.deed, automaticProcedure)] ++
  story 23 "ue 6" [(.fact, isUe), (.fact, automaticMode), (.fact, inNotUpdated), (.fact, suitableAvailable), (.cause, attemptsExhausted), (.deed, userReselectionProcedure)]

def overviewFourthSubject : Subject where
  title := "23.122: which selection procedure follows"
  members := [⟨procedureAfterRefusal.watch⟩, ⟨procedureWithoutRegistered.watch⟩, ⟨procedureRepeated.watch⟩, ⟨procedureOfUserReselection.watch⟩,
    ⟨procedureAfterManualLsp.watch⟩, ⟨procedureMayContinue.watch⟩]
  scenario := overviewFourthScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
