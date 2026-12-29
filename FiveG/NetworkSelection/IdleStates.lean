import FiveG.NetworkSelection.LocationRegistration

/-! Service indication, pageability, the MM restart, the tables of 23.122 clause 5 and the phones that support 3GPP2 too (23.122 4.6, 4.7, 4.8, 5, 6). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-! ## Service indication, pageability and MM restart -/

/-- In A/Gb mode, the service indication should be set if the phone is camped on a suitable cell and in updated state, or in connected mode having been camped on a suitable cell, and, if it is capable of services requiring registration, in updated state. Neither the 10 seconds during which it may stay set nor the second it may take is judged. -/
abbrev serviceIndicated : Rule (IdleDeed [serviceIndicationSet]) where
  sources := [⟨"23.122", "4.6"⟩, ⟨"23.122", "5"⟩]
  strength := .should
  actors := ["MS", "UE"]
  applies x := x.is inAGb ∧ ¬ x.is withinTenSecondsAfter ∧ ¬ x.is withinFirstSecond
  demands x := x.done = (((x.is onSuitableCell && x.is inUpdatedState) || x.is connectedFromSuitable) && (x.is inUpdatedState || x.is onlyServicesWithoutRegistration))
  respected := { deed := serviceIndicationSet, known := [inAGb, onSuitableCell, inUpdatedState] }
  broken := { deed := serviceIndicationSet, done := false, known := [inAGb, onSuitableCell, inUpdatedState] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceIndicated.watch : Watch serviceIndicated where read := occasions [serviceIndicationSet]

/-- A specific CTS service indication should be set when the CTS MS is attached to a CTS fixed part. -/
abbrev ctsServiceIndicated : Rule (IdleDeed [ctsIndicationSet]) where
  sources := [⟨"23.122", "4.6"⟩]
  strength := .should
  actors := ["MS", "UE"]
  applies x := x.is inAGb ∧ x.is attachedToCtsPart
  demands x := x.done = true
  respected := { deed := ctsIndicationSet, known := [inAGb, attachedToCtsPart] }
  broken := { deed := ctsIndicationSet, done := false, known := [inAGb, attachedToCtsPart] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ctsServiceIndicated.watch : Watch ctsServiceIndicated where read := occasions [ctsIndicationSet]

/-- The service indication may continue to be set for up to 10 seconds after its conditions cease to be met. -/
abbrev serviceIndicationLags : Rule (IdleDeed [serviceIndicationSet]) where
  sources := [⟨"23.122", "4.6"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is inAGb ∧ x.is withinTenSecondsAfter ∧ ¬ x.is withinFirstSecond
  demands x := x.done = true
  respected := { deed := serviceIndicationSet, known := [inAGb, withinTenSecondsAfter] }
  broken := { deed := serviceIndicationSet, done := false, known := [inAGb, withinTenSecondsAfter] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceIndicationLags.watch : Watch serviceIndicationLags where read := occasions [serviceIndicationSet]

/-- It may take up to 1 second to be set after its conditions are met. -/
abbrev serviceIndicationLate : Rule (IdleDeed [serviceIndicationSet]) where
  sources := [⟨"23.122", "4.6"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is inAGb ∧ x.is withinFirstSecond
  demands x := x.done = false
  respected := { deed := serviceIndicationSet, done := false, known := [inAGb, withinFirstSecond] }
  broken := { deed := serviceIndicationSet, known := [inAGb, withinFirstSecond] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceIndicationLate.watch : Watch serviceIndicationLate where read := occasions [serviceIndicationSet]

/-- A phone listens to all paging messages that could address it when a SIM is inserted, it is camped on a cell, it is not in state "Idle, No IMSI", and it is not performing the task to search for available PLMNs or SNPNs. When it is camped on a cell, registered in a PLMN and performing its regular search for a higher priority PLMN, it listens to them too. -/
abbrev listensForPaging : Rule (IdleDeed [listensToPaging]) where
  sources := [⟨"23.122", "4.7"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is campedOnCell ∧ x.is simInserted ∧ ¬ x.is (inTaskState idleNoImsi) ∧ ¬ x.is searchesNetworks) ∨ (x.is campedOnCell ∧ x.is registeredOnPlmn ∧ x.is searchIsPeriodic)
  demands x := x.done = true
  respected := { deed := listensToPaging, known := [simInserted, campedOnCell] }
  broken := { deed := listensToPaging, done := false, known := [simInserted, campedOnCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listensForPaging.watch : Watch listensForPaging where read := occasions [listensToPaging]

/-- Whenever possible during the task to search for available PLMNs or SNPNs, the phone should listen for paging. -/
abbrev listensDuringSearch : Rule (IdleDeed [listensToPaging]) where
  sources := [⟨"23.122", "4.7"⟩]
  strength := .should
  actors := ["MS", "UE"]
  applies x := x.is searchesNetworks ∧ x.is listeningPossible
  demands x := x.done = true
  respected := { deed := listensToPaging, known := [searchesNetworks, listeningPossible] }
  broken := { deed := listensToPaging, done := false, known := [searchesNetworks, listeningPossible] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listensDuringSearch.watch : Watch listensDuringSearch where read := occasions [listensToPaging]

/-- To restart the MM without user intervention, for example on change of SIM data, the phone behaves as if the SIM is removed and afterwards a new SIM is inserted. -/
abbrev restartOfMm : Rule (IdleDeed [behavesAsNewSim]) where
  sources := [⟨"23.122", "4.8"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is mmRestartNeeded
  demands x := x.done = true
  respected := { deed := behavesAsNewSim, known := [mmRestartNeeded] }
  broken := { deed := behavesAsNewSim, done := false, known := [mmRestartNeeded] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restartOfMm.watch : Watch restartOfMm where read := occasions [behavesAsNewSim]

def indicationAndPagingScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, inAGb), (.fact, onSuitableCell), (.fact, inUpdatedState), (.deed, serviceIndicationSet)] ++
  story 6 "ue 2" [(.fact, isUe), (.fact, inAGb), (.fact, attachedToCtsPart), (.deed, ctsIndicationSet)] ++
  story 10 "ue 3" [(.fact, isUe), (.fact, inAGb), (.fact, withinTenSecondsAfter), (.deed, serviceIndicationSet)] ++
  story 14 "ue 4" [(.fact, isUe), (.fact, inAGb), (.fact, withinFirstSecond), (.omission, serviceIndicationSet)] ++
  story 18 "ue 5" [(.fact, isUe), (.fact, simInserted), (.fact, campedOnCell), (.deed, listensToPaging)] ++
  story 22 "ue 6" [(.fact, isUe), (.fact, searchesNetworks), (.fact, listeningPossible), (.deed, listensToPaging)] ++
  story 26 "ue 7" [(.fact, isUe), (.cause, mmRestartNeeded), (.deed, behavesAsNewSim)]

def indicationAndPagingSubject : Subject where
  title := "23.122: service indication, pageability and MM restart"
  members := [⟨serviceIndicated.watch⟩, ⟨ctsServiceIndicated.watch⟩, ⟨serviceIndicationLags.watch⟩, ⟨serviceIndicationLate.watch⟩,
    ⟨listensForPaging.watch⟩, ⟨listensDuringSearch.watch⟩, ⟨restartOfMm.watch⟩]
  scenario := indicationAndPagingScenario
  together := Or.inr (by decide +kernel)

/-! ## Tables 1 and 2 -/

/-- Table 1: for each state, the registration status and whether there is a registered PLMN. -/
def outcomes : List (String × String × String) :=
  [(updatedState, successful, storedAreaPlmn), (idleNoImsi, unsuccessful, noRegistered), (idlePlmnNotAllowed, unsuccessful, noRegistered), (idleAreaNotAllowed, indeterminate, noRegistered), (idleRoamingNotAllowed, indeterminate, noRegistered),
   (idleNoSuitableCells, indeterminate, noRegistered), (idleCsgNotAuthorized, indeterminate, noRegistered), (notUpdatedState, unsuccessful, noRegistered)]
/-- Table 2: for each state, whether a change of cell, of registration area and of PLMN triggers a new LR request, whether the other events of notes 2 and 3 do, and what is done with a paging message: `some true` it is answered, `none` it may be.
From: 23.122 5 -/
structure StateRow where
  state : String
  onCell : Bool := false
  onArea : Bool := true
  onPlmn : Bool := true
  onExpiry : Bool := false
  onCall : Bool := false
  calls : Bool := false
  paging : Option Bool := none
def stateRows : List StateRow :=
  [{ state := lrNullState, paging := some false }, { state := updatedState, onExpiry := true, calls := true, paging := some true }, { state := idleNoImsi, onArea := false, onPlmn := false, paging := some false },
   { state := idlePlmnNotAllowed, onArea := false }, { state := idleAreaNotAllowed }, { state := idleRoamingNotAllowed }, { state := idleNoSuitableCells }, { state := idleCsgNotAuthorized },
   { state := notUpdatedState, onCell := true, onExpiry := true, onCall := true, paging := some true }]
def rowOf (known : List Act) : Option StateRow := stateRows.find? fun r => known.contains (inTaskState r.state)
def StateRow.triggers (r : StateRow) (event : String) : Bool :=
  (event == cellChange && r.onCell) || (event == areaChange && r.onArea) || (event == plmnChange && r.onPlmn) || (event == periodicExpiry && r.onExpiry) || (event == callRequested && r.onCall)
/-- What note 6 excludes: an area of a forbidden list, a CSG cell of no list, a PLMN not allowed at the present UE location. -/
def lrExcludedHere (known : List Act) : Bool := known.contains inForbiddenArea || known.contains onUnlistedCsgCell || barredHere known

/-- In each state, the registration status is that of table 1: successful in Updated; unsuccessful in "Idle, No IMSI", after PLMN not allowed and in Not updated; indeterminate after LA or TA not allowed, roaming not allowed in this LA or TA, no suitable cells in location or tracking area, and not authorized for this CSG. -/
abbrev statusOfState : Rule (IdleDeed ([successful, unsuccessful, indeterminate].map takesStatusAs)) where
  sources := [⟨"23.122", "5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (outcomes.any fun r => x.is (inTaskState r.1)) = true
  demands x := x.done = outcomes.any fun r => x.is (inTaskState r.1) && x.deed == takesStatusAs r.2.1
  respected := { deed := takesStatusAs successful, known := [inTaskState updatedState] }
  broken := { deed := takesStatusAs successful, done := false, known := [inTaskState updatedState] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusOfState.watch : Watch statusOfState where read := occasions ([successful, unsuccessful, indeterminate].map takesStatusAs)

/-- In Updated, the registered PLMN is the one indicated in the stored registration area identity; in the other states of table 1, there is none. A phone with different states for GPRS and non-GPRS has a registered PLMN when at least one of them is Updated. -/
abbrev registeredOfState : Rule (IdleDeed ([storedAreaPlmn, noRegistered].map takesRegisteredAs)) where
  sources := [⟨"23.122", "5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (outcomes.any fun r => x.is (inTaskState r.1)) = true
  demands x := x.done = (x.deed == takesRegisteredAs (if x.is (inTaskState updatedState) then storedAreaPlmn else noRegistered))
  respected := { deed := takesRegisteredAs storedAreaPlmn, known := [inTaskState updatedState] }
  broken := { deed := takesRegisteredAs storedAreaPlmn, done := false, known := [inTaskState updatedState] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredOfState.watch : Watch registeredOfState where read := occasions ([storedAreaPlmn, noRegistered].map takesRegisteredAs)

/-- In "Idle, No IMSI", after PLMN not allowed or roaming not allowed in this LA or TA, and in Not updated, the stored list of equivalent PLMNs is invalid and can be deleted. -/
abbrev equivalentsMayGo : Rule (IdleDeed [deletes equivalentPlmns]) where
  sources := [⟨"23.122", "5"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := ([idleNoImsi, idlePlmnNotAllowed, idleRoamingNotAllowed, notUpdatedState].any fun s => x.is (inTaskState s)) = true
  demands x := x.done = true
  respected := { deed := deletes equivalentPlmns, known := [inTaskState notUpdatedState] }
  broken := { deed := deletes equivalentPlmns, done := false, known := [inTaskState notUpdatedState] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equivalentsMayGo.watch : Watch equivalentsMayGo where read := occasions [deletes equivalentPlmns]

/-- After LA not allowed or TA not allowed, the phone performs a cell selection. After not authorized for this CSG, it attempts registration on another cell of the same PLMN, or of an equivalent PLMN, if available; otherwise it enters the automatic or follows the manual network selection mode procedure. -/
abbrev afterAreaOrCsgRefusal : Rule (IdleDeed [cellSelectionAgain, triesOtherCellOfPlmn, automaticProcedure, manualProcedure]) where
  sources := [⟨"23.122", "5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed = cellSelectionAgain ∧ x.is refusedForArea) ∨ (x.is refusedForCsg ∧ ((x.deed = triesOtherCellOfPlmn ∧ x.is anotherCellAvailable) ∨ (¬ x.is anotherCellAvailable ∧ ((x.deed = automaticProcedure ∧ x.is automaticMode) ∨ (x.deed = manualProcedure ∧ x.is manualMode)))))
  demands x := x.done = true
  respected := { deed := triesOtherCellOfPlmn, known := [refusedForCsg, anotherCellAvailable] }
  broken := { deed := triesOtherCellOfPlmn, done := false, known := [refusedForCsg, anotherCellAvailable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def afterAreaOrCsgRefusal.watch : Watch afterAreaOrCsgRefusal where read := occasions [cellSelectionAgain, triesOtherCellOfPlmn, automaticProcedure, manualProcedure]

/-- The events that trigger a new LR request in each state are those of table 2: a change of cell only in Not updated; a change of registration area in all states but "Idle, No IMSI" and PLMN not allowed; a change of PLMN in all states but "Idle, No IMSI"; the expiry of the periodic registration timer in Updated and Not updated; a normal call request in Not updated. No request is made where the area is in a list of forbidden areas, where the cell is a CSG cell of neither the Allowed nor the Operator CSG list, or where the list of PLMNs not allowed at the present UE location that concerns the cell excludes it. The change of PLMN is judged only where 4.5.2 does not set further conditions on it, for a phone attached for PS services or registered via NG-RAN. -/
abbrev requestsByState : Rule (IdleDeed ([cellChange, areaChange, plmnChange, periodicExpiry, callRequested].map requestsLrOn)) where
  sources := [⟨"23.122", "5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is eventHappens ∧ (rowOf x.known).isSome = true ∧ (x.deed = requestsLrOn plmnChange → ¬ x.is attachedForPs ∧ ¬ x.is (registered .gpp) ∨ updateOnNewPlmnAsked x.known = true) ∧ (x.deed = requestsLrOn periodicExpiry → ¬ x.is attachedForEmergency ∧ ¬ x.is registeredForEmergency)
  demands x := x.done = ((rowOf x.known).any (·.triggers x.deed.name) && !lrExcludedHere x.known)
  respected := { deed := requestsLrOn cellChange, known := [eventHappens, inTaskState notUpdatedState] }
  broken := { deed := requestsLrOn cellChange, done := false, known := [eventHappens, inTaskState notUpdatedState] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsByState.watch : Watch requestsByState where read := occasions ([cellChange, areaChange, plmnChange, periodicExpiry, callRequested].map requestsLrOn)

/-- Normal calls are supported in the state Updated and in no other; in Not updated, the call may be made once the LR request that it causes has brought the phone to Updated. Emergency calls are not concerned: subject to access control, they may always be made. -/
abbrev callsByState : Rule (IdleDeed [normalCall]) where
  sources := [⟨"23.122", "5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (rowOf x.known).isSome = true ∧ x.done = true
  demands x := x.is (inTaskState updatedState)
  respected := { deed := normalCall, known := [inTaskState updatedState] }
  broken := { deed := normalCall, known := [inTaskState notUpdatedState] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callsByState.watch : Watch callsByState where read := occasions [normalCall]

/-- Emergency calls may be made in all states, if access control permits it. -/
abbrev emergencyCallsInAllStates : Rule (IdleDeed [emergencyCallAttempt]) where
  sources := [⟨"23.122", "5"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := (rowOf x.known).isSome = true ∧ x.is accessControlPermits
  demands x := x.done = true
  respected := { deed := emergencyCallAttempt, known := [inTaskState lrNullState, accessControlPermits] }
  broken := { deed := emergencyCallAttempt, done := false, known := [inTaskState lrNullState, accessControlPermits] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyCallsInAllStates.watch : Watch emergencyCallsInAllStates where read := occasions [emergencyCallAttempt]

/-- Paging is responded to in Updated and, if it is with IMSI, in Not updated. It is not in the null state and in "Idle, No IMSI", nor in the states of Roaming not allowed or in Not updated if it is without IMSI. -/
abbrev pagingByState : Rule (IdleDeed [pagingAnswer]) where
  sources := [⟨"23.122", "5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (rowOf x.known).isSome = true ∧ (x.is pagedWithImsi → ((rowOf x.known).any fun r => r.paging.isSome) = true)
  demands x := x.done = (x.is (inTaskState updatedState) || (x.is (inTaskState notUpdatedState) && x.is pagedWithImsi))
  respected := { deed := pagingAnswer, known := [inTaskState updatedState] }
  broken := { deed := pagingAnswer, done := false, known := [inTaskState updatedState] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingByState.watch : Watch pagingByState where read := occasions [pagingAnswer]

/-- In the states of Roaming not allowed, the response to a paging with IMSI is optional. -/
abbrev pagingOptional : Rule (IdleDeed [pagingAnswer]) where
  sources := [⟨"23.122", "5"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := ((rowOf x.known).any fun r => r.paging == none) = true ∧ x.is pagedWithImsi
  demands x := x.done = true
  respected := { deed := pagingAnswer, known := [inTaskState idlePlmnNotAllowed, pagedWithImsi] }
  broken := { deed := pagingAnswer, done := false, known := [inTaskState idlePlmnNotAllowed, pagedWithImsi] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingOptional.watch : Watch pagingOptional where read := occasions [pagingAnswer]

/-- The processes of idle mode follow each other in the steps of figure 1. After it has selected a PLMN, the phone selects a cell of it, within the selected CSG if a manual CSG selection triggered the PLMN selection; if the new cell has another registration area, it enters the location registration process. After an unsuccessful registration, it performs another cell selection within the registered PLMN if the cause does not exclude it, and PLMN selection if it does. The cell selection makes the available PLMNs known to the PLMN selection and, for phones supporting CSGs, when camping on a cell, the available CSGs to the CSG selection. A manually selected CSG of the registered PLMN leads to the selection of a cell of the CSG, one of another PLMN to the PLMN selection process, at the parts after manual selection. -/
abbrev stepsOfIdleMode : Rule (IdleDeed [cellOfPlmnSelection, selectsWithinCsg, entersLrProcess, otherCellInRplmn, selectsPlmnAgain, givesPlmnsToSelection, givesCsgsToSelection, cellOfCsgSelection, plmnProcessAfterManual]) where
  sources := [⟨"23.122", "5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed = cellOfPlmnSelection ∧ x.is plmnChosen) ∨ (x.deed = selectsWithinCsg ∧ x.is plmnChosen ∧ x.is plmnFromManualCsg) ∨ (x.deed = entersLrProcess ∧ x.is newCellSelected ∧ x.is areaHasChanged) ∨ (x.deed = otherCellInRplmn ∧ x.is rplmnNotExcluded) ∨ (x.deed = selectsPlmnAgain ∧ x.is rplmnExcluded) ∨ (x.deed = givesPlmnsToSelection ∧ x.is plmnsDetected) ∨ (x.is supportsCsgs ∧ ((x.deed = givesCsgsToSelection ∧ x.is cellCamped) ∨ (x.deed = cellOfCsgSelection ∧ x.is csgOfRplmnChosen) ∨ (x.deed = plmnProcessAfterManual ∧ x.is csgOfOtherChosen)))
  demands x := x.done = true
  respected := { deed := cellOfPlmnSelection, known := [plmnChosen] }
  broken := { deed := cellOfPlmnSelection, done := false, known := [plmnChosen] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stepsOfIdleMode.watch : Watch stepsOfIdleMode where read := occasions [cellOfPlmnSelection, selectsWithinCsg, entersLrProcess, otherCellInRplmn, selectsPlmnAgain, givesPlmnsToSelection, givesCsgsToSelection, cellOfCsgSelection, plmnProcessAfterManual]

def tablesScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, inTaskState updatedState), (.deed, takesStatusAs successful)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, inTaskState updatedState), (.deed, takesRegisteredAs storedAreaPlmn)] ++
  story 7 "ue 3" [(.fact, isUe), (.fact, inTaskState notUpdatedState), (.deed, deletes equivalentPlmns)] ++
  story 10 "ue 4" [(.fact, isUe), (.fact, refusedForCsg), (.fact, anotherCellAvailable), (.deed, triesOtherCellOfPlmn)] ++
  story 14 "ue 5" [(.fact, isUe), (.fact, eventHappens), (.fact, inTaskState notUpdatedState), (.deed, requestsLrOn cellChange)] ++
  story 18 "ue 6" [(.fact, isUe), (.fact, inTaskState updatedState), (.deed, normalCall)] ++
  story 21 "ue 7" [(.fact, isUe), (.fact, inTaskState lrNullState), (.fact, accessControlPermits), (.deed, emergencyCallAttempt)] ++
  story 25 "ue 8" [(.fact, isUe), (.fact, inTaskState updatedState), (.deed, pagingAnswer)] ++
  story 28 "ue 9" [(.fact, isUe), (.fact, inTaskState idlePlmnNotAllowed), (.fact, pagedWithImsi), (.deed, pagingAnswer)] ++
  story 32 "ue 10" [(.fact, isUe), (.cause, plmnChosen), (.deed, cellOfPlmnSelection)]

def tablesSubject : Subject where
  title := "23.122: the tables of location registration"
  members := [⟨statusOfState.watch⟩, ⟨registeredOfState.watch⟩, ⟨equivalentsMayGo.watch⟩, ⟨afterAreaOrCsgRefusal.watch⟩,
    ⟨requestsByState.watch⟩, ⟨callsByState.watch⟩, ⟨emergencyCallsInAllStates.watch⟩, ⟨pagingByState.watch⟩,
    ⟨pagingOptional.watch⟩, ⟨stepsOfIdleMode.watch⟩]
  scenario := tablesScenario
  together := Or.inr (by decide +kernel)

/-! ## Phones that support 3GPP2 access technologies too -/

/-- A phone that supports access technologies defined both by 3GPP and by 3GPP2 considers all supported access technologies in all supported bands when performing PLMN selection, follows 23.122 for the PLMN selection procedures across both and, in its signalling procedures, towards any 3GPP network. If the selection leads to a 3GPP2 network, it follows the 3GPP2 specifications for the system selection constraints and all signalling procedures towards this network. While registered to a VPLMN via 3GPP2 access, it follows the 3GPP2 specifications for the scan of higher priority PLMNs and, in addition, 4.4.3.3. -/
abbrev selectionAcross3gpp2 : Rule (IdleDeed [considersAllTechnologies, followsThisDocument, followsTowards3gpp, follows3gpp2, follows3gpp2Scan, followsPeriodicSelection]) where
  sources := [⟨"23.122", "6.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is supports3gppAnd3gpp2 ∧ (((x.deed = considersAllTechnologies ∨ x.deed = followsThisDocument) ∧ x.is selectingPlmn) ∨ (x.deed = followsTowards3gpp ∧ x.is towards3gpp) ∨ (x.deed = follows3gpp2 ∧ x.is selected3gpp2) ∨ ((x.deed = follows3gpp2Scan ∨ x.deed = followsPeriodicSelection) ∧ x.is registeredVia3gpp2))
  demands x := x.done = true
  respected := { deed := considersAllTechnologies, known := [supports3gppAnd3gpp2, selectingPlmn] }
  broken := { deed := considersAllTechnologies, done := false, known := [supports3gppAnd3gpp2, selectingPlmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionAcross3gpp2.watch : Watch selectionAcross3gpp2 where read := occasions [considersAllTechnologies, followsThisDocument, followsTowards3gpp, follows3gpp2, follows3gpp2Scan, followsPeriodicSelection]

def multiModeScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, supports3gppAnd3gpp2), (.fact, selectingPlmn), (.deed, considersAllTechnologies)]

def multiModeSubject : Subject where
  title := "23.122: phones that support 3GPP and 3GPP2 access technologies"
  members := [⟨selectionAcross3gpp2.watch⟩]
  scenario := multiModeScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
