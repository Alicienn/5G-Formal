import FiveG.NetworkSelection.Reading

/-! The location registration process: which request is made and when, the periodic timers, IMSI attach and detach (23.122 4.5). -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-- The cell is out because of its PLMN: on a satellite cell, by the list of "PLMNs not allowed to operate at the present UE location"; on another NG-RAN or E-UTRAN cell, by the list for LSP PLMNs. -/
def barredHere (known : List Act) : Bool := (known.contains onSatelliteCell && known.contains barredByLocationList) || (known.contains onTerrestrialCell && known.contains barredByLspList)
/-- Each periodic timer: the request that its expiry triggers, the services whose status counts, and what prevents it. -/
def periodicTimers : List (String × String × String × List Act) :=
  [(periodicLuTimer, periodicLocationUpdating, nonGprs, [inConnectedMode, afterCombinedUpdate]), (periodicRauTimer, periodicRoutingAreaUpdate, gprs, [readyState]),
   (periodicTauTimer, periodicTrackingAreaUpdate, epsServices, [inConnectedMode]), (periodicRegTimer, periodicRegistrationUpdating, fiveGsServices, [inConnectedMode])]
def onEmergencyOnly (known : List Act) : Bool := known.contains attachedForEmergency || known.contains registeredForEmergency
/-- The events of 4.5.2 for which a request indicating normal updating is made. -/
def normalUpdatingAsked (known : List Act) : Bool :=
  let has := known.contains
  let anyStatus := has statusIsUpdated || has atLeastOneNotUpdated || has atLeastOneRoamingNotAllowed
  (has cellChanged && has atLeastOneNotUpdated) || (has newAreaEntered && ((anyStatus && !has inForbiddenAreaOrPlmn) || has attachedForRlos)) ||
  (has sameAreaEntered && has atLeastOneRoamingNotAllowed && !has inForbiddenAreaOrPlmn && !barredHere known) ||
  periodicTimers.any (fun t => has (expires t.1) && has (hasStatus t.2.2.1 statusNotUpdated) && !onEmergencyOnly known && !t.2.2.2.any has) ||
  (has manualReselectionPerformed && has acceptableOfSelected && !has updatedOnSelected) || has emergencyBearerRequested

/-! ## Which request is made, and when -/

/-- When a phone capable of services requiring registration is switched on with a SIM and no location registration is needed, it is in the update state "Updated". -/
abbrev updatedWithoutRequest : Rule (IdleDeed [entersUpdateState servicesConcerned updatedState]) where
  sources := [⟨"23.122", "4.5.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is switchedOn ∧ ¬ x.is noSim ∧ ¬ x.is onlyServicesWithoutRegistration ∧ x.is noLrNeeded
  demands x := x.done = true
  respected := { deed := entersUpdateState servicesConcerned updatedState, known := [switchedOn, noLrNeeded] }
  broken := { deed := entersUpdateState servicesConcerned updatedState, done := false, known := [switchedOn, noLrNeeded] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatedWithoutRequest.watch : Watch updatedWithoutRequest where read := occasions [entersUpdateState servicesConcerned updatedState]

/-- When a phone capable of services requiring registration is switched on with a SIM present and a location registration is needed, it makes a location registration request. In limited service state, 3.5 decides instead which requests may be made, so this is not judged there. -/
abbrev requestWhenNeeded : Rule (IdleDeed [makesLrRequest]) where
  sources := [⟨"23.122", "4.5.1"⟩, ⟨"23.122", "3.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is switchedOn ∧ x.is needsLr ∧ ¬ x.is noSim ∧ ¬ x.is onlyServicesWithoutRegistration ∧ ¬ x.is inLimitedService
  demands x := x.done = true
  respected := { deed := makesLrRequest, known := [switchedOn, needsLr] }
  broken := { deed := makesLrRequest, done := false, known := [switchedOn, needsLr] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestWhenNeeded.watch : Watch requestWhenNeeded where read := occasions [makesLrRequest]

/-- Whenever the phone goes to connected mode and then returns to idle mode, it selects the appropriate state. -/
abbrev stateAfterConnection : Rule (IdleDeed [selectsStateAfterConnection]) where
  sources := [⟨"23.122", "4.5.1"⟩, ⟨"23.122", "5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is idleAgain
  demands x := x.done = true
  respected := { deed := selectsStateAfterConnection, known := [idleAgain] }
  broken := { deed := selectsStateAfterConnection, done := false, known := [idleAgain] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stateAfterConnection.watch : Watch stateAfterConnection where read := occasions [selectsStateAfterConnection]

/-- In idle mode, a request indicating normal updating is made when the phone changes cell while at least one update status is NOT UPDATED; when it enters a new registration area whose LAI, TAI or PLMN identity is in none of the lists of forbidden areas and PLMNs, in the update status UPDATED, NOT UPDATED or ROAMING NOT ALLOWED; when it enters a new registration area while attached for access to RLOS; when it enters an area with the stored identity while the status is ROAMING NOT ALLOWED, if the area and PLMN are in none of these lists and the cell is not excluded by the list of "PLMNs not allowed to operate at the present UE location" (satellite cell) or the list of "LSP PLMNs not allowed to operate at the present UE location" (other NG-RAN or E-UTRAN cell); when a periodic timer expires while the status of its services is NOT UPDATED; when a manual network reselection has been performed, an acceptable cell of the selected PLMN or SNPN is present and the phone is not UPDATED there; and when emergency bearer services over packet services are requested by the upper layers. It is also made when the response to a request shows that the phone is unknown in the VLR or SGSN. -/
abbrev normalUpdatingRequested : Rule (IdleDeed [requestsLr normalUpdating]) where
  sources := [⟨"23.122", "4.5.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is idleNow ∧ normalUpdatingAsked x.known = true) ∨ x.is unknownInRegister
  demands x := x.done = true
  respected := { deed := requestsLr normalUpdating, known := [idleNow, atLeastOneNotUpdated, cellChanged] }
  broken := { deed := requestsLr normalUpdating, done := false, known := [idleNow, atLeastOneNotUpdated, cellChanged] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def normalUpdatingRequested.watch : Watch normalUpdatingRequested where read := occasions [requestsLr normalUpdating]

/-- The conditions a), b), b1) and c) of 4.5.2 for the update at a change of PLMN. -/
def updateOnNewPlmnAsked (known : List Act) : Bool :=
  let has := known.contains
  (has snpnMode || ((has inS1 || has inN1) && !has taiInList)) && (!has inForbiddenAreaOrPlmn || has emergencyPdnConnection || has emergencyPduSession) && !barredHere known &&
  !has (inTaskState idleNoImsi) && (!has attachWithImsiConfigured || has newIsRegistered || has newIsEquivalent)

/-- A phone attached for PS services other than RLOS that enters a new PLMN performs a routing area update or a tracking area update, and one registered via NG-RAN that enters a new PLMN or SNPN a registration update, if: a) it is in S1 or N1 mode outside SNPN access operation mode, and its stored TAI list does not contain the TAI of the serving cell, or it operates in this mode; b) the LAI, TAI or PLMN identity of the cell is in none of the lists of forbidden areas and PLMNs, or the phone has a PDN connection for emergency bearer services or a PDU session for emergency services; b1) the cell is not excluded by the list for the present UE location that concerns it; and c) the update state is not "Idle, No IMSI", and the phone is not configured to attach with IMSI at PLMN change or the new PLMN is the registered or an equivalent one. -/
abbrev updateOnNewPlmn : Rule (IdleDeed [areaUpdate, mobilityRegistration]) where
  sources := [⟨"23.122", "4.5.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is newPlmnEntered ∧ ((x.deed = areaUpdate ∧ x.is attachedForPs) ∨ (x.deed = mobilityRegistration ∧ x.is (registered .gpp))) ∧ updateOnNewPlmnAsked x.known = true
  demands x := x.done = true
  respected := { deed := areaUpdate, known := [attachedForPs, inS1, newPlmnEntered] }
  broken := { deed := areaUpdate, done := false, known := [attachedForPs, inS1, newPlmnEntered] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateOnNewPlmn.watch : Watch updateOnNewPlmn where read := occasions [areaUpdate, mobilityRegistration]

/-- A phone attached for access to RLOS that enters a new PLMN performs a tracking area update if its stored TAI list does not contain the TAI of the serving cell. -/
abbrev updateOnNewPlmnForRlos : Rule (IdleDeed [trackingAreaUpdate]) where
  sources := [⟨"23.122", "4.5.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is newPlmnEntered ∧ x.is attachedForRlos ∧ ¬ x.is taiInList
  demands x := x.done = true
  respected := { deed := trackingAreaUpdate, known := [attachedForRlos, newPlmnEntered] }
  broken := { deed := trackingAreaUpdate, done := false, known := [attachedForRlos, newPlmnEntered] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateOnNewPlmnForRlos.watch : Watch updateOnNewPlmnForRlos where read := occasions [trackingAreaUpdate]

/-- If the new PLMN is neither the registered PLMN nor an equivalent one, a phone attached for PS services and configured to attach with IMSI at PLMN change performs an attach procedure using IMSI as mobile identity. -/
abbrev attachesWithImsi : Rule (IdleDeed [requestsLr attachWithImsiAsIdentity]) where
  sources := [⟨"23.122", "4.5.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is newPlmnEntered ∧ (x.is attachedForPs ∨ x.is attachedForRlos) ∧ x.is attachWithImsiConfigured ∧ ¬ x.is newIsRegistered ∧ ¬ x.is newIsEquivalent
  demands x := x.done = true
  respected := { deed := requestsLr attachWithImsiAsIdentity, known := [attachedForPs, attachWithImsiConfigured, newPlmnEntered] }
  broken := { deed := requestsLr attachWithImsiAsIdentity, done := false, known := [attachedForPs, attachWithImsiConfigured, newPlmnEntered] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attachesWithImsi.watch : Watch attachesWithImsi where read := occasions [requestsLr attachWithImsiAsIdentity]

/-- When a phone is activated, or returns to the active state, in the registration area in which it was deactivated, its non-GPRS update status is UPDATED and IMSI attach/detach applies, it makes a request indicating IMSI attach. If the area has changed, it makes one indicating normal location updating. -/
abbrev attachesAtActivation : Rule (IdleDeed [requestsLr imsiAttach, requestsLr normalUpdating]) where
  sources := [⟨"23.122", "4.5.2"⟩, ⟨"23.122", "4.5.4"⟩, ⟨"23.122", "5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is activated ∧ x.is attachDetachApplies ∧ ((x.deed = requestsLr imsiAttach ∧ x.is activatedInSameArea ∧ x.is (hasStatus nonGprs statusUpdated)) ∨ (x.deed = requestsLr normalUpdating ∧ x.is activatedElsewhere))
  demands x := x.done = true
  respected := { deed := requestsLr imsiAttach, known := [attachDetachApplies, activatedInSameArea, hasStatus nonGprs statusUpdated, activated] }
  broken := { deed := requestsLr imsiAttach, done := false, known := [attachDetachApplies, activatedInSameArea, hasStatus nonGprs statusUpdated, activated] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attachesAtActivation.watch : Watch attachesAtActivation where read := occasions [requestsLr imsiAttach, requestsLr normalUpdating]

/-- When IMSI attach/detach operation applies, the phone sends the IMSI detach message when it is powered down or the SIM is removed while the update status is UPDATED. -/
abbrev detachesAtDeactivation : Rule (IdleDeed [imsiDetach]) where
  sources := [⟨"23.122", "4.5.4"⟩, ⟨"23.122", "5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is deactivated ∧ x.is attachDetachApplies ∧ x.is (hasStatus nonGprs statusUpdated)
  demands x := x.done = true
  respected := { deed := imsiDetach, known := [attachDetachApplies, hasStatus nonGprs statusUpdated, deactivated] }
  broken := { deed := imsiDetach, done := false, known := [attachDetachApplies, hasStatus nonGprs statusUpdated, deactivated] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def detachesAtDeactivation.watch : Watch detachesAtDeactivation where read := occasions [imsiDetach]

/-- The phone operates in accordance with the indicator of the system information on IMSI attach/detach: where it does not apply, there is neither IMSI attach nor IMSI detach. -/
abbrev noAttachWithoutIndicator : Rule (IdleDeed [requestsLr imsiAttach, imsiDetach]) where
  sources := [⟨"23.122", "4.5.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := ¬ x.is attachDetachApplies
  demands x := x.done = false
  respected := { deed := requestsLr imsiAttach, done := false }
  broken := { deed := requestsLr imsiAttach }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAttachWithoutIndicator.watch : Watch noAttachWithoutIndicator where read := occasions [requestsLr imsiAttach, imsiDetach]

/-- The IMSI detach message is not acknowledged by the network. -/
abbrev detachNotAcknowledged : Rule (IdleDeed [acknowledgesDetach]) where
  sources := [⟨"23.122", "4.5.4"⟩]
  strength := .must
  actors := ["network"]
  applies _ := True
  demands x := x.done = false
  respected := { deed := acknowledgesDetach, done := false }
  broken := { deed := acknowledgesDetach }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def detachNotAcknowledged.watch : Watch detachNotAcknowledged where read := occasions [acknowledgesDetach]

/-- A GPRS MS that is activated and capable of services which require registration makes a GPRS attach, but only if the selected PLMN is not in the list of "forbidden PLMNs for GPRS service". -/
abbrev gprsAttachAtActivation : Rule (IdleDeed [requestsLr gprsAttach]) where
  sources := [⟨"23.122", "4.5.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is activated ∧ x.is isGprsPhone ∧ ¬ x.is onlyServicesWithoutRegistration
  demands x := x.done = !x.is plmnForbiddenForGprs
  respected := { deed := requestsLr gprsAttach, known := [isGprsPhone, activated] }
  broken := { deed := requestsLr gprsAttach, done := false, known := [isGprsPhone, activated] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gprsAttachAtActivation.watch : Watch gprsAttachAtActivation where read := occasions [requestsLr gprsAttach]

/-- A GPRS MS performs GPRS attach and detach procedures independent of the value of the IMSI attach/detach indicator. -/
abbrev gprsProceduresIndependent : Rule (IdleDeed [gprsAttachDetach]) where
  sources := [⟨"23.122", "4.5.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is isGprsPhone
  demands x := x.done = true
  respected := { deed := gprsAttachDetach, known := [isGprsPhone] }
  broken := { deed := gprsAttachDetach, done := false, known := [isGprsPhone] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gprsProceduresIndependent.watch : Watch gprsProceduresIndependent where read := occasions [gprsAttachDetach]

/-- When the combined routing area update or GPRS attach is accepted with the indication "MSC not reachable", or not answered, the phone falls back to a GPRS only MS, unless it performs also the corresponding location updating procedure. -/
abbrev updatingAfterCombined : Rule (IdleDeed [fallsBackToGprsOnly]) where
  sources := [⟨"23.122", "4.5.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is combinedRequest ∧ (x.is mscNotReachable ∨ x.is combinedUnanswered) ∧ ¬ x.is updatesSeparately
  demands x := x.done = true
  respected := { deed := fallsBackToGprsOnly, known := [combinedRequest, mscNotReachable] }
  broken := { deed := fallsBackToGprsOnly, done := false, known := [combinedRequest, mscNotReachable] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatingAfterCombined.watch : Watch updatingAfterCombined where read := occasions [fallsBackToGprsOnly]

/-- When it is rejected with cause "GPRS not allowed", the phone performs the corresponding location updating procedure. -/
abbrev updatingAfterGprsRefusal : Rule (IdleDeed [locationUpdating]) where
  sources := [⟨"23.122", "4.5.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is combinedRequest ∧ x.is (isRejected gprsNotAllowed)
  demands x := x.done = true
  respected := { deed := locationUpdating, known := [combinedRequest, isRejected gprsNotAllowed] }
  broken := { deed := locationUpdating, done := false, known := [combinedRequest, isRejected gprsNotAllowed] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatingAfterGprsRefusal.watch : Watch updatingAfterGprsRefusal where read := occasions [locationUpdating]

/-- A phone supporting MINT that needs to register to the PLMN offering disaster roaming services for the first time makes a request indicating disaster roaming registration updating; one supporting MINT-EPS that needs to attach there for the first time, one indicating disaster roaming attach. -/
abbrev disasterRequests : Rule (IdleDeed [requestsLr disasterRegistrationUpdating, requestsLr disasterAttach]) where
  sources := [⟨"23.122", "4.5.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed = requestsLr disasterRegistrationUpdating ∧ x.is supportsMint ∧ x.is needsDisasterRegistration) ∨ (x.deed = requestsLr disasterAttach ∧ x.is supportsMintEps ∧ x.is needsDisasterAttach)
  demands x := x.done = true
  respected := { deed := requestsLr disasterRegistrationUpdating, known := [supportsMint, needsDisasterRegistration] }
  broken := { deed := requestsLr disasterRegistrationUpdating, done := false, known := [supportsMint, needsDisasterRegistration] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterRequests.watch : Watch disasterRequests where read := occasions [requestsLr disasterRegistrationUpdating, requestsLr disasterAttach]

/-- A GPRS MS that is IMSI attached for GPRS and non-GPRS services and capable of their simultaneous operation updates its routing area in connected mode when it has entered a new one, unless the location area around it is in a list of forbidden location areas. -/
abbrev updateInConnectedMode : Rule (IdleDeed [routingAreaUpdate]) where
  sources := [⟨"23.122", "4.5.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is isGprsPhone ∧ x.is attachedBoth ∧ x.is simultaneousOperation ∧ x.is inConnectedMode ∧ x.is newRoutingAreaEntered ∧ ¬ x.is areaPartOfForbiddenLa
  demands x := x.done = true
  respected := { deed := routingAreaUpdate, known := [isGprsPhone, attachedBoth, simultaneousOperation, inConnectedMode, newRoutingAreaEntered] }
  broken := { deed := routingAreaUpdate, done := false, known := [isGprsPhone, attachedBoth, simultaneousOperation, inConnectedMode, newRoutingAreaEntered] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateInConnectedMode.watch : Watch updateInConnectedMode where read := occasions [routingAreaUpdate]

/-- After "No Suitable Cells In Location Area" or "In Tracking Area", the phone attempts to find another LA or TA of the same PLMN or SNPN, or of an equivalent one, and attempts registration if it finds one. If it finds none, it follows the PLMN or, in SNPN access operation mode, the SNPN selection procedure of its mode, automatic or manual. -/
abbrev anotherAreaSought : Rule (IdleDeed [looksForAnotherArea, registersInAnotherArea, automaticProcedure, manualProcedure, automaticSnpnProcedure, manualSnpnProcedure]) where
  sources := [⟨"23.122", "4.5.5"⟩, ⟨"23.122", "5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is unansweredArea ∧ (x.deed = looksForAnotherArea ∨ (x.deed = registersInAnotherArea ∧ x.is otherAreaFound) ∨ (x.is noOtherArea ∧ ((x.deed = automaticProcedure ∧ ¬ x.is snpnMode ∧ x.is automaticMode) ∨ (x.deed = manualProcedure ∧ ¬ x.is snpnMode ∧ x.is manualMode) ∨ (x.deed = automaticSnpnProcedure ∧ x.is snpnMode ∧ x.is automaticMode) ∨ (x.deed = manualSnpnProcedure ∧ x.is snpnMode ∧ x.is manualMode))))
  demands x := x.done = true
  respected := { deed := looksForAnotherArea, known := [unansweredArea] }
  broken := { deed := looksForAnotherArea, done := false, known := [unansweredArea] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anotherAreaSought.watch : Watch anotherAreaSought where read := occasions [looksForAnotherArea, registersInAnotherArea, automaticProcedure, manualProcedure, automaticSnpnProcedure, manualSnpnProcedure]

def lrRequestsScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.cause, switchedOn), (.fact, noLrNeeded), (.deed, entersUpdateState servicesConcerned updatedState)] ++
  story 5 "ue 2" [(.fact, isUe), (.cause, switchedOn), (.fact, needsLr), (.deed, makesLrRequest)] ++
  story 9 "ue 3" [(.fact, isUe), (.cause, idleAgain), (.deed, selectsStateAfterConnection)] ++
  story 11 "ue 4" [(.fact, isUe), (.fact, idleNow), (.fact, atLeastOneNotUpdated), (.cause, cellChanged), (.deed, requestsLr normalUpdating)] ++
  story 16 "ue 5" [(.fact, isUe), (.fact, attachedForPs), (.fact, inS1), (.cause, newPlmnEntered), (.deed, areaUpdate)] ++
  story 21 "ue 6" [(.fact, isUe), (.fact, attachedForRlos), (.cause, newPlmnEntered), (.deed, trackingAreaUpdate)] ++
  story 25 "ue 7" [(.fact, isUe), (.fact, attachedForPs), (.fact, attachWithImsiConfigured), (.cause, newPlmnEntered), (.deed, requestsLr attachWithImsiAsIdentity)] ++
  story 30 "ue 8" [(.fact, isUe), (.fact, attachDetachApplies), (.fact, activatedInSameArea), (.fact, hasStatus nonGprs statusUpdated), (.cause, activated), (.deed, requestsLr imsiAttach)] ++
  story 36 "ue 9" [(.fact, isUe), (.fact, attachDetachApplies), (.fact, hasStatus nonGprs statusUpdated), (.cause, deactivated), (.deed, imsiDetach)] ++
  story 41 "ue 10" [(.fact, isUe), (.omission, requestsLr imsiAttach)] ++
  story 43 "network 11" [(.fact, isUe), (.omission, acknowledgesDetach)] ++
  story 45 "ue 12" [(.fact, isUe), (.fact, isGprsPhone), (.cause, activated), (.deed, requestsLr gprsAttach)] ++
  story 49 "ue 13" [(.fact, isUe), (.fact, isGprsPhone), (.deed, gprsAttachDetach)] ++
  story 52 "ue 14" [(.fact, isUe), (.fact, combinedRequest), (.cause, mscNotReachable), (.deed, fallsBackToGprsOnly)] ++
  story 56 "ue 15" [(.fact, isUe), (.fact, combinedRequest), (.cause, isRejected gprsNotAllowed), (.deed, locationUpdating)] ++
  story 60 "ue 16" [(.fact, isUe), (.fact, supportsMint), (.fact, needsDisasterRegistration), (.deed, requestsLr disasterRegistrationUpdating)] ++
  story 64 "ue 17" [(.fact, isUe), (.fact, isGprsPhone), (.fact, attachedBoth), (.fact, simultaneousOperation), (.fact, inConnectedMode), (.cause, newRoutingAreaEntered), (.deed, routingAreaUpdate)] ++
  story 71 "ue 18" [(.fact, isUe), (.fact, unansweredArea), (.deed, looksForAnotherArea)]

def lrRequestsSubject : Subject where
  title := "23.122: when a location registration is requested"
  members := [⟨updatedWithoutRequest.watch⟩, ⟨requestWhenNeeded.watch⟩, ⟨stateAfterConnection.watch⟩, ⟨normalUpdatingRequested.watch⟩,
    ⟨updateOnNewPlmn.watch⟩, ⟨updateOnNewPlmnForRlos.watch⟩, ⟨attachesWithImsi.watch⟩, ⟨attachesAtActivation.watch⟩,
    ⟨detachesAtDeactivation.watch⟩, ⟨noAttachWithoutIndicator.watch⟩, ⟨detachNotAcknowledged.watch⟩, ⟨gprsAttachAtActivation.watch⟩,
    ⟨gprsProceduresIndependent.watch⟩, ⟨updatingAfterCombined.watch⟩, ⟨updatingAfterGprsRefusal.watch⟩, ⟨disasterRequests.watch⟩,
    ⟨updateInConnectedMode.watch⟩, ⟨anotherAreaSought.watch⟩]
  scenario := lrRequestsScenario
  together := Or.inr (by decide +kernel)

/-! ## What the location registration process excludes -/

/-- A phone attached for PS services that enters a new PLMN, configured to attach with IMSI at a change of PLMN, does not perform a routing area or tracking area update when the new PLMN is neither the registered PLMN nor an equivalent one: condition c) fails, and the attach with IMSI is due instead. One attached for access to RLOS follows its own requirement. -/
abbrev noUpdateWhenAttachDue : Rule (IdleDeed [areaUpdate]) where
  sources := [⟨"23.122", "4.5.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is newPlmnEntered ∧ x.is attachedForPs ∧ ¬ x.is attachedForRlos ∧ x.is attachWithImsiConfigured ∧ ¬ x.is newIsRegistered ∧ ¬ x.is newIsEquivalent
  demands x := x.done = false
  respected := { deed := areaUpdate, done := false, known := [attachedForPs, attachWithImsiConfigured, newPlmnEntered] }
  broken := { deed := areaUpdate, known := [attachedForPs, attachWithImsiConfigured, newPlmnEntered] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUpdateWhenAttachDue.watch : Watch noUpdateWhenAttachDue where read := occasions [areaUpdate]

/-- A phone activated, or back in the active state, in another registration area than the one where it was deactivated makes no request indicating IMSI attach: normal location updating is due instead. -/
abbrev noImsiAttachElsewhere : Rule (IdleDeed [requestsLr imsiAttach]) where
  sources := [⟨"23.122", "4.5.2"⟩, ⟨"23.122", "4.5.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is activated ∧ x.is activatedElsewhere
  demands x := x.done = false
  respected := { deed := requestsLr imsiAttach, done := false, known := [attachDetachApplies, activatedElsewhere, activated] }
  broken := { deed := requestsLr imsiAttach, known := [attachDetachApplies, activatedElsewhere, activated] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noImsiAttachElsewhere.watch : Watch noImsiAttachElsewhere where read := occasions [requestsLr imsiAttach]

/-- At power down or removal of the SIM, the phone sends no IMSI detach message if its update status is not UPDATED. -/
abbrev noDetachUnlessUpdated : Rule (IdleDeed [imsiDetach]) where
  sources := [⟨"23.122", "4.5.4"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is deactivated ∧ ¬ x.is (hasStatus nonGprs statusUpdated)
  demands x := x.done = false
  respected := { deed := imsiDetach, done := false, known := [attachDetachApplies, deactivated] }
  broken := { deed := imsiDetach, known := [attachDetachApplies, deactivated] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noDetachUnlessUpdated.watch : Watch noDetachUnlessUpdated where read := occasions [imsiDetach]

/-- The lists of forbidden areas and PLMNs are there to stop repeated attempts: in idle mode, a phone that enters a new registration area, or the one of the stored identity, while its LAI, TAI or PLMN identity is in one of these lists makes no request indicating normal updating, unless another event of 4.5.2 asks for one. -/
abbrev noUpdatingInForbiddenArea : Rule (IdleDeed [requestsLr normalUpdating]) where
  sources := [⟨"23.122", "4.5.2"⟩, ⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is idleNow ∧ (x.is newAreaEntered ∨ x.is sameAreaEntered) ∧ x.is inForbiddenAreaOrPlmn ∧ normalUpdatingAsked x.known = false ∧ ¬ x.is unknownInRegister
  demands x := x.done = false
  respected := { deed := requestsLr normalUpdating, done := false, known := [newAreaEntered, idleNow, statusIsUpdated, inForbiddenAreaOrPlmn] }
  broken := { deed := requestsLr normalUpdating, known := [newAreaEntered, idleNow, statusIsUpdated, inForbiddenAreaOrPlmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUpdatingInForbiddenArea.watch : Watch noUpdatingInForbiddenArea where read := occasions [requestsLr normalUpdating]

/-- Nor does a phone attached for PS services other than RLOS, or registered via NG-RAN, perform the routing area, tracking area or registration update for entering a new PLMN while the LAI, TAI or PLMN identity of the serving cell is in one of these lists, unless it has a PDN connection for emergency bearer services or a PDU session for emergency services. A PLMN that the user selected in manual mode is not held back by the lists. -/
abbrev noUpdateInForbiddenPlmn : Rule (IdleDeed [areaUpdate, mobilityRegistration]) where
  sources := [⟨"23.122", "4.5.2"⟩, ⟨"23.122", "3.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is newPlmnEntered ∧ x.is inForbiddenAreaOrPlmn ∧ ¬ x.is emergencyPdnConnection ∧ ¬ x.is emergencyPduSession ∧ ¬ x.is onUserSelected ∧ ¬ x.is attachedForRlos
  demands x := x.done = false
  respected := { deed := areaUpdate, done := false, known := [attachedForPs, inS1, inForbiddenAreaOrPlmn, newPlmnEntered] }
  broken := { deed := areaUpdate, known := [attachedForPs, inS1, inForbiddenAreaOrPlmn, newPlmnEntered] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUpdateInForbiddenPlmn.watch : Watch noUpdateInForbiddenPlmn where read := occasions [areaUpdate, mobilityRegistration]

def lrExclusionsScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, attachedForPs), (.fact, attachWithImsiConfigured), (.cause, newPlmnEntered), (.omission, areaUpdate)] ++
  story 6 "ue 2" [(.fact, isUe), (.fact, attachDetachApplies), (.fact, activatedElsewhere), (.cause, activated), (.omission, requestsLr imsiAttach)] ++
  story 11 "ue 3" [(.fact, isUe), (.fact, attachDetachApplies), (.cause, deactivated), (.omission, imsiDetach)] ++
  story 15 "ue 4" [(.fact, isUe), (.fact, idleNow), (.fact, statusIsUpdated), (.fact, inForbiddenAreaOrPlmn), (.cause, newAreaEntered), (.omission, requestsLr normalUpdating)] ++
  story 21 "ue 5" [(.fact, isUe), (.fact, attachedForPs), (.fact, inS1), (.fact, inForbiddenAreaOrPlmn), (.cause, newPlmnEntered), (.omission, areaUpdate)]

def lrExclusionsSubject : Subject where
  title := "23.122: what the location registration process excludes"
  members := [⟨noUpdateWhenAttachDue.watch⟩, ⟨noImsiAttachElsewhere.watch⟩, ⟨noDetachUnlessUpdated.watch⟩, ⟨noUpdatingInForbiddenArea.watch⟩, ⟨noUpdateInForbiddenPlmn.watch⟩]
  scenario := lrExclusionsScenario
  together := Or.inr (by decide +kernel)

/-! ## Periodic location registration -/

/-- A periodic timer is loaded, when it starts, with a random value between 0 and the time-out value; at expiry, and on return to idle mode or Standby state, with the time-out value; and when the time-out value changes, so that the new time to expiry is the old one modulo the new time-out value. -/
abbrev periodicValue : Rule PeriodicLoad where
  sources := [⟨"23.122", "4.5.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.occasion ∈ [atStart, atExpiry, atReturn, atChange]
  demands x := if x.occasion = atStart then x.loaded ≤ x.timeout else if x.occasion = atChange then x.loaded = x.left % x.timeout else x.loaded = x.timeout
  respected := { occasion := atChange, timeout := 3600, left := 5000, loaded := 1400 }
  broken := { occasion := atChange, timeout := 3600, left := 5000, loaded := 3600 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicValue.watch : Watch periodicValue where read := carried "loads the periodic timer"

/-- The time-out value of the periodic location updating timer is within the range of 1 to 255 deci-hours, in steps of 1 deci-hour. -/
abbrev periodicRange : Rule PeriodicLoad where
  sources := [⟨"23.122", "4.5.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.timer = periodicLuTimer
  demands x := x.timeout % 360 = 0 ∧ 360 ≤ x.timeout ∧ x.timeout ≤ 255 * 360
  respected := { occasion := atExpiry, timeout := 3600, loaded := 3600 }
  broken := { occasion := atExpiry, timeout := 3700, loaded := 3700 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicRange.watch : Watch periodicRange where read := carried "loads the periodic timer"

/-- Deeds: the phone implements this periodic timer; it loads it, on one of the occasions of `PeriodicLoad`, and starts it. -/
def implementsTimer (timer : String) : Act := { verb := "implements", name := timer }
def loadsAndStarts (timer : String) : Act := { verb := "loads and starts", name := timer }

/-- The phone implements the periodic timer of each operation that it supports: periodic location updating for non-GPRS, periodic routing area update for GPRS, periodic tracking area update for EPS, periodic registration update for 5GS. -/
abbrev periodicTimersImplemented : Rule (IdleDeed [implementsTimer periodicLuTimer, implementsTimer periodicRauTimer, implementsTimer periodicTauTimer, implementsTimer periodicRegTimer]) where
  sources := [⟨"23.122", "4.5.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.deed = implementsTimer periodicLuTimer ∧ x.is supportsNonGprsOperation) ∨ (x.deed = implementsTimer periodicRauTimer ∧ x.is supportsGprsOperation) ∨ (x.deed = implementsTimer periodicTauTimer ∧ x.is supportsEpsOperation) ∨ (x.deed = implementsTimer periodicRegTimer ∧ x.is supports5gsOperation)
  demands x := x.done = true
  respected := { deed := implementsTimer periodicLuTimer, known := [supportsNonGprsOperation] }
  broken := { deed := implementsTimer periodicLuTimer, done := false, known := [supportsNonGprsOperation] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicTimersImplemented.watch : Watch periodicTimersImplemented where read := occasions [implementsTimer periodicLuTimer, implementsTimer periodicRauTimer, implementsTimer periodicTauTimer, implementsTimer periodicRegTimer]

/-- A periodic timer that is not running is loaded and started upon switch on, or when the system information indicates that periodic location registration shall be applied. Each is loaded again at its expiry and when its time-out value changes; when the phone returns to idle mode, the timers for location updating, tracking area update and registration update (the latter unless it already runs because of the strictly periodic registration feature); at the transition from Ready to Standby state, the one for routing area update. -/
abbrev periodicTimerStarts : Rule (IdleDeed (periodicTimers.map fun t => loadsAndStarts t.1)) where
  sources := [⟨"23.122", "4.5.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (¬ x.is timerAlreadyRuns ∧ (x.is switchedOn ∨ x.is periodicIndicated)) ∨ (x.is timeoutChanged ∧ x.is timeoutConcerned) ∨ (periodicTimers.any fun t => x.deed.name == t.1 && x.is (expires t.1)) = true ∨ (x.is idleAgain ∧ ¬ (x.deed = loadsAndStarts periodicRauTimer) ∧ ¬ (x.deed = loadsAndStarts periodicRegTimer ∧ x.is timerAlreadyRuns)) ∨ (x.is returnsToStandby ∧ x.deed = loadsAndStarts periodicRauTimer)
  demands x := x.done = true
  respected := { deed := loadsAndStarts periodicLuTimer, known := [periodicIndicated] }
  broken := { deed := loadsAndStarts periodicLuTimer, done := false, known := [periodicIndicated] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicTimerStarts.watch : Watch periodicTimerStarts where read := occasions (periodicTimers.map fun t => loadsAndStarts t.1)

/-- Another occasion on which a periodic timer is loaded again: its expiry, a change of its time-out value, the return to idle mode or to Standby state. -/
def otherLoadOccasion (known : List Act) (deed : Act) : Bool :=
  (known.contains timeoutChanged && known.contains timeoutConcerned) || periodicTimers.any (fun t => deed.name == t.1 && known.contains (expires t.1)) || known.contains idleAgain || known.contains returnsToStandby

/-- At switch on, or when the system information indicates that periodic location registration shall be applied, a periodic timer that already runs is not loaded and started again, unless another occasion of 4.5.3 asks for it. -/
abbrev periodicNotRestarted : Rule (IdleDeed (periodicTimers.map fun t => loadsAndStarts t.1)) where
  sources := [⟨"23.122", "4.5.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is switchedOn ∨ x.is periodicIndicated) ∧ x.is timerAlreadyRuns ∧ otherLoadOccasion x.known x.deed = false
  demands x := x.done = false
  respected := { deed := loadsAndStarts periodicLuTimer, done := false, known := [timerAlreadyRuns, periodicIndicated] }
  broken := { deed := loadsAndStarts periodicLuTimer, known := [timerAlreadyRuns, periodicIndicated] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicNotRestarted.watch : Watch periodicNotRestarted where read := occasions (periodicTimers.map fun t => loadsAndStarts t.1)

/-- At the expiry of a periodic timer, the phone makes the periodic request that corresponds to it if the update status of its services is UPDATED, unless it is attached for emergency bearer services or registered for emergency services. The timers for location updating, tracking area update and registration update trigger none during connected mode, that for routing area update none during Ready state, and that for location updating none after a successful combined routing area update until the phone starts using the location updating procedure. -/
abbrev periodicRequests : Rule (IdleDeed (periodicTimers.map fun t => requestsLr t.2.1)) where
  sources := [⟨"23.122", "4.5.2"⟩, ⟨"23.122", "4.5.3"⟩, ⟨"23.122", "5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (periodicTimers.any fun t => x.deed == requestsLr t.2.1 && (x.is (expires t.1) && x.is (hasStatus t.2.2.1 statusUpdated) || t.2.2.2.any x.is)) = true
  demands x := x.done = !(onEmergencyOnly x.known || periodicTimers.any fun t => x.deed == requestsLr t.2.1 && t.2.2.2.any x.is)
  respected := { deed := requestsLr periodicLocationUpdating, known := [hasStatus nonGprs statusUpdated, expires periodicLuTimer] }
  broken := { deed := requestsLr periodicLocationUpdating, done := false, known := [hasStatus nonGprs statusUpdated, expires periodicLuTimer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def periodicRequests.watch : Watch periodicRequests where read := occasions (periodicTimers.map fun t => requestsLr t.2.1)

/-- If a periodic timer expires while the phone is attached for emergency bearer services or registered for emergency services, it locally detaches instead of performing periodic location registration. -/
abbrev localDetachInstead : Rule (IdleDeed [detachesLocally]) where
  sources := [⟨"23.122", "4.5.3"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is attachedForEmergency ∨ x.is registeredForEmergency) ∧ (periodicTimers.any fun t => x.is (expires t.1)) = true
  demands x := x.done = true
  respected := { deed := detachesLocally, known := [registeredForEmergency, expires periodicRegTimer] }
  broken := { deed := detachesLocally, done := false, known := [registeredForEmergency, expires periodicRegTimer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localDetachInstead.watch : Watch localDetachInstead where read := occasions [detachesLocally]

def periodicLrScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, supportsNonGprsOperation), (.deed, implementsTimer periodicLuTimer)] ++
  story 4 "ue 2" [(.fact, isUe), (.cause, periodicIndicated), (.deed, loadsAndStarts periodicLuTimer)] ++
  story 7 "ue 3" [(.fact, isUe), (.fact, hasStatus nonGprs statusUpdated), (.cause, expires periodicLuTimer), (.deed, requestsLr periodicLocationUpdating)] ++
  story 11 "ue 4" [(.fact, isUe), (.fact, registeredForEmergency), (.cause, expires periodicRegTimer), (.deed, detachesLocally)] ++
  story 15 "ue 5" [(.deed, loadsPeriodic { occasion := atExpiry, timeout := 3600, loaded := 3600 })] ++
  story 16 "ue 6" [(.fact, isUe), (.fact, timerAlreadyRuns), (.cause, periodicIndicated), (.omission, loadsAndStarts periodicLuTimer)]

def periodicLrSubject : Subject where
  title := "23.122: periodic location registration"
  members := [⟨periodicValue.watch⟩, ⟨periodicRange.watch⟩, ⟨periodicTimersImplemented.watch⟩, ⟨periodicTimerStarts.watch⟩,
    ⟨periodicRequests.watch⟩, ⟨localDetachInstead.watch⟩, ⟨periodicNotRestarted.watch⟩]
  scenario := periodicLrScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
