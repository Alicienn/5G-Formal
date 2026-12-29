import FiveG.Nas.Reading

/-! How the UE-initiated procedure is completed (24.501 5.5.2.2.2 to 5.5.2.2.5), and what happens to PDU sessions in either procedure (with 5.5.2.1, 5.5.2.3.1, 5.5.2.3.2). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## The network completes the UE-initiated procedure -/

/-- When the DEREGISTRATION REQUEST is received and does not indicate "switch off", the AMF sends a DEREGISTRATION ACCEPT to the UE. -/
abbrev acceptsDeregistration : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot asksSwitchOff ∧ x.concerns [comesToSend networkAcceptName]
  demands x := x.done = true
  respected := { facts := [(asksSwitchOff, false)], deed := comesToSend networkAcceptName, done := true }
  broken := { facts := [(asksSwitchOff, false)], deed := comesToSend networkAcceptName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptsDeregistration.watch : Watch acceptsDeregistration where read := networkSteps (gets ueRequestName)

/-- A DEREGISTRATION REQUEST that indicates "switch off" gets no DEREGISTRATION ACCEPT. -/
abbrev noAcceptForSwitchOff : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is asksSwitchOff ∧ x.concerns [comesToSend networkAcceptName]
  demands x := x.done = false
  respected := { facts := [(asksSwitchOff, true)], deed := comesToSend networkAcceptName, done := false }
  broken := { facts := [(asksSwitchOff, true)], deed := comesToSend networkAcceptName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAcceptForSwitchOff.watch : Watch noAcceptForSwitchOff where read := networkSteps (gets ueRequestName)

/-- For "switch off", the procedure is completed when the AMF receives the DEREGISTRATION REQUEST. -/
abbrev switchOffCompletesAtReceipt : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is asksSwitchOff ∧ x.concerns [completes ueDeregistration]
  demands x := x.done = true
  respected := { facts := [(asksSwitchOff, true)], deed := completes ueDeregistration, done := true }
  broken := { facts := [(asksSwitchOff, true)], deed := completes ueDeregistration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def switchOffCompletesAtReceipt.watch : Watch switchOffCompletesAtReceipt where read := networkSteps (gets ueRequestName)

/-- A DEREGISTRATION ACCEPT is sent for a DEREGISTRATION REQUEST of the UE that does not indicate "switch off", and for nothing else. -/
abbrev acceptAnswersRequest : Rule (Step (sendsKind networkAcceptName)) where
  sources := [⟨"24.501", "5.5.2.2.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.deed = sendsKind networkAcceptName ∧ x.done = true
  demands x := x.is peerUnderWay
  respected := { facts := [(peerUnderWay, true)], deed := sendsKind networkAcceptName, done := true }
  broken := { facts := [(peerUnderWay, false)], deed := sendsKind networkAcceptName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptAnswersRequest.watch : Watch acceptAnswersRequest where read := networkSteps (sendsKind networkAcceptName)

/-- When the request is for 3GPP access, or for both, the UE is marked as inactive in the AMF for 5GS services for 3GPP access, and the AMF enters 5GMM-DEREGISTERED for 3GPP access. -/
abbrev marksInactive3gpp : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (requestFor .gpp) ∧ x.concerns [marksInactive .gpp, (enters deregistered).over .gpp]
  demands x := x.done = true
  respected := { facts := [(requestFor .gpp, true)], deed := marksInactive .gpp, done := true }
  broken := { facts := [(requestFor .gpp, true)], deed := marksInactive .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marksInactive3gpp.watch : Watch marksInactive3gpp where read := networkSteps (gets ueRequestName)

/-- When the request is for non-3GPP access, or for both, the UE is marked as inactive in the AMF for 5GS services for non-3GPP access, and the AMF enters 5GMM-DEREGISTERED for non-3GPP access. -/
abbrev marksInactiveNon3gpp : Rule (Step (gets ueRequestName)) where
  sources := [⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (requestFor .non) ∧ x.concerns [marksInactive .non, (enters deregistered).over .non]
  demands x := x.done = true
  respected := { facts := [(requestFor .non, true)], deed := marksInactive .non, done := true }
  broken := { facts := [(requestFor .non, true)], deed := marksInactive .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marksInactiveNon3gpp.watch : Watch marksInactiveNon3gpp where read := networkSteps (gets ueRequestName)

/-- When the AMF enters 5GMM-DEREGISTERED for 3GPP access, it deletes the stored UE radio capability information or UE radio capability ID, if any. -/
abbrev forgetsRadioCapability : Rule (Step ((enters deregistered).over .gpp)) where
  sources := [⟨"24.501", "5.5.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.concerns [deletes radioCapability]
  demands x := x.done = true
  respected := { facts := [], deed := deletes radioCapability, done := true }
  broken := { facts := [], deed := deletes radioCapability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgetsRadioCapability.watch : Watch forgetsRadioCapability where read := networkSteps ((enters deregistered).over .gpp)

/-! ## The UE completes the UE-initiated procedure -/

/-- When it receives DEREGISTRATION ACCEPT, the UE stops T3521 and deletes any stored SUCI. -/
abbrev stopsT3521AtAccept : Rule (Step (gets networkAcceptName)) where
  sources := [⟨"24.501", "5.5.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [stops t3521, deletes suciItem]
  demands x := x.done = true
  respected := { facts := [], deed := stops t3521, done := true }
  broken := { facts := [], deed := stops t3521, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsT3521AtAccept.watch : Watch stopsT3521AtAccept where read := ueSteps (gets networkAcceptName)

/-- When it receives DEREGISTRATION ACCEPT, the UE stops T3519 if it is running. -/
abbrev stopsT3519AtAccept : Rule (Step (gets networkAcceptName)) where
  sources := [⟨"24.501", "5.5.2.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (runs t3519) ∧ x.concerns [stops t3519]
  demands x := x.done = true
  respected := { facts := [(runs t3519, true)], deed := stops t3519, done := true }
  broken := { facts := [(runs t3519, true)], deed := stops t3519, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsT3519AtAccept.watch : Watch stopsT3519AtAccept where read := ueSteps (gets networkAcceptName)

/-- A UE that supports N1 mode only, once it has de-registered over 3GPP access because 5GS services are disabled and not for switch off, enters 5GMM-NULL for 3GPP access. -/
abbrev nullOver3gpp : Rule (Step ueCompletes) where
  sources := [⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is n1ModeOnly ∧ x.isNot asksSwitchOff ∧ x.is (requestFor .gpp) ∧ x.reason = disabling5gs ∧ x.concerns [(enters nullState).over .gpp]
  demands x := x.done = true
  respected := { facts := [(n1ModeOnly, true), (asksSwitchOff, false), (requestFor .gpp, true)], reason := disabling5gs, deed := (enters nullState).over .gpp, done := true }
  broken := { facts := [(n1ModeOnly, true), (asksSwitchOff, false), (requestFor .gpp, true)], reason := disabling5gs, deed := (enters nullState).over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullOver3gpp.watch : Watch nullOver3gpp where read := ueSteps ueCompletes

/-- A UE that supports N1 mode only, once it has de-registered over 3GPP access for another reason than the disabling of 5GS services, and not for switch off, enters 5GMM-DEREGISTERED for 3GPP access. -/
abbrev deregisteredOver3gpp : Rule (Step ueCompletes) where
  sources := [⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is n1ModeOnly ∧ x.isNot asksSwitchOff ∧ x.is (requestFor .gpp) ∧ x.notDueTo [disabling5gs] ∧ x.concerns [(enters deregistered).over .gpp]
  demands x := x.done = true
  respected := { facts := [(n1ModeOnly, true), (asksSwitchOff, false), (requestFor .gpp, true)], reason := otherReason, deed := (enters deregistered).over .gpp, done := true }
  broken := { facts := [(n1ModeOnly, true), (asksSwitchOff, false), (requestFor .gpp, true)], reason := otherReason, deed := (enters deregistered).over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregisteredOver3gpp.watch : Watch deregisteredOver3gpp where read := ueSteps ueCompletes

/-- Once it has de-registered over non-3GPP access because 5GS services are disabled, not for switch off, the UE enters 5GMM-NULL for non-3GPP access. -/
abbrev nullOverNon3gpp : Rule (Step ueCompletes) where
  sources := [⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot asksSwitchOff ∧ x.is (requestFor .non) ∧ x.reason = disabling5gs ∧ x.concerns [(enters nullState).over .non]
  demands x := x.done = true
  respected := { facts := [(asksSwitchOff, false), (requestFor .non, true)], reason := disabling5gs, deed := (enters nullState).over .non, done := true }
  broken := { facts := [(asksSwitchOff, false), (requestFor .non, true)], reason := disabling5gs, deed := (enters nullState).over .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullOverNon3gpp.watch : Watch nullOverNon3gpp where read := ueSteps ueCompletes

/-- Once it has de-registered over non-3GPP access for another reason than the disabling of 5GS services, not for switch off, the UE enters 5GMM-DEREGISTERED for non-3GPP access. -/
abbrev deregisteredOverNon3gpp : Rule (Step ueCompletes) where
  sources := [⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot asksSwitchOff ∧ x.is (requestFor .non) ∧ x.notDueTo [disabling5gs] ∧ x.concerns [(enters deregistered).over .non]
  demands x := x.done = true
  respected := { facts := [(asksSwitchOff, false), (requestFor .non, true)], reason := otherReason, deed := (enters deregistered).over .non, done := true }
  broken := { facts := [(asksSwitchOff, false), (requestFor .non, true)], reason := otherReason, deed := (enters deregistered).over .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregisteredOverNon3gpp.watch : Watch deregisteredOverNon3gpp where read := ueSteps ueCompletes

/-- If the procedure is for 3GPP access or for both, a UE in single-registration mode additionally proceeds as 24.301 5.5.2.2.2 says for DETACH ACCEPT. -/
abbrev proceedsAsDetachAccept : Rule (Step ueCompletes) where
  sources := [⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.concerns [performs asDetachAccept]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := performs asDetachAccept, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := performs asDetachAccept, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proceedsAsDetachAccept.watch : Watch proceedsAsDetachAccept where read := ueSteps ueCompletes

/-- A UE that is not in single-registration mode, or that de-registers for non-3GPP access only, does not proceed as for DETACH ACCEPT. -/
abbrev noDetachAcceptOtherwise : Rule (Step ueCompletes) where
  sources := [⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isNot singleRegistration ∨ x.isNot (requestFor .gpp)) ∧ x.concerns [performs asDetachAccept]
  demands x := x.done = false
  respected := { facts := [(singleRegistration, false)], deed := performs asDetachAccept, done := false }
  broken := { facts := [(singleRegistration, false)], deed := performs asDetachAccept, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noDetachAcceptOtherwise.watch : Watch noDetachAcceptOtherwise where read := ueSteps ueCompletes

/-- If the UE supports A/Gb or Iu mode and the procedure was performed neither because the last running Tsor-cm timer expired or was stopped, nor as part of the eCall inactivity procedure, nor for switch off, the UE disables the N1 mode capability for 3GPP access. -/
abbrev disablesN1AfterDeregistration : Rule (Step ueCompletes) where
  sources := [⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is supportsAGbOrIu ∧ x.is (requestFor .gpp) ∧ x.isNot asksSwitchOff ∧ x.notDueTo [steering, eCallInactivity, switchOff] ∧ x.concerns [disablesN1 .gpp]
  demands x := x.done = true
  respected := { facts := [(supportsAGbOrIu, true), (requestFor .gpp, true), (asksSwitchOff, false)], reason := otherReason, deed := disablesN1 .gpp, done := true }
  broken := { facts := [(supportsAGbOrIu, true), (requestFor .gpp, true), (asksSwitchOff, false)], reason := otherReason, deed := disablesN1 .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disablesN1AfterDeregistration.watch : Watch disablesN1AfterDeregistration where read := ueSteps ueCompletes

/-- After a procedure for one of these three reasons, the UE does not disable the N1 mode capability for 3GPP access because of it. -/
abbrev keepsN1AfterDeregistration : Rule (Step ueCompletes) where
  sources := [⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (requestFor .gpp) ∧ (x.reason ∈ [steering, eCallInactivity, switchOff] ∨ x.is asksSwitchOff) ∧ x.concerns [disablesN1 .gpp]
  demands x := x.done = false
  respected := { facts := [(requestFor .gpp, true)], reason := steering, deed := disablesN1 .gpp, done := false }
  broken := { facts := [(requestFor .gpp, true)], reason := steering, deed := disablesN1 .gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsN1AfterDeregistration.watch : Watch keepsN1AfterDeregistration where read := ueSteps ueCompletes

/-! ## PDU sessions -/

/-- When the AMF receives a DEREGISTRATION REQUEST: the AMF triggers the SMF to perform a local release of each PDU session over an access that the procedure is for. -/
abbrev amfReleasesSessions : Rule (Step (gets ueRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := ((x.isNot maSession ∧ x.is (sessionOn .gpp) ∧ x.is (requestFor .gpp)) ∨ (x.isNot maSession ∧ x.is (sessionOn .non) ∧ x.is (requestFor .non))) ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, true)], deed := releases, done := true }
  broken := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, true)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfReleasesSessions.watch : Watch amfReleasesSessions where read := networkSteps (gets ueRequestName) .session

/-- When the AMF receives a DEREGISTRATION REQUEST: the PDU sessions released are those over the accesses that the procedure is for, and no others. -/
abbrev amfKeepsOtherSessions : Rule (Step (gets ueRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (∀ a ∈ Access.all, x.is (sessionOn a) → x.isNot (requestFor a)) ∧ (∃ a ∈ Access.all, x.is (sessionOn a)) ∧ x.concerns [releases]
  demands x := x.done = false
  respected := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, false)], deed := releases, done := false }
  broken := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, false)], deed := releases, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfKeepsOtherSessions.watch : Watch amfKeepsOtherSessions where read := networkSteps (gets ueRequestName) .session

/-- When the AMF receives a DEREGISTRATION REQUEST: the AMF triggers the SMF to perform a local release of an MA PDU session with user plane resources established on 3GPP access only, if the procedure is for this access. -/
abbrev amfReleasesMa3gpp : Rule (Step (gets ueRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is maSession ∧ x.is (sessionOn .gpp) ∧ x.isNot (sessionOn .non) ∧ x.is (requestFor .gpp) ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := releases, done := true }
  broken := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfReleasesMa3gpp.watch : Watch amfReleasesMa3gpp where read := networkSteps (gets ueRequestName) .session

/-- When the AMF receives a DEREGISTRATION REQUEST: if an MA PDU session has user plane resources on both accesses, in the same PLMN or in different PLMNs, those on 3GPP access are released, if the procedure is for this access. -/
abbrev amfFreesUserPlane3gpp : Rule (Step (gets ueRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is maSession ∧ x.is (sessionOn .gpp) ∧ x.is (sessionOn .non) ∧ x.is (requestFor .gpp) ∧ x.concerns [releasesUserPlane .gpp]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, true), (requestFor .gpp, true)], deed := releasesUserPlane .gpp, done := true }
  broken := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, true), (requestFor .gpp, true)], deed := releasesUserPlane .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfFreesUserPlane3gpp.watch : Watch amfFreesUserPlane3gpp where read := networkSteps (gets ueRequestName) .session

/-- When the AMF receives a DEREGISTRATION REQUEST: the AMF triggers the SMF to perform a local release of an MA PDU session with user plane resources established on non-3GPP access only, if the procedure is for this access. -/
abbrev amfReleasesMaNon3gpp : Rule (Step (gets ueRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is maSession ∧ x.is (sessionOn .non) ∧ x.isNot (sessionOn .gpp) ∧ x.is (requestFor .non) ∧ ¬ x.is pdnLeg ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (sessionOn .non, true), (sessionOn .gpp, false), (requestFor .non, true)], deed := releases, done := true }
  broken := { facts := [(maSession, true), (sessionOn .non, true), (sessionOn .gpp, false), (requestFor .non, true)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfReleasesMaNon3gpp.watch : Watch amfReleasesMaNon3gpp where read := networkSteps (gets ueRequestName) .session

/-- When the AMF receives a DEREGISTRATION REQUEST: if an MA PDU session has user plane resources on both accesses, in the same PLMN or in different PLMNs, those on non-3GPP access are released, if the procedure is for this access. -/
abbrev amfFreesUserPlaneNon3gpp : Rule (Step (gets ueRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is maSession ∧ x.is (sessionOn .gpp) ∧ x.is (sessionOn .non) ∧ x.is (requestFor .non) ∧ x.concerns [releasesUserPlane .non]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, true), (requestFor .non, true)], deed := releasesUserPlane .non, done := true }
  broken := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, true), (requestFor .non, true)], deed := releasesUserPlane .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfFreesUserPlaneNon3gpp.watch : Watch amfFreesUserPlaneNon3gpp where read := networkSteps (gets ueRequestName) .session

/-- When the AMF receives a DEREGISTRATION REQUEST: if an MA PDU session has a PDN connection as a user-plane resource and user plane resources on non-3GPP access, the latter are released, if the procedure is for non-3GPP access. -/
abbrev amfFreesUserPlaneBesidePdn : Rule (Step (gets ueRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is maSession ∧ x.is pdnLeg ∧ x.is (sessionOn .non) ∧ x.is (requestFor .non) ∧ x.concerns [releasesUserPlane .non]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (pdnLeg, true), (sessionOn .non, true), (requestFor .non, true)], deed := releasesUserPlane .non, done := true }
  broken := { facts := [(maSession, true), (pdnLeg, true), (sessionOn .non, true), (requestFor .non, true)], deed := releasesUserPlane .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfFreesUserPlaneBesidePdn.watch : Watch amfFreesUserPlaneBesidePdn where read := networkSteps (gets ueRequestName) .session

/-- When the AMF receives a DEREGISTRATION REQUEST: if a PDU session that is released is associated with one or more multicast MBS sessions, the SMF considers the UE as removed from them. -/
abbrev amfLeavesMulticast : Rule (Step (gets ueRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["SMF", "network"]
  applies x := x.is inMulticast ∧ (∀ a ∈ Access.all, x.is (sessionOn a) → x.is (requestFor a)) ∧ (∃ a ∈ Access.all, x.is (sessionOn a)) ∧ ¬ x.is pdnLeg ∧ x.concerns [leavesMulticast]
  demands x := x.done = true
  respected := { facts := [(inMulticast, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := leavesMulticast, done := true }
  broken := { facts := [(inMulticast, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := leavesMulticast, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfLeavesMulticast.watch : Watch amfLeavesMulticast where read := networkSteps (gets ueRequestName) .session

/-- When the UE-initiated procedure is completed: the UE performs a local release of each PDU session over an access that the procedure is for. -/
abbrev ueReleasesSessions : Rule (Step ueCompletes .session) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ((x.isNot maSession ∧ x.is (sessionOn .gpp) ∧ x.is (requestFor .gpp)) ∨ (x.isNot maSession ∧ x.is (sessionOn .non) ∧ x.is (requestFor .non))) ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, true)], deed := releases, done := true }
  broken := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, true)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueReleasesSessions.watch : Watch ueReleasesSessions where read := ueSteps ueCompletes .session

/-- When the UE-initiated procedure is completed: the PDU sessions released are those over the accesses that the procedure is for, and no others. -/
abbrev ueKeepsOtherSessions : Rule (Step ueCompletes .session) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (∀ a ∈ Access.all, x.is (sessionOn a) → x.isNot (requestFor a)) ∧ (∃ a ∈ Access.all, x.is (sessionOn a)) ∧ x.concerns [releases]
  demands x := x.done = false
  respected := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, false)], deed := releases, done := false }
  broken := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, false)], deed := releases, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueKeepsOtherSessions.watch : Watch ueKeepsOtherSessions where read := ueSteps ueCompletes .session

/-- When the UE-initiated procedure is completed: the UE performs a local release of an MA PDU session with user plane resources established on 3GPP access only, if the procedure is for this access. -/
abbrev ueReleasesMa3gpp : Rule (Step ueCompletes .session) where
  sources := [⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is maSession ∧ x.is (sessionOn .gpp) ∧ x.isNot (sessionOn .non) ∧ x.is (requestFor .gpp) ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := releases, done := true }
  broken := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueReleasesMa3gpp.watch : Watch ueReleasesMa3gpp where read := ueSteps ueCompletes .session

/-- When the UE-initiated procedure is completed: if an MA PDU session has user plane resources on both accesses, in the same PLMN or in different PLMNs, those on 3GPP access are released, if the procedure is for this access. -/
abbrev ueFreesUserPlane3gpp : Rule (Step ueCompletes .session) where
  sources := [⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is maSession ∧ x.is (sessionOn .gpp) ∧ x.is (sessionOn .non) ∧ x.is (requestFor .gpp) ∧ x.concerns [releasesUserPlane .gpp]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, true), (requestFor .gpp, true)], deed := releasesUserPlane .gpp, done := true }
  broken := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, true), (requestFor .gpp, true)], deed := releasesUserPlane .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueFreesUserPlane3gpp.watch : Watch ueFreesUserPlane3gpp where read := ueSteps ueCompletes .session

/-- When the UE-initiated procedure is completed: the UE performs a local release of an MA PDU session with user plane resources established on non-3GPP access only, if the procedure is for this access. -/
abbrev ueReleasesMaNon3gpp : Rule (Step ueCompletes .session) where
  sources := [⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is maSession ∧ x.is (sessionOn .non) ∧ x.isNot (sessionOn .gpp) ∧ x.is (requestFor .non) ∧ ¬ x.is pdnLeg ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (sessionOn .non, true), (sessionOn .gpp, false), (requestFor .non, true)], deed := releases, done := true }
  broken := { facts := [(maSession, true), (sessionOn .non, true), (sessionOn .gpp, false), (requestFor .non, true)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueReleasesMaNon3gpp.watch : Watch ueReleasesMaNon3gpp where read := ueSteps ueCompletes .session

/-- When the UE-initiated procedure is completed: if an MA PDU session has user plane resources on both accesses, in the same PLMN or in different PLMNs, those on non-3GPP access are released, if the procedure is for this access. -/
abbrev ueFreesUserPlaneNon3gpp : Rule (Step ueCompletes .session) where
  sources := [⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is maSession ∧ x.is (sessionOn .gpp) ∧ x.is (sessionOn .non) ∧ x.is (requestFor .non) ∧ x.concerns [releasesUserPlane .non]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, true), (requestFor .non, true)], deed := releasesUserPlane .non, done := true }
  broken := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, true), (requestFor .non, true)], deed := releasesUserPlane .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueFreesUserPlaneNon3gpp.watch : Watch ueFreesUserPlaneNon3gpp where read := ueSteps ueCompletes .session

/-- When the UE-initiated procedure is completed: if an MA PDU session has a PDN connection as a user-plane resource and user plane resources on non-3GPP access, the latter are released, if the procedure is for non-3GPP access. -/
abbrev ueFreesUserPlaneBesidePdn : Rule (Step ueCompletes .session) where
  sources := [⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is maSession ∧ x.is pdnLeg ∧ x.is (sessionOn .non) ∧ x.is (requestFor .non) ∧ x.concerns [releasesUserPlane .non]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (pdnLeg, true), (sessionOn .non, true), (requestFor .non, true)], deed := releasesUserPlane .non, done := true }
  broken := { facts := [(maSession, true), (pdnLeg, true), (sessionOn .non, true), (requestFor .non, true)], deed := releasesUserPlane .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueFreesUserPlaneBesidePdn.watch : Watch ueFreesUserPlaneBesidePdn where read := ueSteps ueCompletes .session

/-- When the UE-initiated procedure is completed: if a PDU session that is released is associated with one or more multicast MBS sessions, the UE locally leaves them. -/
abbrev ueLeavesMulticast : Rule (Step ueCompletes .session) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.2.3"⟩, ⟨"24.501", "5.5.2.2.4"⟩, ⟨"24.501", "5.5.2.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is inMulticast ∧ (∀ a ∈ Access.all, x.is (sessionOn a) → x.is (requestFor a)) ∧ (∃ a ∈ Access.all, x.is (sessionOn a)) ∧ ¬ x.is pdnLeg ∧ x.concerns [leavesMulticast]
  demands x := x.done = true
  respected := { facts := [(inMulticast, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := leavesMulticast, done := true }
  broken := { facts := [(inMulticast, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := leavesMulticast, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueLeavesMulticast.watch : Watch ueLeavesMulticast where read := ueSteps ueCompletes .session

/-- When the network sends a DEREGISTRATION REQUEST: the AMF triggers the SMF to perform a local release of each PDU session over an access that the procedure is for. -/
abbrev amfOwnReleasesSessions : Rule (Step (sendsKind networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := ((x.isNot maSession ∧ x.is (sessionOn .gpp) ∧ x.is (requestFor .gpp)) ∨ (x.isNot maSession ∧ x.is (sessionOn .non) ∧ x.is (requestFor .non))) ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, true)], deed := releases, done := true }
  broken := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, true)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfOwnReleasesSessions.watch : Watch amfOwnReleasesSessions where read := networkSteps (sendsKind networkRequestName) .session

/-- When the network sends a DEREGISTRATION REQUEST: the PDU sessions released are those over the accesses that the procedure is for, and no others. -/
abbrev amfOwnKeepsOtherSessions : Rule (Step (sendsKind networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (∀ a ∈ Access.all, x.is (sessionOn a) → x.isNot (requestFor a)) ∧ (∃ a ∈ Access.all, x.is (sessionOn a)) ∧ x.concerns [releases]
  demands x := x.done = false
  respected := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, false)], deed := releases, done := false }
  broken := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, false)], deed := releases, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfOwnKeepsOtherSessions.watch : Watch amfOwnKeepsOtherSessions where read := networkSteps (sendsKind networkRequestName) .session

/-- When the network sends a DEREGISTRATION REQUEST: the AMF triggers the SMF to perform a local release of an MA PDU session with user plane resources established on 3GPP access only, if the procedure is for this access. -/
abbrev amfOwnReleasesMa3gpp : Rule (Step (sendsKind networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is maSession ∧ x.is (sessionOn .gpp) ∧ x.isNot (sessionOn .non) ∧ x.is (requestFor .gpp) ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := releases, done := true }
  broken := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfOwnReleasesMa3gpp.watch : Watch amfOwnReleasesMa3gpp where read := networkSteps (sendsKind networkRequestName) .session

/-- When the network sends a DEREGISTRATION REQUEST: the AMF triggers the SMF to perform a local release of an MA PDU session with user plane resources established on non-3GPP access only, if the procedure is for this access. -/
abbrev amfOwnReleasesMaNon3gpp : Rule (Step (sendsKind networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is maSession ∧ x.is (sessionOn .non) ∧ x.isNot (sessionOn .gpp) ∧ x.is (requestFor .non) ∧ ¬ x.is pdnLeg ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (sessionOn .non, true), (sessionOn .gpp, false), (requestFor .non, true)], deed := releases, done := true }
  broken := { facts := [(maSession, true), (sessionOn .non, true), (sessionOn .gpp, false), (requestFor .non, true)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfOwnReleasesMaNon3gpp.watch : Watch amfOwnReleasesMaNon3gpp where read := networkSteps (sendsKind networkRequestName) .session

/-- When the network sends a DEREGISTRATION REQUEST: an MA PDU session is released if the procedure is for both accesses. -/
abbrev amfOwnReleasesMaOnBoth : Rule (Step (sendsKind networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is maSession ∧ x.is (requestFor .gpp) ∧ x.is (requestFor .non) ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (requestFor .gpp, true), (requestFor .non, true)], deed := releases, done := true }
  broken := { facts := [(maSession, true), (requestFor .gpp, true), (requestFor .non, true)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfOwnReleasesMaOnBoth.watch : Watch amfOwnReleasesMaOnBoth where read := networkSteps (sendsKind networkRequestName) .session

/-- When the network sends a DEREGISTRATION REQUEST: if a PDU session that is released is associated with one or more multicast MBS sessions, the SMF considers the UE as removed from them. -/
abbrev amfOwnLeavesMulticast : Rule (Step (sendsKind networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.3.1"⟩]
  strength := .must
  actors := ["SMF", "network"]
  applies x := x.is inMulticast ∧ (∀ a ∈ Access.all, x.is (sessionOn a) → x.is (requestFor a)) ∧ (∃ a ∈ Access.all, x.is (sessionOn a)) ∧ ¬ x.is pdnLeg ∧ x.concerns [leavesMulticast]
  demands x := x.done = true
  respected := { facts := [(inMulticast, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := leavesMulticast, done := true }
  broken := { facts := [(inMulticast, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := leavesMulticast, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfOwnLeavesMulticast.watch : Watch amfOwnLeavesMulticast where read := networkSteps (sendsKind networkRequestName) .session

/-- When the UE receives a DEREGISTRATION REQUEST: the UE performs a local release of each PDU session over an access that the procedure is for. -/
abbrev ueAskedReleasesSessions : Rule (Step (gets networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ((x.isNot maSession ∧ x.is (sessionOn .gpp) ∧ x.is (requestFor .gpp)) ∨ (x.isNot maSession ∧ x.is (sessionOn .non) ∧ x.is (requestFor .non))) ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, true)], deed := releases, done := true }
  broken := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, true)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAskedReleasesSessions.watch : Watch ueAskedReleasesSessions where read := ueSteps (gets networkRequestName) .session

/-- When the UE receives a DEREGISTRATION REQUEST: the PDU sessions released are those over the accesses that the procedure is for, and no others. -/
abbrev ueAskedKeepsOtherSessions : Rule (Step (gets networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (∀ a ∈ Access.all, x.is (sessionOn a) → x.isNot (requestFor a)) ∧ (∃ a ∈ Access.all, x.is (sessionOn a)) ∧ x.concerns [releases]
  demands x := x.done = false
  respected := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, false)], deed := releases, done := false }
  broken := { facts := [(maSession, false), (sessionOn .gpp, true), (requestFor .gpp, false)], deed := releases, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAskedKeepsOtherSessions.watch : Watch ueAskedKeepsOtherSessions where read := ueSteps (gets networkRequestName) .session

/-- When the UE receives a DEREGISTRATION REQUEST: the UE performs a local release of an MA PDU session with user plane resources established on 3GPP access only, if the procedure is for this access. -/
abbrev ueAskedReleasesMa3gpp : Rule (Step (gets networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is maSession ∧ x.is (sessionOn .gpp) ∧ x.isNot (sessionOn .non) ∧ x.is (requestFor .gpp) ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := releases, done := true }
  broken := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAskedReleasesMa3gpp.watch : Watch ueAskedReleasesMa3gpp where read := ueSteps (gets networkRequestName) .session

/-- When the UE receives a DEREGISTRATION REQUEST: if an MA PDU session has user plane resources on both accesses, in the same PLMN or in different PLMNs, those on 3GPP access are released, if the procedure is for this access only. -/
abbrev ueAskedFreesUserPlane3gpp : Rule (Step (gets networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is maSession ∧ x.is (sessionOn .gpp) ∧ x.is (sessionOn .non) ∧ x.is (requestFor .gpp) ∧ x.isNot (requestFor .non) ∧ x.concerns [releasesUserPlane .gpp]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, true), (requestFor .gpp, true), (requestFor .non, false)], deed := releasesUserPlane .gpp, done := true }
  broken := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, true), (requestFor .gpp, true), (requestFor .non, false)], deed := releasesUserPlane .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAskedFreesUserPlane3gpp.watch : Watch ueAskedFreesUserPlane3gpp where read := ueSteps (gets networkRequestName) .session

/-- When the UE receives a DEREGISTRATION REQUEST: the UE performs a local release of an MA PDU session with user plane resources established on non-3GPP access only, if the procedure is for this access. -/
abbrev ueAskedReleasesMaNon3gpp : Rule (Step (gets networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is maSession ∧ x.is (sessionOn .non) ∧ x.isNot (sessionOn .gpp) ∧ x.is (requestFor .non) ∧ ¬ x.is pdnLeg ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (sessionOn .non, true), (sessionOn .gpp, false), (requestFor .non, true)], deed := releases, done := true }
  broken := { facts := [(maSession, true), (sessionOn .non, true), (sessionOn .gpp, false), (requestFor .non, true)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAskedReleasesMaNon3gpp.watch : Watch ueAskedReleasesMaNon3gpp where read := ueSteps (gets networkRequestName) .session

/-- When the UE receives a DEREGISTRATION REQUEST: if an MA PDU session has user plane resources on both accesses, in the same PLMN or in different PLMNs, those on non-3GPP access are released, if the procedure is for this access only. -/
abbrev ueAskedFreesUserPlaneNon3gpp : Rule (Step (gets networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is maSession ∧ x.is (sessionOn .gpp) ∧ x.is (sessionOn .non) ∧ x.is (requestFor .non) ∧ x.isNot (requestFor .gpp) ∧ x.concerns [releasesUserPlane .non]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, true), (requestFor .non, true), (requestFor .gpp, false)], deed := releasesUserPlane .non, done := true }
  broken := { facts := [(maSession, true), (sessionOn .gpp, true), (sessionOn .non, true), (requestFor .non, true), (requestFor .gpp, false)], deed := releasesUserPlane .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAskedFreesUserPlaneNon3gpp.watch : Watch ueAskedFreesUserPlaneNon3gpp where read := ueSteps (gets networkRequestName) .session

/-- When the UE receives a DEREGISTRATION REQUEST: if an MA PDU session has a PDN connection as a user-plane resource and user plane resources on non-3GPP access, the latter are released, if the procedure is for non-3GPP access. -/
abbrev ueAskedFreesUserPlaneBesidePdn : Rule (Step (gets networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is maSession ∧ x.is pdnLeg ∧ x.is (sessionOn .non) ∧ x.is (requestFor .non) ∧ x.isNot (requestFor .gpp) ∧ x.concerns [releasesUserPlane .non]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (pdnLeg, true), (sessionOn .non, true), (requestFor .non, true), (requestFor .gpp, false)], deed := releasesUserPlane .non, done := true }
  broken := { facts := [(maSession, true), (pdnLeg, true), (sessionOn .non, true), (requestFor .non, true), (requestFor .gpp, false)], deed := releasesUserPlane .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAskedFreesUserPlaneBesidePdn.watch : Watch ueAskedFreesUserPlaneBesidePdn where read := ueSteps (gets networkRequestName) .session

/-- When the UE receives a DEREGISTRATION REQUEST: an MA PDU session is released if the procedure is for both accesses. -/
abbrev ueAskedReleasesMaOnBoth : Rule (Step (gets networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is maSession ∧ x.is (requestFor .gpp) ∧ x.is (requestFor .non) ∧ x.concerns [releases]
  demands x := x.done = true
  respected := { facts := [(maSession, true), (requestFor .gpp, true), (requestFor .non, true)], deed := releases, done := true }
  broken := { facts := [(maSession, true), (requestFor .gpp, true), (requestFor .non, true)], deed := releases, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAskedReleasesMaOnBoth.watch : Watch ueAskedReleasesMaOnBoth where read := ueSteps (gets networkRequestName) .session

/-- When the UE receives a DEREGISTRATION REQUEST: if a PDU session that is released is associated with one or more multicast MBS sessions, the UE locally leaves them. -/
abbrev ueAskedLeavesMulticast : Rule (Step (gets networkRequestName) .session) where
  sources := [⟨"24.501", "5.5.2.1"⟩, ⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is inMulticast ∧ (∀ a ∈ Access.all, x.is (sessionOn a) → x.is (requestFor a)) ∧ (∃ a ∈ Access.all, x.is (sessionOn a)) ∧ ¬ x.is pdnLeg ∧ x.concerns [leavesMulticast]
  demands x := x.done = true
  respected := { facts := [(inMulticast, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := leavesMulticast, done := true }
  broken := { facts := [(inMulticast, true), (sessionOn .gpp, true), (sessionOn .non, false), (requestFor .gpp, true)], deed := leavesMulticast, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAskedLeavesMulticast.watch : Watch ueAskedLeavesMulticast where read := ueSteps (gets networkRequestName) .session

end FiveG.Nas
