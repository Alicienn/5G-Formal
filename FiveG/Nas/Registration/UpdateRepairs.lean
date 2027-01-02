import FiveG.Nas.Registration.Vocabulary
import FiveG.Nas.CommonAdditions
import FiveG.Nas.Reading

/-! More demands of the registration for mobility and periodic registration update and of the service request (24.501 5.5.1.3, 5.6.1.2.2) -/
namespace FiveG.Nas

def updateGivesEquivalents := genCause "the UE settles its list of equivalent PLMNs or SNPNs on the REGISTRATION ACCEPT of an update"
def acceptsUpdateAskingSms := genCause "the AMF accepts an update whose REGISTRATION REQUEST asks for SMS over NAS"
def smsfNotReady := fact "one whose SMSF selection or whose activation of SMS via the SMSF failed"
def smsNotAllowedByAmf := fact "one that does not allow the UE to use SMS over NAS"
def saysNoSmsOverNas := genDeed "says in the SMS allowed bit of its 5GS registration result that the UE may not use SMS over NAS"
def updateTellsUnavailability := genCause "the AMF accepts a mobility registration update that has the Unavailability information IE"
def uePeriodForOwnReasons := fact "told that the unavailability is due to UE reasons"
def uePeriodForCoverage := fact "told that the unavailability is due to discontinuous coverage"
def uePeriodHasDuration := fact "given an unavailability period duration by the UE"
def uePeriodHasStart := fact "given the start of the unavailability period by the UE"
def durationFoundByAmf := fact "able to determine the unavailability period duration for the coverage"
def startFoundByAmf := fact "able to determine the start of the unavailability period for the coverage"
def storesDurationOfUe := genDeed "stores the unavailability period duration of the UE and gives it back in the Unavailability configuration IE"
def storesStartOfUe := genDeed "stores the start of the unavailability period of the UE and gives it back in the Unavailability configuration IE"
def storesDurationFound := genDeed "stores the unavailability period duration that it determined and gives it in the Unavailability configuration IE"
def storesStartFound := genDeed "stores the start of the unavailability period that it determined and gives it in the Unavailability configuration IE"
def settlesEndReport := genDeed "determines whether the UE needs to update when the period has ended and says it in the EUPR bit of the Unavailability configuration IE"
def updateSorToAcknowledge := genCause "the UE answers the REGISTRATION ACCEPT of an update whose SOR transparent container passed the integrity check and asks for an acknowledgement"
def sorAckInComplete := genDeed "includes the acknowledgement in the SOR transparent container IE of the REGISTRATION COMPLETE"
def acceptsUpdateWithUavId := genCause "the AMF accepts an update whose REGISTRATION REQUEST has the CAA-level UAV ID as service-level device ID"
def waitsForUuaaAnswer := genDeed "starts T3550 and enters 5GMM-COMMON-PROCEDURE-INITIATED"
def answersSlicesOfUpdate := genCause "the AMF answers the requested NSSAI of an update"
def allAskedSlicesFull := fact "finding that each S-NSSAI of the requested NSSAI has reached its maximum number of UEs"
def settlesUpdateReject := genCause "the UE has the REGISTRATION REJECT of an update and has not yet settled how to treat it"
def fallbackUpdateIsAbnormal := genCause "an update for an emergency services fallback fails because of some abnormal case of 5.5.1.3.7, whichever it is"
def actsAsUpdateAbnormal := genDeed "performs what 5.5.1.3.7 says for this abnormal case"
def composesForZq := genCause "the UE, in an update started by case zq) of 5.5.1.3.2, considers an S-NSSAI for the subset of the configured NSSAI that it requests"
def zqConfigured := fact "considering an S-NSSAI of the configured NSSAI for the current PLMN or SNPN"
def zqPartlyRejected := fact "considering an S-NSSAI of its partially rejected NSSAI"
def zqAcceptedHere := fact "in a tracking area where this S-NSSAI of the partially rejected NSSAI is not rejected"
def zqInsideAos := fact "inside the NS-AoS of this S-NSSAI"
def zqRequests := genDeed "puts the S-NSSAI in this subset"
def fillsUplinkInControlPlane := genCause "the UE, in case d) or k), fills the Uplink data status IE of its CONTROL PLANE SERVICE REQUEST for a PDU session"
def sessionWithActiveMulticast := fact "about a PDU session associated with an active multicast MBS session"
def sessionWithPendingUplink := fact "about a PDU session with user data pending for its user-plane resources"
def serviceRejectedCongested := genCause "the UE gets a SERVICE REJECT with cause #22 and a T3346 value that is neither zero nor deactivated"
def requestForEmergencySession := fact "one whose service request was for an emergency PDU session"
def campsAsBefore := genDeed "stays in its serving cell and applies the normal cell reselection"

def updateTakesEquivalentsCases : List StepCase :=
  [([(acceptHas "a list of equivalent PLMNs")], [acceptFromSnpn], [takesEquivalentPlmns]),
   ([(acceptHas "a list of equivalent PLMNs")], [acceptFromSnpn, hasEmergencySession, registeredForDisasterRoaming], [leavesOutForbiddenPlmns]),
   ([], [acceptFromSnpn, (acceptHas "a list of equivalent PLMNs")], [deletesEquivalentPlmns]),
   ([acceptFromSnpn, (acceptHas "a list of equivalent SNPNs")], [], [takesEquivalentSnpns]),
   ([acceptFromSnpn, (acceptHas "a list of equivalent SNPNs")], [hasEmergencySession, registeredForOnboarding, localizedSnpn], [leavesOutForbiddenSnpns]),
   ([acceptFromSnpn, localizedSnpn, (acceptHas "a list of equivalent SNPNs")], [hasEmergencySession, registeredForOnboarding], [leavesOutForbiddenLocalized]),
   ([acceptFromSnpn], [(acceptHas "a list of equivalent SNPNs")], [deletesEquivalentSnpns])]

/-- On the REGISTRATION ACCEPT of an update, the UE replaces its list of equivalent PLMNs, or SNPNs, with the one received and the registered network added, or deletes it if none came. Without an emergency PDU session it removes the forbidden ones at once: PLMNs unless it is registered for disaster roaming services, SNPNs unless it is registered for onboarding services. What it does once the emergency PDU session is released is in `dropsForbiddenAfterEmergency`. -/
abbrev updateTakesEquivalents : Rule (Step updateGivesEquivalents) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updateTakesEquivalentsCases
  demands x := x.done = true
  respected := { facts := [((acceptHas "a list of equivalent PLMNs"), true), (acceptFromSnpn, false)], deed := takesEquivalentPlmns, done := true }
  broken := { facts := [((acceptHas "a list of equivalent PLMNs"), true), (acceptFromSnpn, false)], deed := takesEquivalentPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateTakesEquivalents.watch : Watch updateTakesEquivalents where read := fun es => onlyAbout (updateTakesEquivalentsCases.flatMap (·.2.2)) (ueSteps updateGivesEquivalents .whole es)

def updateRefusesSmsCases : List StepCase :=
  [([smsfNotReady], [], [saysNoSmsOverNas]),
   ([smsNotAllowedByAmf], [], [saysNoSmsOverNas])]

/-- The AMF says in the REGISTRATION ACCEPT of the update that SMS over NAS is not allowed when it found no SMSF, when the SMSF did not activate the service, or when the AMF itself does not allow it. -/
abbrev updateRefusesSms : Rule (Step acceptsUpdateAskingSms) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase updateRefusesSmsCases
  demands x := x.done = true
  respected := { facts := [(smsfNotReady, true)], deed := saysNoSmsOverNas, done := true }
  broken := { facts := [(smsfNotReady, true)], deed := saysNoSmsOverNas, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateRefusesSms.watch : Watch updateRefusesSms where read := fun es => onlyAbout (updateRefusesSmsCases.flatMap (·.2.2)) (networkSteps acceptsUpdateAskingSms .whole es)

def updateConfiguresUnavailabilityCases : List StepCase :=
  [([uePeriodForOwnReasons, uePeriodHasDuration], [], [storesDurationOfUe]),
   ([uePeriodForOwnReasons, uePeriodHasStart], [], [storesStartOfUe]),
   ([uePeriodForCoverage, durationFoundByAmf], [], [storesDurationFound]),
   ([uePeriodForCoverage, startFoundByAmf], [], [storesStartFound]),
   ([uePeriodForOwnReasons], [], [settlesEndReport]),
   ([uePeriodForCoverage], [], [settlesEndReport])]

/-- At a mobility registration update the AMF stores the duration and the start of the unavailability period and gives them in the Unavailability configuration IE: those of the UE when the reasons are its own, those that the AMF could determine when the coverage is discontinuous. In both cases it says there, in the EUPR bit, whether the UE has to report the end of the period. -/
abbrev updateConfiguresUnavailability : Rule (Step updateTellsUnavailability) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase updateConfiguresUnavailabilityCases
  demands x := x.done = true
  respected := { facts := [(uePeriodForOwnReasons, true), (uePeriodHasDuration, true)], deed := storesDurationOfUe, done := true }
  broken := { facts := [(uePeriodForOwnReasons, true), (uePeriodHasDuration, true)], deed := storesDurationOfUe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateConfiguresUnavailability.watch : Watch updateConfiguresUnavailability where read := fun es => onlyAbout (updateConfiguresUnavailabilityCases.flatMap (·.2.2)) (networkSteps updateTellsUnavailability .whole es)

def updateAcknowledgesSorCases : List StepCase :=
  [([], [], [sorAckInComplete, saysCmciSupportedByMe]),
   ([canLocalizedSnpn], [], [saysSnpnSiLsSupported])]

/-- In an update too, the UE acknowledges the steering of roaming information in the REGISTRATION COMPLETE when asked to, and says there that the ME supports SOR-CMCI and, if it supports access to an SNPN for localized services, SOR-SNPN-SI-LS. -/
abbrev updateAcknowledgesSor : Rule (Step updateSorToAcknowledge) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updateAcknowledgesSorCases
  demands x := x.done = true
  respected := { facts := [], deed := sorAckInComplete, done := true }
  broken := { facts := [], deed := sorAckInComplete, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateAcknowledgesSor.watch : Watch updateAcknowledgesSor where read := fun es => onlyAbout (updateAcknowledgesSorCases.flatMap (·.2.2)) (ueSteps updateSorToAcknowledge .whole es)

/-- The cases of `updateMayTellSnpnSi`.
Differs: FiveG.Nas.mayIndicateSnpnSiCases, those are for the acknowledgement in an UL NAS TRANSPORT. -/
def updateMayTellSnpnSiCases : List StepCase :=
  [([supportsCredentialsHolder], [snpnMode], [saysSnpnSiSupportedByMe])]

/-- There, a UE that supports access to an SNPN with credentials from a credentials holder, out of SNPN access operation mode, may say that the ME supports SOR-SNPN-SI. -/
abbrev updateMayTellSnpnSi : Rule (Step updateSorToAcknowledge) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase updateMayTellSnpnSiCases
  demands x := x.done = true
  respected := { facts := [(supportsCredentialsHolder, true), (snpnMode, false)], deed := saysSnpnSiSupportedByMe, done := true }
  broken := { facts := [(supportsCredentialsHolder, true), (snpnMode, false)], deed := saysSnpnSiSupportedByMe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateMayTellSnpnSi.watch : Watch updateMayTellSnpnSi where read := fun es => onlyAbout (updateMayTellSnpnSiCases.flatMap (·.2.2)) (ueSteps updateSorToAcknowledge .whole es)

def updateStartsUuaaCases : List StepCase :=
  [([uuaaDue], [uuaaAlreadyGood], [startsUuaa, saysUuaaPending, waitsForUuaaAnswer])]

/-- In an update, for a UE with a valid aerial subscription whose UUAA operator policy wants at registration and for which no valid successful result is held, the AMF starts the UUAA-MM procedure, says in the REGISTRATION ACCEPT that it is pending, stores that, and waits for the answer. The access is no condition here: 4.22.2 already keeps the UAV ID off non-3GPP access. -/
abbrev updateStartsUuaa : Rule (Step acceptsUpdateWithUavId) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase updateStartsUuaaCases
  demands x := x.done = true
  respected := { facts := [(uuaaDue, true), (uuaaAlreadyGood, false)], deed := startsUuaa, done := true }
  broken := { facts := [(uuaaDue, true), (uuaaAlreadyGood, false)], deed := startsUuaa, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateStartsUuaa.watch : Watch updateStartsUuaa where read := fun es => onlyAbout (updateStartsUuaaCases.flatMap (·.2.2)) (networkSteps acceptsUpdateWithUavId .whole es)

def updateHandlesFullSlicesCases : List StepCase :=
  [([uePutErNssai, allAskedSlicesFull], [], [rejectsFullSlices])]

/-- In an update, when all the S-NSSAIs requested have reached the maximum number of UEs, the AMF puts them in the Extended rejected NSSAI IE with this cause, for a UE that supports it. -/
abbrev updateHandlesFullSlices : Rule (Step answersSlicesOfUpdate) where
  sources := [⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase updateHandlesFullSlicesCases
  demands x := x.done = true
  respected := { facts := [(uePutErNssai, true), (allAskedSlicesFull, true)], deed := rejectsFullSlices, done := true }
  broken := { facts := [(uePutErNssai, true), (allAskedSlicesFull, true)], deed := rejectsFullSlices, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateHandlesFullSlices.watch : Watch updateHandlesFullSlices where read := fun es => onlyAbout (updateHandlesFullSlicesCases.flatMap (·.2.2)) (networkSteps answersSlicesOfUpdate .whole es)

def updateRejectIsAbnormalCases : List StepCase :=
  [([(causeIs 11), snpnCell, snpnMode], [], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 31), snpnCell, snpnMode], [], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 73), snpnCell, snpnMode], [], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 80), snpnCell, snpnMode], [], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 76), snpnCell, snpnMode, withIntegrity], [], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 15), (over .non)], [], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 31), (over .non)], [], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 36), (over .non)], [], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 80), (over .non)], [], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 76), (over .non), withIntegrity], [], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 72), (over .gpp)], [], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 22)], [t3346InReject], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 74)], [snpnCell], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 75)], [snpnCell], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 75)], [uniqueSnpnIdentity], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 31)], [askedCiotAndS1], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 36)], [iabNode], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 77)], [registersOverWireline], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 77), actsForFnBrg], [], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 78), withIntegrity], [satelliteCombination], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 79)], [(registrationRequestHad "the CAA-level UAV ID")], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 80)], [disasterUpdate], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 81), withIntegrity], [usesN3iwf], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 81), withIntegrity], [(registrationRequestHad "support of slice-based N3IWF selection")], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 82), withIntegrity], [usesTngf], [takesUpdateRejectAsAbnormal]),
   ([(causeIs 82), withIntegrity], [(registrationRequestHad "support of slice-based TNGF selection")], [takesUpdateRejectAsAbnormal]),
   ([oddUpdateCause], [], [takesUpdateRejectAsAbnormal])]

/-- The UE handles as 5.5.1.3.7 says the REGISTRATION REJECT of an update whose cause does not apply to it: over the wrong access, in the wrong kind of cell, without what the cause is about in the UE or in its request, #22 without a T3346 value that can run, or a cause value that 5.5.1.3.5 does not treat. -/
abbrev updateRejectIsAbnormal : Rule (Step settlesUpdateReject) where
  sources := [⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updateRejectIsAbnormalCases
  demands x := x.done = true
  respected := { facts := [((causeIs 11), true), (snpnCell, true), (snpnMode, true)], deed := takesUpdateRejectAsAbnormal, done := true }
  broken := { facts := [((causeIs 11), true), (snpnCell, true), (snpnMode, true)], deed := takesUpdateRejectAsAbnormal, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateRejectIsAbnormal.watch : Watch updateRejectIsAbnormal where read := fun es => onlyAbout (updateRejectIsAbnormalCases.flatMap (·.2.2)) (ueSteps settlesUpdateReject .whole es)

def fallbackUpdateFollowsAbnormalCases : List StepCase :=
  [([], [], [actsAsUpdateAbnormal])]

/-- An update made for an emergency services fallback gets no treatment of its own when it meets an abnormal case: that of 5.5.1.3.7 holds, for each case. -/
abbrev fallbackUpdateFollowsAbnormal : Rule (Step fallbackUpdateIsAbnormal) where
  sources := [⟨"24.501", "5.5.1.3.6A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fallbackUpdateFollowsAbnormalCases
  demands x := x.done = true
  respected := { facts := [], deed := actsAsUpdateAbnormal, done := true }
  broken := { facts := [], deed := actsAsUpdateAbnormal, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackUpdateFollowsAbnormal.watch : Watch fallbackUpdateFollowsAbnormal where read := fun es => onlyAbout (fallbackUpdateFollowsAbnormalCases.flatMap (·.2.2)) (ueSteps fallbackUpdateIsAbnormal .whole es)

def zqOnlyAcceptedHereCases : List StepCase :=
  [([], [zqPartlyRejected], [zqRequests]),
   ([zqPartlyRejected], [zqAcceptedHere, zqInsideAos], [zqRequests]),
   ([], [zqConfigured], [zqRequests])]

/-- In case zq) the UE takes from the configured NSSAI only S-NSSAIs of its partially rejected NSSAI that are not rejected in the current tracking area. Left out: an S-NSSAI whose NS-AoS the UE is in. -/
abbrev zqOnlyAcceptedHere : Rule (Step composesForZq) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase zqOnlyAcceptedHereCases
  demands x := x.done = false
  respected := { facts := [(zqPartlyRejected, false)], deed := zqRequests, done := false }
  broken := { facts := [(zqPartlyRejected, false)], deed := zqRequests, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zqOnlyAcceptedHere.watch : Watch zqOnlyAcceptedHere where read := fun es => onlyAbout (zqOnlyAcceptedHereCases.flatMap (·.2.2)) (ueSteps composesForZq .whole es)

def zqMayInsideAosCases : List StepCase :=
  [([zqConfigured, zqPartlyRejected, zqInsideAos], [zqAcceptedHere], [zqRequests])]

/-- It may request an S-NSSAI of its partially rejected NSSAI that is rejected in the current tracking area when it is inside the NS-AoS of this S-NSSAI. -/
abbrev zqMayInsideAos : Rule (Step composesForZq) where
  sources := [⟨"24.501", "5.5.1.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase zqMayInsideAosCases
  demands x := x.done = true
  respected := { facts := [(zqConfigured, true), (zqPartlyRejected, true), (zqInsideAos, true), (zqAcceptedHere, false)], deed := zqRequests, done := true }
  broken := { facts := [(zqConfigured, true), (zqPartlyRejected, true), (zqInsideAos, true), (zqAcceptedHere, false)], deed := zqRequests, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zqMayInsideAos.watch : Watch zqMayInsideAos where read := fun es => onlyAbout (zqMayInsideAosCases.flatMap (·.2.2)) (ueSteps composesForZq .whole es)

def multicastInUplinkStatusCases : List StepCase :=
  [([sessionWithActiveMulticast], [outsideLadn, outsideNsAos, outsideSliceTas], [marksThisSession]),
   ([sessionWithPendingUplink], [outsideLadn, outsideNsAos, outsideSliceTas], [marksThisSession])]

/-- The Uplink data status IE of a CONTROL PLANE SERVICE REQUEST indicates the PDU sessions of active multicast MBS sessions as well as those with user data pending. Left out: a PDU session outside the area of its LADN or of its slice, which the UE does not ask for. -/
abbrev multicastInUplinkStatus : Rule (Step fillsUplinkInControlPlane) where
  sources := [⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase multicastInUplinkStatusCases
  demands x := x.done = true
  respected := { facts := [(sessionWithActiveMulticast, true), (outsideLadn, false), (outsideNsAos, false), (outsideSliceTas, false)], deed := marksThisSession, done := true }
  broken := { facts := [(sessionWithActiveMulticast, true), (outsideLadn, false), (outsideNsAos, false), (outsideSliceTas, false)], deed := marksThisSession, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastInUplinkStatus.watch : Watch multicastInUplinkStatus where read := fun es => onlyAbout (multicastInUplinkStatusCases.flatMap (·.2.2)) (ueSteps fillsUplinkInControlPlane .whole es)

def congestedStaysInCellCases : List StepCase :=
  [([], [requestForEmergencySession], [campsAsBefore])]

/-- After a reject for congestion the UE keeps to its serving cell, with the normal cell reselection, while T3346 runs. The service request that it still needs when T3346 is over is in `startsOnceFree`. -/
abbrev congestedStaysInCell : Rule (Step serviceRejectedCongested) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase congestedStaysInCellCases
  demands x := x.done = true
  respected := { facts := [(requestForEmergencySession, false)], deed := campsAsBefore, done := true }
  broken := { facts := [(requestForEmergencySession, false)], deed := campsAsBefore, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestedStaysInCell.watch : Watch congestedStaysInCell where read := fun es => onlyAbout (congestedStaysInCellCases.flatMap (·.2.2)) (ueSteps serviceRejectedCongested .whole es)

end FiveG.Nas
