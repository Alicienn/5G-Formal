import FiveG.Nas.Registration.Rejection
import FiveG.Nas.Reading

/-! What the UE does with "re-registration not required" and 5GMM causes #22, #27, #62, #72, #77, #79 (24.501 5.5.2.3.2). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## #22 (Congestion) -/

/-- #22 (Congestion): the UE stops T3346 if it is running. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev congestionStops : Rule (Step (refused [22])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is backOffUsable ∧ x.is (runs t3346) ∧ x.concerns [stops t3346]
  demands x := x.done = true
  respected := { facts := [(backOffUsable, true), (runs t3346, true)], deed := stops t3346, done := true }
  broken := { facts := [(backOffUsable, true), (runs t3346, true)], deed := stops t3346, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionStops.watch : Watch congestionStops where read := fun es => onlyAbout [stops t3346] (ueSteps (refused [22]) .whole es ++ rejectedAs (refused [22]) [22] es)

/-- #22 (Congestion): the UE sets the 5GS update status to 5U2 NOT UPDATED, resets the registration attempt counter, enters 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION and starts T3346 with the value provided in the T3346 value IE. This is not asked after a SERVICE REJECT. -/
abbrev congestionStatus : Rule (Step (refused [22])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is backOffUsable ∧ x.exceptService [] ∧ x.concerns [setsUpdateStatus notUpdated, resets registrationCounter, enters attemptingRegistration, startsAsReceived t3346]
  demands x := x.done = true
  respected := { facts := [(backOffUsable, true)], deed := setsUpdateStatus notUpdated, done := true }
  broken := { facts := [(backOffUsable, true)], deed := setsUpdateStatus notUpdated, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionStatus.watch : Watch congestionStatus where read := fun es => onlyAbout [setsUpdateStatus notUpdated, resets registrationCounter, enters attemptingRegistration, startsAsReceived t3346] (ueSteps (refused [22]) .whole es)

/-- #22 (Congestion): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it in addition sets the EPS update status to EU2 NOT UPDATED, resets the attach attempt counter and enters EMM-DEREGISTERED. This is not asked after a SERVICE REJECT. -/
abbrev congestionEps : Rule (Step (refused [22])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is backOffUsable ∧ x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.exceptService [] ∧ x.concerns [setsEpsStatus epsNotUpdated, resets attachCounter, entersEmm emmDeregistered]
  demands x := x.done = true
  respected := { facts := [(backOffUsable, true), (singleRegistration, true), (requestFor .gpp, true)], deed := setsEpsStatus epsNotUpdated, done := true }
  broken := { facts := [(backOffUsable, true), (singleRegistration, true), (requestFor .gpp, true)], deed := setsEpsStatus epsNotUpdated, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionEps.watch : Watch congestionEps where read := fun es => onlyAbout [setsEpsStatus epsNotUpdated, resets attachCounter, entersEmm emmDeregistered] (ueSteps (refused [22]) .whole es)

/-! ## #27 (N1 mode not allowed) -/

/-- #27 (N1 mode not allowed): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, deletes any 5G-GUTI, last visited registered TAI, TAI list and ngKSI, resets the registration attempt counter and enters 5GMM-DEREGISTERED.LIMITED-SERVICE. After a SERVICE REJECT, only the update status. The same after a REGISTRATION REJECT. -/
abbrev noN1Status : Rule (Step (refused [27])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.is forUpdate ∧ x.exceptService [deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, enters limitedService] ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, enters limitedService]
  demands x := x.done = true
  respected := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noN1Status.watch : Watch noN1Status where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, enters limitedService] (ueSteps (refused [27]) .whole es ++ rejectedAs (refused [27]) [27] es)

/-- #27 (N1 mode not allowed): the UE disables the N1 mode capability for both 3GPP access and non-3GPP access. After a SERVICE REJECT, for the access over which it came, and for the other one if the message was successfully integrity checked. The same after a REGISTRATION REJECT, for the access over which it came, and for the other one if it was successfully integrity checked. -/
abbrev noN1Disables : Rule (Step (refused [27])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.checkedIfReject ∨ ∃ a ∈ Access.all, x.is (over a) ∧ x.deed = disablesN1 a) ∧ x.concerns [disablesN1 .gpp, disablesN1 .non]
  demands x := x.done = true
  respected := { facts := [], deed := disablesN1 .gpp, done := true }
  broken := { facts := [], deed := disablesN1 .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noN1Disables.watch : Watch noN1Disables where read := fun es => onlyAbout [disablesN1 .gpp, disablesN1 .non] (ueSteps (refused [27]) .whole es ++ rejectedAs (refused [27]) [27] es)

/-- #27 (N1 mode not allowed): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it in addition sets the EPS update status to EU3 ROAMING NOT ALLOWED, resets the attach attempt counter and enters EMM-DEREGISTERED, and deletes 4G-GUTI, last visited registered TAI, TAI list and eKSI. After a SERVICE REJECT, only the EPS update status. The same after a REGISTRATION REJECT, the access being the one over which it came. -/
abbrev noN1Eps : Rule (Step (refused [27])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.is forUpdate ∧ x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.exceptService [resets attachCounter, entersEmm emmDeregistered, deletes guti4g, deletes epsLastTai, deletes epsTaiList, deletes eKsi] ∧ x.concerns [setsEpsStatus epsRoamingNotAllowed, resets attachCounter, entersEmm emmDeregistered, deletes guti4g, deletes epsLastTai, deletes epsTaiList, deletes eKsi]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := setsEpsStatus epsRoamingNotAllowed, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := setsEpsStatus epsRoamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noN1Eps.watch : Watch noN1Eps where read := fun es => onlyAbout [setsEpsStatus epsRoamingNotAllowed, resets attachCounter, entersEmm emmDeregistered, deletes guti4g, deletes epsLastTai, deletes epsTaiList, deletes eKsi] (ueSteps (refused [27]) .whole es ++ rejectedAs (refused [27]) [27] es)

/-! ## #62 (No network slices available) -/

/-- #62 (No network slices available): the UE sets the 5GS update status to 5U2 NOT UPDATED and resets the registration attempt counter. The same after a REGISTRATION REJECT. -/
abbrev noSlicesStatus : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [setsUpdateStatus notUpdated, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [], deed := setsUpdateStatus notUpdated, done := true }
  broken := { facts := [], deed := setsUpdateStatus notUpdated, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesStatus.watch : Watch noSlicesStatus where read := fun es => onlyAbout [setsUpdateStatus notUpdated, resets registrationCounter] (ueSteps (refused [62]) .whole es ++ rejectedAs (refused [62]) [62] es)

/-- #62 (No network slices available): the UE enters 5GMM-DEREGISTERED.NORMAL-SERVICE or 5GMM-DEREGISTERED.PLMN-SEARCH, unless what is said for an S-NSSAI rejected in the current registration area makes it enter 5GMM-DEREGISTERED.LIMITED-SERVICE. -/
abbrev noSlicesState : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.isNot hasAllowedNssai ∧ x.isNot hasConfiguredNssai ∧ x.isNot someDefaultNotRejected ∧ x.is someRejectedInArea) ∧ x.done = true ∧ x.deed.verb = (enters "").verb ∧ x.deed.value ≠ deregistered
  demands x := x.deed.value ∈ [normalService, plmnSearch]
  respected := { facts := [], deed := enters plmnSearch, done := true }
  broken := { facts := [], deed := enters noSupi, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesState.watch : Watch noSlicesState where read := ueSteps (refused [62])

/-- #62 (No network slices available): if the allowed NSSAI or configured NSSAI contains S-NSSAIs that are not in the rejected NSSAI, the UE may remain where it is, reselect cells as usual, and register again asking for some of these slices. The same after a REGISTRATION REJECT; if this rejected a registration for mobility and periodic registration update, the UE asks by such a registration, not by an initial one. -/
abbrev noSlicesOtherSlices : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := (x.is hasAllowedNssai ∨ x.is hasConfiguredNssai) ∧ x.is someSliceNotRejected ∧ x.exceptUpdate [performs registrationWithOtherSlices] ∧ x.concerns [performs staysInCell, performs cellReselection, performs registrationWithOtherSlices]
  demands x := x.done = true
  respected := { facts := [(hasAllowedNssai, true), (someSliceNotRejected, true)], deed := performs staysInCell, done := true }
  broken := { facts := [(hasAllowedNssai, true), (someSliceNotRejected, true)], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesOtherSlices.watch : Watch noSlicesOtherSlices where read := fun es => onlyAbout [performs staysInCell, performs cellReselection, performs registrationWithOtherSlices] (ueSteps (refused [62]) .whole es ++ rejectedAs (refused [62]) [62] es)

/-- #62 (No network slices available): otherwise, the UE may perform a PLMN selection or SNPN selection. -/
abbrev noSlicesSelection : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := (x.is hasAllowedNssai ∨ x.is hasConfiguredNssai) ∧ x.isNot someSliceNotRejected ∧ x.concerns [performs plmnOrSnpnSelection]
  demands x := x.done = true
  respected := { facts := [(hasAllowedNssai, true), (someSliceNotRejected, false)], deed := performs plmnOrSnpnSelection, done := true }
  broken := { facts := [(hasAllowedNssai, true), (someSliceNotRejected, false)], deed := performs plmnOrSnpnSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesSelection.watch : Watch noSlicesSelection where read := fun es => onlyAbout [performs plmnOrSnpnSelection] (ueSteps (refused [62]) .whole es)

/-- #62 (No network slices available): in this case the UE may disable the N1 mode capability for the current PLMN or SNPN, if it does not have an allowed NSSAI and each S-NSSAI in the configured NSSAI was rejected for the current PLMN or SNPN or for the failed or revoked NSSAA. -/
abbrev noSlicesDisablesN1 : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.isNot hasAllowedNssai ∧ x.is hasConfiguredNssai ∧ x.isNot someSliceNotRejected ∧ x.is allRejectedForGood ∧ x.concerns [disablesN1ForPlmn]
  demands x := x.done = true
  respected := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, true), (someSliceNotRejected, false), (allRejectedForGood, true)], deed := disablesN1ForPlmn, done := true }
  broken := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, true), (someSliceNotRejected, false), (allRejectedForGood, true)], deed := disablesN1ForPlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesDisablesN1.watch : Watch noSlicesDisablesN1 where read := fun es => onlyAbout [disablesN1ForPlmn] (ueSteps (refused [62]) .whole es)

/-- #62 (No network slices available): the UE does not disable the N1 mode capability for the current PLMN or SNPN if it has an allowed NSSAI, or if an S-NSSAI of the configured NSSAI or, without it, of the default configured NSSAI was not rejected for one of these two reasons. The same after a REGISTRATION REJECT. -/
abbrev noSlicesKeepsN1 : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is hasAllowedNssai ∨ x.isNot allRejectedForGood) ∧ x.concerns [disablesN1ForPlmn]
  demands x := x.done = false
  respected := { facts := [(hasAllowedNssai, true)], deed := disablesN1ForPlmn, done := false }
  broken := { facts := [(hasAllowedNssai, true)], deed := disablesN1ForPlmn, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesKeepsN1.watch : Watch noSlicesKeepsN1 where read := fun es => onlyAbout [disablesN1ForPlmn] (ueSteps (refused [62]) .whole es ++ rejectedAs (refused [62]) [62] es)

/-- #62 (No network slices available): without allowed and configured NSSAI, a UE whose default configured NSSAI still has a slice not rejected may remain where it is, reselect cells as usual, and register again with that default. The same after a REGISTRATION REJECT; if this rejected a registration for mobility and periodic registration update, the UE asks by such a registration, not by an initial one. -/
abbrev noSlicesDefaultSlices : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.isNot hasAllowedNssai ∧ x.isNot hasConfiguredNssai ∧ x.is someDefaultNotRejected ∧ x.exceptUpdate [performs registrationWithDefaultSlices] ∧ x.concerns [performs staysInCell, performs cellReselection, performs registrationWithDefaultSlices]
  demands x := x.done = true
  respected := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, true)], deed := performs staysInCell, done := true }
  broken := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, true)], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesDefaultSlices.watch : Watch noSlicesDefaultSlices where read := fun es => onlyAbout [performs staysInCell, performs cellReselection, performs registrationWithDefaultSlices] (ueSteps (refused [62]) .whole es ++ rejectedAs (refused [62]) [62] es)

/-- #62 (No network slices available): without allowed and configured NSSAI, if all the S-NSSAIs in the default configured NSSAI are rejected and at least one S-NSSAI is rejected for the current registration area, the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE and searches for a suitable cell in another tracking area outside the current registration area; the Forbidden TAI(s) IE for roaming is not included, or the UE is operating in SNPN access operation mode. -/
abbrev noSlicesArea : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot hasAllowedNssai ∧ x.isNot hasConfiguredNssai ∧ x.isNot someDefaultNotRejected ∧ x.is someRejectedInArea ∧ (x.isNot (carries 0x1d) ∨ x.is snpnMode) ∧ x.concerns [enters limitedService, performs cellSearchOutsideArea]
  demands x := x.done = true
  respected := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (someRejectedInArea, true), (carries 0x1d, false)], deed := enters limitedService, done := true }
  broken := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (someRejectedInArea, true), (carries 0x1d, false)], deed := enters limitedService, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesArea.watch : Watch noSlicesArea where read := fun es => onlyAbout [enters limitedService, performs cellSearchOutsideArea] (ueSteps (refused [62]) .whole es)

/-- #62 (No network slices available): without allowed and configured NSSAI, if all the S-NSSAIs in the default configured NSSAI are rejected and at least one S-NSSAI is rejected for the current registration area, a UE not operating in SNPN access operation mode stores the TAIs of the current registration area in the list of "5GS forbidden tracking areas for roaming" and memorizes that this is for an S-NSSAI rejected there, if the Forbidden TAI(s) IE for roaming is not included. -/
abbrev noSlicesAreaTais : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot hasAllowedNssai ∧ x.isNot hasConfiguredNssai ∧ x.isNot someDefaultNotRejected ∧ x.is someRejectedInArea ∧ x.isNot snpnMode ∧ x.isNot (carries 0x1d) ∧ x.concerns [stores areaTaisRoaming]
  demands x := x.done = true
  respected := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (someRejectedInArea, true), (snpnMode, false), (carries 0x1d, false)], deed := stores areaTaisRoaming, done := true }
  broken := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (someRejectedInArea, true), (snpnMode, false), (carries 0x1d, false)], deed := stores areaTaisRoaming, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesAreaTais.watch : Watch noSlicesAreaTais where read := fun es => onlyAbout [stores areaTaisRoaming] (ueSteps (refused [62]) .whole es)

/-- #62 (No network slices available): without allowed and configured NSSAI, if all the S-NSSAIs in the default configured NSSAI are rejected and at least one S-NSSAI is rejected for the current registration area, a UE not operating in SNPN access operation mode does not store them if the Forbidden TAI(s) IE for roaming is included. -/
abbrev noSlicesAreaTaisLeft : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot hasAllowedNssai ∧ x.isNot hasConfiguredNssai ∧ x.isNot someDefaultNotRejected ∧ x.is someRejectedInArea ∧ x.isNot snpnMode ∧ x.is (carries 0x1d) ∧ x.concerns [stores areaTaisRoaming]
  demands x := x.done = false
  respected := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (someRejectedInArea, true), (snpnMode, false), (carries 0x1d, true)], deed := stores areaTaisRoaming, done := false }
  broken := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (someRejectedInArea, true), (snpnMode, false), (carries 0x1d, true)], deed := stores areaTaisRoaming, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesAreaTaisLeft.watch : Watch noSlicesAreaTaisLeft where read := fun es => onlyAbout [stores areaTaisRoaming] (ueSteps (refused [62]) .whole es)

/-- #62 (No network slices available): without allowed and configured NSSAI, if all the S-NSSAIs in the default configured NSSAI are rejected and at least one S-NSSAI is rejected for the current registration area, a UE operating in SNPN access operation mode stores and memorizes them for the current SNPN. -/
abbrev noSlicesAreaTaisOfSnpn : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot hasAllowedNssai ∧ x.isNot hasConfiguredNssai ∧ x.isNot someDefaultNotRejected ∧ x.is someRejectedInArea ∧ x.is snpnMode ∧ x.concerns [stores areaTaisRoamingSnpn]
  demands x := x.done = true
  respected := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (someRejectedInArea, true), (snpnMode, true)], deed := stores areaTaisRoamingSnpn, done := true }
  broken := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (someRejectedInArea, true), (snpnMode, true)], deed := stores areaTaisRoamingSnpn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesAreaTaisOfSnpn.watch : Watch noSlicesAreaTaisOfSnpn where read := fun es => onlyAbout [stores areaTaisRoamingSnpn] (ueSteps (refused [62]) .whole es)

/-- #62 (No network slices available): in this case, for a UE supporting access to an SNPN using credentials from a credentials holder, equivalent SNPNs or both, this is also for the selected entry of the "list of subscriber data" or the selected PLMN subscription. -/
abbrev noSlicesAreaTaisOfEntry : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot hasAllowedNssai ∧ x.isNot hasConfiguredNssai ∧ x.isNot someDefaultNotRejected ∧ x.is someRejectedInArea ∧ x.is snpnMode ∧ (x.is supportsCredentialsHolder ∨ x.is supportsEquivalentSnpns) ∧ x.concerns [stores areaTaisRoamingEntry]
  demands x := x.done = true
  respected := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (someRejectedInArea, true), (snpnMode, true), (supportsCredentialsHolder, true)], deed := stores areaTaisRoamingEntry, done := true }
  broken := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (someRejectedInArea, true), (snpnMode, true), (supportsCredentialsHolder, true)], deed := stores areaTaisRoamingEntry, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesAreaTaisOfEntry.watch : Watch noSlicesAreaTaisOfEntry where read := fun es => onlyAbout [stores areaTaisRoamingEntry] (ueSteps (refused [62]) .whole es)

/-- #62 (No network slices available): without allowed and configured NSSAI, in the other cases, the UE may perform a PLMN selection or SNPN selection. The same after a REGISTRATION REJECT. -/
abbrev noSlicesDefaultSelection : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.isNot hasAllowedNssai ∧ x.isNot hasConfiguredNssai ∧ x.isNot someDefaultNotRejected ∧ x.isNot someRejectedInArea ∧ x.concerns [performs plmnOrSnpnSelection]
  demands x := x.done = true
  respected := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (someRejectedInArea, false)], deed := performs plmnOrSnpnSelection, done := true }
  broken := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (someRejectedInArea, false)], deed := performs plmnOrSnpnSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesDefaultSelection.watch : Watch noSlicesDefaultSelection where read := fun es => onlyAbout [performs plmnOrSnpnSelection] (ueSteps (refused [62]) .whole es ++ rejectedAs (refused [62]) [62] es)

/-- #62 (No network slices available): in these other cases, if each S-NSSAI in the default configured NSSAI was rejected for the current PLMN or SNPN or for the failed or revoked NSSAA, the UE may disable the N1 mode capability for the current PLMN or SNPN. The same after a REGISTRATION REJECT. -/
abbrev noSlicesDefaultDisablesN1 : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.isNot hasAllowedNssai ∧ x.isNot hasConfiguredNssai ∧ x.isNot someDefaultNotRejected ∧ x.isNot someRejectedInArea ∧ x.is allRejectedForGood ∧ x.concerns [disablesN1ForPlmn]
  demands x := x.done = true
  respected := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (someRejectedInArea, false), (allRejectedForGood, true)], deed := disablesN1ForPlmn, done := true }
  broken := { facts := [(hasAllowedNssai, false), (hasConfiguredNssai, false), (someDefaultNotRejected, false), (someRejectedInArea, false), (allRejectedForGood, true)], deed := disablesN1ForPlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesDefaultDisablesN1.watch : Watch noSlicesDefaultDisablesN1 where read := fun es => onlyAbout [disablesN1ForPlmn] (ueSteps (refused [62]) .whole es ++ rejectedAs (refused [62]) [62] es)

/-- #62 (No network slices available): if all the S-NSSAIs of the allowed NSSAI and configured NSSAI or, without both, of the default configured NSSAI are rejected, and the UE has rejected NSSAI for the maximum number of UEs reached and wants to obtain services in the current serving cell without a PLMN or SNPN selection, it may stay there and attempt to use these S-NSSAIs after their removal. The same after a REGISTRATION REJECT. -/
abbrev noSlicesWaitsForRoom : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := ((x.is hasAllowedNssai ∨ x.is hasConfiguredNssai) ∧ x.isNot someSliceNotRejected ∨ x.isNot hasAllowedNssai ∧ x.isNot hasConfiguredNssai ∧ x.isNot someDefaultNotRejected) ∧ x.is waitsForRoom ∧ x.concerns [performs staysInCell, performs useAfterRoom]
  demands x := x.done = true
  respected := { facts := [(hasAllowedNssai, true), (someSliceNotRejected, false), (waitsForRoom, true)], deed := performs staysInCell, done := true }
  broken := { facts := [(hasAllowedNssai, true), (someSliceNotRejected, false), (waitsForRoom, true)], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesWaitsForRoom.watch : Watch noSlicesWaitsForRoom where read := fun es => onlyAbout [performs staysInCell, performs useAfterRoom] (ueSteps (refused [62]) .whole es ++ rejectedAs (refused [62]) [62] es)

/-- #62 (No network slices available): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it in addition sets the EPS update status to EU2 NOT UPDATED, resets the attach attempt counter and enters EMM-DEREGISTERED. The same after a REGISTRATION REJECT, the access being the one over which it came. -/
abbrev noSlicesEps : Rule (Step (refused [62])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.is forUpdate ∧ x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.concerns [setsEpsStatus epsNotUpdated, resets attachCounter, entersEmm emmDeregistered]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := setsEpsStatus epsNotUpdated, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := setsEpsStatus epsNotUpdated, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSlicesEps.watch : Watch noSlicesEps where read := fun es => onlyAbout [setsEpsStatus epsNotUpdated, resets attachCounter, entersEmm emmDeregistered] (ueSteps (refused [62]) .whole es ++ rejectedAs (refused [62]) [62] es)

/-! ## #72 (Non-3GPP access to 5GCN not allowed) -/

/-- #72 (Non-3GPP access to 5GCN not allowed): for non-3GPP access, the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, deletes 5G-GUTI, last visited registered TAI, TAI list and ngKSI, resets the registration attempt counter and enters 5GMM-DEREGISTERED. The same after a SERVICE REJECT, but for the registration attempt counter, and with the 5G-GUTI and the ngKSI only if the UE is not registering or registered to the same PLMN over both accesses. -/
abbrev noNon3gppStatus : Rule (Step (refused [72])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .non) ∧ x.is (registered .non) ∨ x.is (over .gpp) ∧ x.is (requestFor .non) ∧ x.is samePlmnOnBoth) ∧ x.exceptService [resets registrationCounter] ∧ (¬ x.is serviceRefused ∨ x.isNot samePlmnOnBoth ∨ { x.deed with access := none } ∉ [deletes guti5g, deletes ngKsi]) ∧ x.concerns [(setsUpdateStatus roamingNotAllowed).over .non, storesUpdateStatus.over .non, (deletes guti5g).over .non, (deletes lastTai).over .non, (deletes taiList).over .non, (deletes ngKsi).over .non, (resets registrationCounter).over .non, (enters deregistered).over .non]
  demands x := x.done = true
  respected := { facts := [(over .non, true), (registered .non, true)], deed := (setsUpdateStatus roamingNotAllowed).over .non, done := true }
  broken := { facts := [(over .non, true), (registered .non, true)], deed := (setsUpdateStatus roamingNotAllowed).over .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNon3gppStatus.watch : Watch noNon3gppStatus where read := fun es => onlyAbout [(setsUpdateStatus roamingNotAllowed).over .non, storesUpdateStatus.over .non, (deletes guti5g).over .non, (deletes lastTai).over .non, (deletes taiList).over .non, (deletes ngKsi).over .non, (resets registrationCounter).over .non, (enters deregistered).over .non] (ueSteps (refused [72]) .whole es)

/-- #72 (Non-3GPP access to 5GCN not allowed): the UE disables the N1 mode capability for non-3GPP access. The same after a SERVICE REJECT. -/
abbrev noNon3gppDisables : Rule (Step (refused [72])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .non) ∧ x.is (registered .non) ∨ x.is (over .gpp) ∧ x.is (requestFor .non) ∧ x.is samePlmnOnBoth) ∧ x.concerns [disablesN1 .non]
  demands x := x.done = true
  respected := { facts := [(over .non, true), (registered .non, true)], deed := disablesN1 .non, done := true }
  broken := { facts := [(over .non, true), (registered .non, true)], deed := disablesN1 .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNon3gppDisables.watch : Watch noNon3gppDisables where read := fun es => onlyAbout [disablesN1 .non] (ueSteps (refused [72]) .whole es)

/-- #72 (Non-3GPP access to 5GCN not allowed): if the UE is not currently registered over 3GPP access, it may enter 5GMM-DEREGISTERED.PLMN-SEARCH in order to perform a PLMN selection. The same after a SERVICE REJECT. -/
abbrev noNon3gppSearch : Rule (Step (refused [72])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := (x.is (over .non) ∧ x.is (registered .non) ∨ x.is (over .gpp) ∧ x.is (requestFor .non) ∧ x.is samePlmnOnBoth) ∧ x.isNot (registered .gpp) ∧ x.concerns [(enters plmnSearch).over .gpp, performs plmnSelection]
  demands x := x.done = true
  respected := { facts := [(over .non, true), (registered .non, true), (registered .gpp, false)], deed := (enters plmnSearch).over .gpp, done := true }
  broken := { facts := [(over .non, true), (registered .non, true), (registered .gpp, false)], deed := (enters plmnSearch).over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNon3gppSearch.watch : Watch noNon3gppSearch where read := fun es => onlyAbout [(enters plmnSearch).over .gpp, performs plmnSelection] (ueSteps (refused [72]) .whole es)

/-! ## #77 (Wireline access area not allowed) -/

/-- #77 (Wireline access area not allowed): the 5G-RG and the W-AGF acting on behalf of the FN-CRG or of the N5GC device set the 5GS update status to 5U3 ROAMING NOT ALLOWED and store it, delete 5G-GUTI, last visited registered TAI, TAI list and ngKSI, reset the registration attempt counter, enter 5GMM-DEREGISTERED and act as 5.3.23 says. The same after a SERVICE REJECT, but for the registration attempt counter. The same after a REGISTRATION REJECT. -/
abbrev noWirelineStatus : Rule (Step (refused [77])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE", "5G-RG", "W-AGF"]
  applies x := x.is wirelineAccess ∧ ¬ x.is actsForFnBrg ∧ x.exceptService [resets registrationCounter] ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, enters deregistered, performs wirelineHandling]
  demands x := x.done = true
  respected := { facts := [(wirelineAccess, true)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(wirelineAccess, true)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noWirelineStatus.watch : Watch noWirelineStatus where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter, enters deregistered, performs wirelineHandling] (ueSteps (refused [77]) .whole es ++ rejectedAs (refused [77]) [77] es)

/-! ## #79 (UAS services not allowed) -/

/-- #79 (UAS services not allowed): a UE supporting UAS services sets the 5GS update status to 5U2 NOT UPDATED and resets the registration attempt counter. The same after a REGISTRATION REJECT. -/
abbrev noUasStatus : Rule (Step (refused [79])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is supportsUas ∧ x.concerns [setsUpdateStatus notUpdated, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [(supportsUas, true)], deed := setsUpdateStatus notUpdated, done := true }
  broken := { facts := [(supportsUas, true)], deed := setsUpdateStatus notUpdated, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUasStatus.watch : Watch noUasStatus where read := fun es => onlyAbout [setsUpdateStatus notUpdated, resets registrationCounter] (ueSteps (refused [79]) .whole es ++ rejectedAs (refused [79]) [79] es)

/-- #79 (UAS services not allowed): a UE supporting UAS services enters 5GMM-DEREGISTERED.NORMAL-SERVICE or 5GMM-DEREGISTERED.PLMN-SEARCH. -/
abbrev noUasState : Rule (Step (refused [79])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is supportsUas ∧ x.done = true ∧ x.deed.verb = (enters "").verb ∧ x.deed.value ≠ deregistered
  demands x := x.deed.value ∈ [normalService, plmnSearch]
  respected := { facts := [(supportsUas, true)], deed := enters normalService, done := true }
  broken := { facts := [(supportsUas, true)], deed := enters limitedService, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUasState.watch : Watch noUasState where read := ueSteps (refused [79])

/-- #79 (UAS services not allowed): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it in addition sets the EPS update status to EU2 NOT UPDATED, resets the attach attempt counter and enters EMM-DEREGISTERED. The same after a REGISTRATION REJECT, the access being the one over which it came. -/
abbrev noUasEps : Rule (Step (refused [79])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.is forUpdate ∧ x.is supportsUas ∧ x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.concerns [setsEpsStatus epsNotUpdated, resets attachCounter, entersEmm emmDeregistered]
  demands x := x.done = true
  respected := { facts := [(supportsUas, true), (singleRegistration, true), (requestFor .gpp, true)], deed := setsEpsStatus epsNotUpdated, done := true }
  broken := { facts := [(supportsUas, true), (singleRegistration, true), (requestFor .gpp, true)], deed := setsEpsStatus epsNotUpdated, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUasEps.watch : Watch noUasEps where read := fun es => onlyAbout [setsEpsStatus epsNotUpdated, resets attachCounter, entersEmm emmDeregistered] (ueSteps (refused [79]) .whole es ++ rejectedAs (refused [79]) [79] es)

/-- #79 (UAS services not allowed): if the UE re-attempts the registration procedure to the current PLMN, its REGISTRATION REQUEST does not include the service-level device ID set to the CAA-level UAV ID. -/
abbrev noUavIdAgain : Rule (Step (sendsKind registrationRequestName)) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is uasRefused ∧ x.concerns [includesUavId]
  demands x := x.done = false
  respected := { facts := [(uasRefused, true)], deed := includesUavId, done := false }
  broken := { facts := [(uasRefused, true)], deed := includesUavId, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUavIdAgain.watch : Watch noUavIdAgain where read := fun es => onlyAbout [includesUavId] (ueSteps (sendsKind registrationRequestName) .whole es)

end FiveG.Nas
