import FiveG.Nas.Registration.Rejection
import FiveG.Nas.Reading

/-! What the UE does with "re-registration not required" and 5GMM causes #11, #12, #13, #15, #78 (24.501 5.5.2.3.2). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## #11 (PLMN not allowed) -/

/-- #11 (PLMN not allowed): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, deletes any 5G-GUTI, last visited registered TAI, TAI list and ngKSI, deletes the list of equivalent PLMNs and resets the registration attempt counter. The same after a SERVICE REJECT, but for the registration attempt counter. The same after a REGISTRATION REJECT. -/
abbrev noPlmnStatus : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.exceptService [resets registrationCounter] ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnStatus.watch : Watch noPlmnStatus where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, resets registrationCounter] (ueSteps (refused [11]) .whole es ++ rejectedAs (refused [11]) [11] es)

/-- #11 (PLMN not allowed): for 3GPP access, the UE enters 5GMM-DEREGISTERED.PLMN-SEARCH and performs a PLMN selection. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, the access being the one over which it came. -/
abbrev noPlmnSearch : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.is (requestFor .gpp) ∧ x.concerns [(enters plmnSearch).over .gpp, performs plmnSelection]
  demands x := x.done = true
  respected := { facts := [(requestFor .gpp, true)], deed := (enters plmnSearch).over .gpp, done := true }
  broken := { facts := [(requestFor .gpp, true)], deed := (enters plmnSearch).over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnSearch.watch : Watch noPlmnSearch where read := fun es => onlyAbout [(enters plmnSearch).over .gpp, performs plmnSelection] (ueSteps (refused [11]) .whole es ++ rejectedAs (refused [11]) [11] es)

/-- #11 (PLMN not allowed): for non-3GPP access, the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE and performs network selection as 24.502 says. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, the access being the one over which it came. -/
abbrev noPlmnSearchNon3gpp : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.is (requestFor .non) ∧ x.concerns [(enters limitedService).over .non, performs networkSelection]
  demands x := x.done = true
  respected := { facts := [(requestFor .non, true)], deed := (enters limitedService).over .non, done := true }
  broken := { facts := [(requestFor .non, true)], deed := (enters limitedService).over .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnSearchNon3gpp.watch : Watch noPlmnSearchNon3gpp where read := fun es => onlyAbout [(enters limitedService).over .non, performs networkSelection] (ueSteps (refused [11]) .whole es ++ rejectedAs (refused [11]) [11] es)

/-- #11 (PLMN not allowed): the UE stores the PLMN identity in the forbidden PLMN list as 5.3.13A says. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noPlmnForbids : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.concerns [stores plmnForbidden]
  demands x := x.done = true
  respected := { facts := [], deed := stores plmnForbidden, done := true }
  broken := { facts := [], deed := stores plmnForbidden, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnForbids.watch : Watch noPlmnForbids where read := fun es => onlyAbout [stores plmnForbidden] (ueSteps (refused [11]) .whole es ++ rejectedAs (refused [11]) [11] es)

/-- #11 (PLMN not allowed): if the UE is configured to use T3245, it starts T3245 and proceeds as 5.3.19A.1 says. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noPlmnT3245 : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.is usesT3245 ∧ x.concerns [starts t3245, performs t3245Handling]
  demands x := x.done = true
  respected := { facts := [(usesT3245, true)], deed := starts t3245, done := true }
  broken := { facts := [(usesT3245, true)], deed := starts t3245, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnT3245.watch : Watch noPlmnT3245 where read := fun es => onlyAbout [starts t3245, performs t3245Handling] (ueSteps (refused [11]) .whole es ++ rejectedAs (refused [11]) [11] es)

/-- #11 (PLMN not allowed): if the UE is not configured to use T3245, it does not start it. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noPlmnNoT3245 : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.isNot usesT3245 ∧ x.concerns [starts t3245]
  demands x := x.done = false
  respected := { facts := [(usesT3245, false)], deed := starts t3245, done := false }
  broken := { facts := [(usesT3245, false)], deed := starts t3245, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnNoT3245.watch : Watch noPlmnNoT3245 where read := fun es => onlyAbout [starts t3245] (ueSteps (refused [11]) .whole es ++ rejectedAs (refused [11]) [11] es)

/-- #11 (PLMN not allowed): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it handles the EMM parameters as 24.301 says for a DETACH REQUEST with the EMM cause of the same value and "re-attach not required". This is not asked after a SERVICE REJECT. -/
abbrev noPlmnEmm : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.exceptService [] ∧ x.concerns [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnEmm.watch : Watch noPlmnEmm where read := fun es => onlyAbout [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter] (ueSteps (refused [11]) .whole es)

/-- #11 (PLMN not allowed): a UE that also supports the registration procedure over the other access to the same PLMN handles in addition the 5GMM parameters and state for this access likewise. The same after a SERVICE REJECT, if it was successfully integrity checked. The same after a REGISTRATION REJECT, if it was successfully integrity checked. -/
abbrev noPlmnOtherAccess : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.is supportsOtherAccessToSamePlmn ∧ x.checkedIfReject ∧ x.concerns [performs otherAccessLikewise]
  demands x := x.done = true
  respected := { facts := [(supportsOtherAccessToSamePlmn, true)], deed := performs otherAccessLikewise, done := true }
  broken := { facts := [(supportsOtherAccessToSamePlmn, true)], deed := performs otherAccessLikewise, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnOtherAccess.watch : Watch noPlmnOtherAccess where read := fun es => onlyAbout [performs otherAccessLikewise] (ueSteps (refused [11]) .whole es ++ rejectedAs (refused [11]) [11] es)

/-- #11 (PLMN not allowed): if the UE receives the Disaster return wait range IE and supports MINT, it deletes the disaster return wait range stored, if any, and stores the one received. The same after a SERVICE REJECT. -/
abbrev noPlmnWaitRange : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.is (carries 0x2c) ∧ x.is supportsMint ∧ x.concerns [deletes waitRange, stores waitRange]
  demands x := x.done = true
  respected := { facts := [(carries 0x2c, true), (supportsMint, true)], deed := deletes waitRange, done := true }
  broken := { facts := [(carries 0x2c, true), (supportsMint, true)], deed := deletes waitRange, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnWaitRange.watch : Watch noPlmnWaitRange where read := fun es => onlyAbout [deletes waitRange, stores waitRange] (ueSteps (refused [11]) .whole es)

/-- #11 (PLMN not allowed): the UE does not store a disaster return wait range if it does not support MINT. The same after a SERVICE REJECT. -/
abbrev noPlmnNoWaitRange : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ (x.isNot supportsMint) ∧ x.concerns [stores waitRange]
  demands x := x.done = false
  respected := { facts := [(supportsMint, false)], deed := stores waitRange, done := false }
  broken := { facts := [(supportsMint, false)], deed := stores waitRange, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnNoWaitRange.watch : Watch noPlmnNoWaitRange where read := fun es => onlyAbout [stores waitRange] (ueSteps (refused [11]) .whole es)

/-! ## #12 (Tracking area not allowed) -/

/-- #12 (Tracking area not allowed): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, and resets the registration attempt counter. The same after a SERVICE REJECT, but for the registration attempt counter. The same after a REGISTRATION REJECT. -/
abbrev noAreaStatus : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.exceptService [resets registrationCounter] ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaStatus.watch : Watch noAreaStatus where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter] (ueSteps (refused [12]) .whole es ++ rejectedAs (refused [12]) [12] es)

/-- #12 (Tracking area not allowed): the UE deletes last visited registered TAI and TAI list. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noAreaForgetsArea : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [deletes lastTai, deletes taiList]
  demands x := x.done = true
  respected := { facts := [], deed := deletes lastTai, done := true }
  broken := { facts := [], deed := deletes lastTai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaForgetsArea.watch : Watch noAreaForgetsArea where read := fun es => onlyAbout [deletes lastTai, deletes taiList] (ueSteps (refused [12]) .whole es ++ rejectedAs (refused [12]) [12] es)

/-- #12 (Tracking area not allowed): unless the UE is registering or has registered to the same PLMN over both accesses, it additionally deletes 5G-GUTI and ngKSI. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noAreaForgetsIds : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot samePlmnOnBoth ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, false)], deed := deletes guti5g, done := true }
  broken := { facts := [(samePlmnOnBoth, false)], deed := deletes guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaForgetsIds.watch : Watch noAreaForgetsIds where read := fun es => onlyAbout [deletes guti5g, deletes ngKsi] (ueSteps (refused [12]) .whole es ++ rejectedAs (refused [12]) [12] es)

/-- #12 (Tracking area not allowed): if the UE is registering or has registered to the same PLMN over both accesses, it does not delete 5G-GUTI and ngKSI. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noAreaKeepsIds : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is samePlmnOnBoth ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = false
  respected := { facts := [(samePlmnOnBoth, true)], deed := deletes guti5g, done := false }
  broken := { facts := [(samePlmnOnBoth, true)], deed := deletes guti5g, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaKeepsIds.watch : Watch noAreaKeepsIds where read := fun es => onlyAbout [deletes guti5g, deletes ngKsi] (ueSteps (refused [12]) .whole es ++ rejectedAs (refused [12]) [12] es)

/-- #12 (Tracking area not allowed): the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE. The same after a SERVICE REJECT. -/
abbrev noAreaLimited : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [enters limitedService]
  demands x := x.done = true
  respected := { facts := [], deed := enters limitedService, done := true }
  broken := { facts := [], deed := enters limitedService, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaLimited.watch : Watch noAreaLimited where read := fun es => onlyAbout [enters limitedService] (ueSteps (refused [12]) .whole es)

/-- #12 (Tracking area not allowed): a UE outside SNPN mode that gets no list of forbidden TAIs for regional service with the message adds the current TAI to the list of "5GS forbidden tracking areas for regional provision of service". After a SERVICE REJECT, it does so whether or not this IE is there. The same after a REGISTRATION REJECT. -/
abbrev noAreaStoresTai : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot snpnMode ∧ (x.isNot (carries 0x1e) ∨ x.is serviceRefused) ∧ x.concerns [stores currentTaiRegional]
  demands x := x.done = true
  respected := { facts := [(snpnMode, false), (carries 0x1e, false)], deed := stores currentTaiRegional, done := true }
  broken := { facts := [(snpnMode, false), (carries 0x1e, false)], deed := stores currentTaiRegional, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaStoresTai.watch : Watch noAreaStoresTai where read := fun es => onlyAbout [stores currentTaiRegional] (ueSteps (refused [12]) .whole es ++ rejectedAs (refused [12]) [12] es)

/-- #12 (Tracking area not allowed): otherwise, the current TAI is not stored in this list. After a SERVICE REJECT, only for a UE in SNPN access operation mode. The same after a REGISTRATION REJECT. -/
abbrev noAreaLeavesTai : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is snpnMode ∨ (x.is (carries 0x1e) ∧ ¬ x.is serviceRefused)) ∧ x.concerns [stores currentTaiRegional]
  demands x := x.done = false
  respected := { facts := [(snpnMode, true)], deed := stores currentTaiRegional, done := false }
  broken := { facts := [(snpnMode, true)], deed := stores currentTaiRegional, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaLeavesTai.watch : Watch noAreaLeavesTai where read := fun es => onlyAbout [stores currentTaiRegional] (ueSteps (refused [12]) .whole es ++ rejectedAs (refused [12]) [12] es)

/-- #12 (Tracking area not allowed): a UE in SNPN mode adds the current TAI to the current SNPN's list of "5GS forbidden tracking areas for regional provision of service", kept apart for each subscription (entry of subscriber data or PLMN subscription). The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noAreaStoresTaiOfSnpn : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnMode ∧ x.concerns [stores currentTaiRegionalSnpn]
  demands x := x.done = true
  respected := { facts := [(snpnMode, true)], deed := stores currentTaiRegionalSnpn, done := true }
  broken := { facts := [(snpnMode, true)], deed := stores currentTaiRegionalSnpn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaStoresTaiOfSnpn.watch : Watch noAreaStoresTaiOfSnpn where read := fun es => onlyAbout [stores currentTaiRegionalSnpn] (ueSteps (refused [12]) .whole es ++ rejectedAs (refused [12]) [12] es)

/-- #12 (Tracking area not allowed): if the SNPN is an SNPN selected for localized services in SNPN, the UE stores the current TAI there along with the GINs broadcast by the SNPN, if any. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noAreaStoresTaiWithGins : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is localizedSnpn ∧ x.exceptService [] ∧ x.concerns [stores currentTaiRegionalGin]
  demands x := x.done = true
  respected := { facts := [(localizedSnpn, true)], deed := stores currentTaiRegionalGin, done := true }
  broken := { facts := [(localizedSnpn, true)], deed := stores currentTaiRegionalGin, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaStoresTaiWithGins.watch : Watch noAreaStoresTaiWithGins where read := fun es => onlyAbout [stores currentTaiRegionalGin] (ueSteps (refused [12]) .whole es ++ rejectedAs (refused [12]) [12] es)

/-- #12 (Tracking area not allowed): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it handles the EMM parameters as 24.301 says for a DETACH REQUEST with the EMM cause of the same value and "re-attach not required". This is not asked after a SERVICE REJECT. -/
abbrev noAreaEmm : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.exceptService [] ∧ x.concerns [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaEmm.watch : Watch noAreaEmm where read := fun es => onlyAbout [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter] (ueSteps (refused [12]) .whole es)

/-! ## #13 (Roaming not allowed in this tracking area) -/

/-- #13 (Roaming not allowed in this tracking area): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, and resets the registration attempt counter. The same after a SERVICE REJECT, but for the registration attempt counter. The same after a REGISTRATION REJECT. -/
abbrev noRoamingStatus : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.exceptService [resets registrationCounter] ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingStatus.watch : Watch noRoamingStatus where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter] (ueSteps (refused [13]) .whole es ++ rejectedAs (refused [13]) [13] es)

/-- #13 (Roaming not allowed in this tracking area): the UE deletes last visited registered TAI and TAI list. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noRoamingForgetsArea : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.is forUpdate ∧ x.exceptService [] ∧ x.concerns [deletes lastTai, deletes taiList]
  demands x := x.done = true
  respected := { facts := [], deed := deletes lastTai, done := true }
  broken := { facts := [], deed := deletes lastTai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingForgetsArea.watch : Watch noRoamingForgetsArea where read := fun es => onlyAbout [deletes lastTai, deletes taiList] (ueSteps (refused [13]) .whole es ++ rejectedAs (refused [13]) [13] es)

/-- #13 (Roaming not allowed in this tracking area): unless the UE is registering or has registered to the same PLMN over both accesses, it additionally deletes 5G-GUTI and ngKSI. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noRoamingForgetsIds : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.is forUpdate ∧ x.isNot samePlmnOnBoth ∧ x.exceptService [] ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, false)], deed := deletes guti5g, done := true }
  broken := { facts := [(samePlmnOnBoth, false)], deed := deletes guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingForgetsIds.watch : Watch noRoamingForgetsIds where read := fun es => onlyAbout [deletes guti5g, deletes ngKsi] (ueSteps (refused [13]) .whole es ++ rejectedAs (refused [13]) [13] es)

/-- #13 (Roaming not allowed in this tracking area): if the UE is registering or has registered to the same PLMN over both accesses, it does not delete 5G-GUTI and ngKSI. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noRoamingKeepsIds : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.is forUpdate ∧ x.is samePlmnOnBoth ∧ x.exceptService [] ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = false
  respected := { facts := [(samePlmnOnBoth, true)], deed := deletes guti5g, done := false }
  broken := { facts := [(samePlmnOnBoth, true)], deed := deletes guti5g, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingKeepsIds.watch : Watch noRoamingKeepsIds where read := fun es => onlyAbout [deletes guti5g, deletes ngKsi] (ueSteps (refused [13]) .whole es ++ rejectedAs (refused [13]) [13] es)

/-- #13 (Roaming not allowed in this tracking area): unless the UE is registering or has registered to the same PLMN over both accesses, it additionally deletes the list of equivalent PLMNs, if available. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noRoamingForgetsPlmns : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot samePlmnOnBoth ∧ x.isNot snpnMode ∧ x.exceptService [] ∧ x.concerns [deletes equivalentPlmns]
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, false), (snpnMode, false)], deed := deletes equivalentPlmns, done := true }
  broken := { facts := [(samePlmnOnBoth, false), (snpnMode, false)], deed := deletes equivalentPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingForgetsPlmns.watch : Watch noRoamingForgetsPlmns where read := fun es => onlyAbout [deletes equivalentPlmns] (ueSteps (refused [13]) .whole es ++ rejectedAs (refused [13]) [13] es)

/-- #13 (Roaming not allowed in this tracking area): unless the UE is registering or has registered to the same PLMN over both accesses, it additionally deletes the list of equivalent SNPNs, if available. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noRoamingForgetsSnpns : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot samePlmnOnBoth ∧ x.is snpnMode ∧ x.exceptService [] ∧ x.concerns [deletes equivalentSnpns]
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, false), (snpnMode, true)], deed := deletes equivalentSnpns, done := true }
  broken := { facts := [(samePlmnOnBoth, false), (snpnMode, true)], deed := deletes equivalentSnpns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingForgetsSnpns.watch : Watch noRoamingForgetsSnpns where read := fun es => onlyAbout [deletes equivalentSnpns] (ueSteps (refused [13]) .whole es ++ rejectedAs (refused [13]) [13] es)

/-- #13 (Roaming not allowed in this tracking area): otherwise it does not delete these lists. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noRoamingKeepsPlmns : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is samePlmnOnBoth ∧ x.exceptService [] ∧ x.concerns [deletes equivalentPlmns, deletes equivalentSnpns]
  demands x := x.done = false
  respected := { facts := [(samePlmnOnBoth, true)], deed := deletes equivalentPlmns, done := false }
  broken := { facts := [(samePlmnOnBoth, true)], deed := deletes equivalentPlmns, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingKeepsPlmns.watch : Watch noRoamingKeepsPlmns where read := fun es => onlyAbout [deletes equivalentPlmns, deletes equivalentSnpns] (ueSteps (refused [13]) .whole es ++ rejectedAs (refused [13]) [13] es)

/-- #13 (Roaming not allowed in this tracking area): for 3GPP access, the UE enters 5GMM-DEREGISTERED.PLMN-SEARCH and performs a PLMN selection or SNPN selection. After a SERVICE REJECT, the selection is the same, and the state another one. -/
abbrev noRoamingSearch : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (requestFor .gpp) ∧ x.exceptService [enters plmnSearch] ∧ x.concerns [(enters plmnSearch).over .gpp, performs plmnOrSnpnSelection]
  demands x := x.done = true
  respected := { facts := [(requestFor .gpp, true)], deed := (enters plmnSearch).over .gpp, done := true }
  broken := { facts := [(requestFor .gpp, true)], deed := (enters plmnSearch).over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingSearch.watch : Watch noRoamingSearch where read := fun es => onlyAbout [(enters plmnSearch).over .gpp, performs plmnOrSnpnSelection] (ueSteps (refused [13]) .whole es)

/-- #13 (Roaming not allowed in this tracking area): for non-3GPP access, the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE and performs network selection as 24.502 says. After a SERVICE REJECT, the selection is the same, and the state another one. -/
abbrev noRoamingSearchNon3gpp : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (requestFor .non) ∧ x.exceptService [enters limitedService] ∧ x.concerns [(enters limitedService).over .non, performs networkSelection]
  demands x := x.done = true
  respected := { facts := [(requestFor .non, true)], deed := (enters limitedService).over .non, done := true }
  broken := { facts := [(requestFor .non, true)], deed := (enters limitedService).over .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingSearchNon3gpp.watch : Watch noRoamingSearchNon3gpp where read := fun es => onlyAbout [(enters limitedService).over .non, performs networkSelection] (ueSteps (refused [13]) .whole es)

/-- #13 (Roaming not allowed in this tracking area): a UE outside SNPN mode that gets no list of forbidden TAIs for roaming with the message stores the current TAI in the list of "5GS forbidden tracking areas for roaming". After a SERVICE REJECT, it does so whether or not this IE is there. The same after a REGISTRATION REJECT. At an update, a UE registered in S1 mode in dual-registration mode chooses its PLMN as 4.8.3 says instead (5.5.1.3.5). -/
abbrev noRoamingStoresTai : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.choosesAs483 ∧ x.isNot snpnMode ∧ (x.isNot (carries 0x1d) ∨ x.is serviceRefused) ∧ x.concerns [stores currentTaiRoaming]
  demands x := x.done = true
  respected := { facts := [(snpnMode, false), (carries 0x1d, false)], deed := stores currentTaiRoaming, done := true }
  broken := { facts := [(snpnMode, false), (carries 0x1d, false)], deed := stores currentTaiRoaming, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingStoresTai.watch : Watch noRoamingStoresTai where read := fun es => onlyAbout [stores currentTaiRoaming] (ueSteps (refused [13]) .whole es ++ rejectedAs (refused [13]) [13] es)

/-- #13 (Roaming not allowed in this tracking area): otherwise, the current TAI is not stored in this list. After a SERVICE REJECT, only for a UE in SNPN access operation mode. The same after a REGISTRATION REJECT. -/
abbrev noRoamingLeavesTai : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is snpnMode ∨ (x.is (carries 0x1d) ∧ ¬ x.is serviceRefused)) ∧ x.concerns [stores currentTaiRoaming]
  demands x := x.done = false
  respected := { facts := [(snpnMode, true)], deed := stores currentTaiRoaming, done := false }
  broken := { facts := [(snpnMode, true)], deed := stores currentTaiRoaming, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingLeavesTai.watch : Watch noRoamingLeavesTai where read := fun es => onlyAbout [stores currentTaiRoaming] (ueSteps (refused [13]) .whole es ++ rejectedAs (refused [13]) [13] es)

/-- #13 (Roaming not allowed in this tracking area): a UE in SNPN mode adds the current TAI to the current SNPN's list of "5GS forbidden tracking areas for roaming", kept apart for each subscription (entry of subscriber data or PLMN subscription). The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. At an update, a UE registered in S1 mode in dual-registration mode chooses its PLMN as 4.8.3 says instead (5.5.1.3.5). -/
abbrev noRoamingStoresTaiOfSnpn : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.choosesAs483 ∧ x.is snpnMode ∧ x.concerns [stores currentTaiRoamingSnpn]
  demands x := x.done = true
  respected := { facts := [(snpnMode, true)], deed := stores currentTaiRoamingSnpn, done := true }
  broken := { facts := [(snpnMode, true)], deed := stores currentTaiRoamingSnpn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingStoresTaiOfSnpn.watch : Watch noRoamingStoresTaiOfSnpn where read := fun es => onlyAbout [stores currentTaiRoamingSnpn] (ueSteps (refused [13]) .whole es ++ rejectedAs (refused [13]) [13] es)

/-- #13 (Roaming not allowed in this tracking area): if the SNPN is an SNPN selected for localized services in SNPN, the UE stores the current TAI there along with the GINs broadcast by the SNPN, if any. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT. At an update, a UE registered in S1 mode in dual-registration mode chooses its PLMN as 4.8.3 says instead (5.5.1.3.5). -/
abbrev noRoamingStoresTaiWithGins : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.choosesAs483 ∧ x.is localizedSnpn ∧ x.exceptService [] ∧ x.concerns [stores currentTaiRoamingGin]
  demands x := x.done = true
  respected := { facts := [(localizedSnpn, true)], deed := stores currentTaiRoamingGin, done := true }
  broken := { facts := [(localizedSnpn, true)], deed := stores currentTaiRoamingGin, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingStoresTaiWithGins.watch : Watch noRoamingStoresTaiWithGins where read := fun es => onlyAbout [stores currentTaiRoamingGin] (ueSteps (refused [13]) .whole es ++ rejectedAs (refused [13]) [13] es)

/-- #13 (Roaming not allowed in this tracking area): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it handles the EMM parameters as 24.301 says for a DETACH REQUEST with the EMM cause of the same value and "re-attach not required". This is not asked after a SERVICE REJECT. -/
abbrev noRoamingEmm : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.exceptService [] ∧ x.concerns [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingEmm.watch : Watch noRoamingEmm where read := fun es => onlyAbout [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter] (ueSteps (refused [13]) .whole es)

/-- #13 (Roaming not allowed in this tracking area): if the PLMN of the AMF is an allowable PLMN of the UE, the UE receives the Disaster return wait range IE and supports MINT, it deletes the disaster return wait range stored, if any, and stores the one received. After a SERVICE REJECT, in a forbidden PLMN too. -/
abbrev noRoamingWaitRange : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isNot forbiddenPlmn ∨ x.is serviceRefused) ∧ x.is (carries 0x2c) ∧ x.is supportsMint ∧ x.concerns [deletes waitRange, stores waitRange]
  demands x := x.done = true
  respected := { facts := [(forbiddenPlmn, false), (carries 0x2c, true), (supportsMint, true)], deed := deletes waitRange, done := true }
  broken := { facts := [(forbiddenPlmn, false), (carries 0x2c, true), (supportsMint, true)], deed := deletes waitRange, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingWaitRange.watch : Watch noRoamingWaitRange where read := fun es => onlyAbout [deletes waitRange, stores waitRange] (ueSteps (refused [13]) .whole es)

/-- #13 (Roaming not allowed in this tracking area): the UE does not store a disaster return wait range if it does not support MINT, or if the PLMN is a forbidden PLMN. After a SERVICE REJECT, only a UE that does not support MINT. -/
abbrev noRoamingNoWaitRange : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isNot supportsMint ∨ (x.is forbiddenPlmn ∧ ¬ x.is serviceRefused)) ∧ x.concerns [stores waitRange]
  demands x := x.done = false
  respected := { facts := [(supportsMint, false)], deed := stores waitRange, done := false }
  broken := { facts := [(supportsMint, false)], deed := stores waitRange, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingNoWaitRange.watch : Watch noRoamingNoWaitRange where read := fun es => onlyAbout [stores waitRange] (ueSteps (refused [13]) .whole es)

/-! ## #15 (No suitable cells in tracking area) -/

/-- #15 (No suitable cells in tracking area): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, and resets the registration attempt counter. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT, the access being the one over which it came. -/
abbrev noCellStatus : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.exceptService [] ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(over .gpp, true)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellStatus.watch : Watch noCellStatus where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter] (ueSteps (refused [15]) .whole es ++ rejectedAs (refused [15]) [15] es)

/-- #15 (No suitable cells in tracking area): the UE deletes last visited registered TAI and TAI list. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT, the access being the one over which it came. -/
abbrev noCellForgetsArea : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.is forUpdate ∧ (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.exceptService [] ∧ x.concerns [deletes lastTai, deletes taiList]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true)], deed := deletes lastTai, done := true }
  broken := { facts := [(over .gpp, true)], deed := deletes lastTai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellForgetsArea.watch : Watch noCellForgetsArea where read := fun es => onlyAbout [deletes lastTai, deletes taiList] (ueSteps (refused [15]) .whole es ++ rejectedAs (refused [15]) [15] es)

/-- #15 (No suitable cells in tracking area): unless the UE is registering or has registered to the same PLMN over both accesses, it additionally deletes 5G-GUTI and ngKSI. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT, the access being the one over which it came. -/
abbrev noCellForgetsIds : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.is forUpdate ∧ (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.isNot samePlmnOnBoth ∧ x.exceptService [] ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (samePlmnOnBoth, false)], deed := deletes guti5g, done := true }
  broken := { facts := [(over .gpp, true), (samePlmnOnBoth, false)], deed := deletes guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellForgetsIds.watch : Watch noCellForgetsIds where read := fun es => onlyAbout [deletes guti5g, deletes ngKsi] (ueSteps (refused [15]) .whole es ++ rejectedAs (refused [15]) [15] es)

/-- #15 (No suitable cells in tracking area): if the UE is registering or has registered to the same PLMN over both accesses, it does not delete 5G-GUTI and ngKSI. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT, the access being the one over which it came. -/
abbrev noCellKeepsIds : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ x.is forUpdate ∧ (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.is samePlmnOnBoth ∧ x.exceptService [] ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = false
  respected := { facts := [(over .gpp, true), (samePlmnOnBoth, true)], deed := deletes guti5g, done := false }
  broken := { facts := [(over .gpp, true), (samePlmnOnBoth, true)], deed := deletes guti5g, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellKeepsIds.watch : Watch noCellKeepsIds where read := fun es => onlyAbout [deletes guti5g, deletes ngKsi] (ueSteps (refused [15]) .whole es ++ rejectedAs (refused [15]) [15] es)

/-- #15 (No suitable cells in tracking area): the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE and searches for a suitable cell in another tracking area. This is not asked after a SERVICE REJECT. -/
abbrev noCellLimited : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.exceptService [] ∧ x.concerns [enters limitedService, performs cellSearch]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true)], deed := enters limitedService, done := true }
  broken := { facts := [(over .gpp, true)], deed := enters limitedService, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellLimited.watch : Watch noCellLimited where read := fun es => onlyAbout [enters limitedService, performs cellSearch] (ueSteps (refused [15]) .whole es)

/-- #15 (No suitable cells in tracking area): a UE outside SNPN mode that gets, with the message, neither forbidden TAIs for roaming nor an access technology utilization control stores the current TAI in the list of "5GS forbidden tracking areas for roaming". After a SERVICE REJECT that is not integrity protected, the Access technology utilization control IE does not prevent it. -/
abbrev noCellStoresTai : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.isNot snpnMode ∧ x.isNot (carries 0x1d) ∧ (x.isNot (carries 0x63) ∨ x.is serviceRefused ∧ x.isNot integrityProtected) ∧ x.concerns [stores currentTaiRoaming]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (snpnMode, false), (carries 0x1d, false), (carries 0x63, false)], deed := stores currentTaiRoaming, done := true }
  broken := { facts := [(over .gpp, true), (snpnMode, false), (carries 0x1d, false), (carries 0x63, false)], deed := stores currentTaiRoaming, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellStoresTai.watch : Watch noCellStoresTai where read := fun es => onlyAbout [stores currentTaiRoaming] (ueSteps (refused [15]) .whole es)

/-- #15 (No suitable cells in tracking area): otherwise, the current TAI is not stored in this list. After a SERVICE REJECT, the Access technology utilization control IE counts only if the message is integrity protected. -/
abbrev noCellLeavesTai : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ (x.is snpnMode ∨ x.is (carries 0x1d) ∨ x.is (carries 0x63) ∧ x.checkedIfService) ∧ x.concerns [stores currentTaiRoaming]
  demands x := x.done = false
  respected := { facts := [(over .gpp, true), (snpnMode, true)], deed := stores currentTaiRoaming, done := false }
  broken := { facts := [(over .gpp, true), (snpnMode, true)], deed := stores currentTaiRoaming, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellLeavesTai.watch : Watch noCellLeavesTai where read := fun es => onlyAbout [stores currentTaiRoaming] (ueSteps (refused [15]) .whole es)

/-- #15 (No suitable cells in tracking area): a UE in SNPN mode adds the current TAI to the current SNPN's list of "5GS forbidden tracking areas for roaming", kept apart for each subscription (entry of subscriber data or PLMN subscription). The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, the access being the one over which it came. -/
abbrev noCellStoresTaiOfSnpn : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.is snpnMode ∧ x.concerns [stores currentTaiRoamingSnpn]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (snpnMode, true)], deed := stores currentTaiRoamingSnpn, done := true }
  broken := { facts := [(over .gpp, true), (snpnMode, true)], deed := stores currentTaiRoamingSnpn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellStoresTaiOfSnpn.watch : Watch noCellStoresTaiOfSnpn where read := fun es => onlyAbout [stores currentTaiRoamingSnpn] (ueSteps (refused [15]) .whole es ++ rejectedAs (refused [15]) [15] es)

/-- #15 (No suitable cells in tracking area): if the SNPN is an SNPN selected for localized services in SNPN, the UE stores the current TAI there along with the GINs broadcast by the SNPN, if any. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT, the access being the one over which it came. -/
abbrev noCellStoresTaiWithGins : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.is localizedSnpn ∧ x.exceptService [] ∧ x.concerns [stores currentTaiRoamingGin]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (localizedSnpn, true)], deed := stores currentTaiRoamingGin, done := true }
  broken := { facts := [(over .gpp, true), (localizedSnpn, true)], deed := stores currentTaiRoamingGin, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellStoresTaiWithGins.watch : Watch noCellStoresTaiWithGins where read := fun es => onlyAbout [stores currentTaiRoamingGin] (ueSteps (refused [15]) .whole es ++ rejectedAs (refused [15]) [15] es)

/-- #15 (No suitable cells in tracking area): if the Access technology utilization control IE is present, the UE stores, in the list of "PLMNs with associated access technology restrictions", the information received together with the PLMN identity of the current PLMN. The same after a SERVICE REJECT, if it was successfully integrity checked. The same after a REGISTRATION REJECT, if it was successfully integrity checked. -/
abbrev noCellUtilization : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.is (carries 0x63) ∧ x.checkedIfReject ∧ x.concerns [stores utilizationWithPlmn]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (carries 0x63, true)], deed := stores utilizationWithPlmn, done := true }
  broken := { facts := [(over .gpp, true), (carries 0x63, true)], deed := stores utilizationWithPlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellUtilization.watch : Watch noCellUtilization where read := fun es => onlyAbout [stores utilizationWithPlmn] (ueSteps (refused [15]) .whole es ++ rejectedAs (refused [15]) [15] es)

/-- #15 (No suitable cells in tracking area): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it handles the EMM parameters as 24.301 says for a DETACH REQUEST with the EMM cause of the same value and "re-attach not required". This is not asked after a SERVICE REJECT. -/
abbrev noCellEmm : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.exceptService [] ∧ x.concerns [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := true }
  broken := { facts := [(over .gpp, true), (singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellEmm.watch : Watch noCellEmm where read := fun es => onlyAbout [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter] (ueSteps (refused [15]) .whole es)

/-! ## #78 (PLMN not allowed to operate at the present UE location) -/

/-- #78 (PLMN not allowed to operate at the present UE location): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, and resets the registration attempt counter. The same after a SERVICE REJECT, but for the registration attempt counter. The same after a REGISTRATION REJECT. -/
abbrev notHereStatus : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.exceptService [resets registrationCounter] ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(satelliteFeatures, true)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereStatus.watch : Watch notHereStatus where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter] (ueSteps (refused [78]) .whole es ++ rejectedAs (refused [78]) [78] es)

/-- #78 (PLMN not allowed to operate at the present UE location): the UE deletes last visited registered TAI and TAI list. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev notHereForgetsArea : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.concerns [deletes lastTai, deletes taiList]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true)], deed := deletes lastTai, done := true }
  broken := { facts := [(satelliteFeatures, true)], deed := deletes lastTai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereForgetsArea.watch : Watch notHereForgetsArea where read := fun es => onlyAbout [deletes lastTai, deletes taiList] (ueSteps (refused [78]) .whole es ++ rejectedAs (refused [78]) [78] es)

/-- #78 (PLMN not allowed to operate at the present UE location): unless the UE is registering or has registered to the same PLMN over both accesses, it additionally deletes 5G-GUTI and ngKSI. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev notHereForgetsIds : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.isNot samePlmnOnBoth ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, false)], deed := deletes guti5g, done := true }
  broken := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, false)], deed := deletes guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereForgetsIds.watch : Watch notHereForgetsIds where read := fun es => onlyAbout [deletes guti5g, deletes ngKsi] (ueSteps (refused [78]) .whole es ++ rejectedAs (refused [78]) [78] es)

/-- #78 (PLMN not allowed to operate at the present UE location): if the UE is registering or has registered to the same PLMN over both accesses, it does not delete 5G-GUTI and ngKSI. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev notHereKeepsIds : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.is samePlmnOnBoth ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = false
  respected := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, true)], deed := deletes guti5g, done := false }
  broken := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, true)], deed := deletes guti5g, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereKeepsIds.watch : Watch notHereKeepsIds where read := fun es => onlyAbout [deletes guti5g, deletes ngKsi] (ueSteps (refused [78]) .whole es ++ rejectedAs (refused [78]) [78] es)

/-- #78 (PLMN not allowed to operate at the present UE location): unless the UE is registering or has registered to the same PLMN over both accesses, it additionally deletes the list of equivalent PLMNs. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev notHereForgetsPlmns : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.isNot samePlmnOnBoth ∧ x.concerns [deletes equivalentPlmns]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, false)], deed := deletes equivalentPlmns, done := true }
  broken := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, false)], deed := deletes equivalentPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereForgetsPlmns.watch : Watch notHereForgetsPlmns where read := fun es => onlyAbout [deletes equivalentPlmns] (ueSteps (refused [78]) .whole es ++ rejectedAs (refused [78]) [78] es)

/-- #78 (PLMN not allowed to operate at the present UE location): otherwise it does not delete this list. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev notHereKeepsPlmns : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.is samePlmnOnBoth ∧ x.concerns [deletes equivalentPlmns]
  demands x := x.done = false
  respected := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, true)], deed := deletes equivalentPlmns, done := false }
  broken := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, true)], deed := deletes equivalentPlmns, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereKeepsPlmns.watch : Watch notHereKeepsPlmns where read := fun es => onlyAbout [deletes equivalentPlmns] (ueSteps (refused [78]) .whole es ++ rejectedAs (refused [78]) [78] es)

/-- #78 (PLMN not allowed to operate at the present UE location): for satellite NG-RAN access, the UE adds to the list of "PLMNs not allowed to operate at the present UE location" the PLMN identity and, if known, the current geographical location. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev notHereSatellite : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.is satelliteAccess ∧ x.concerns [stores plmnAtLocation]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true), (satelliteAccess, true)], deed := stores plmnAtLocation, done := true }
  broken := { facts := [(satelliteFeatures, true), (satelliteAccess, true)], deed := stores plmnAtLocation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereSatellite.watch : Watch notHereSatellite where read := fun es => onlyAbout [stores plmnAtLocation] (ueSteps (refused [78]) .whole es ++ rejectedAs (refused [78]) [78] es)

/-- #78 (PLMN not allowed to operate at the present UE location): for NG-RAN access, the UE adds to the list of "LSP PLMNs not allowed to operate at the present UE location" the PLMN/access technology combination and, if known, the current geographical location. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev notHereTerrestrial : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.isNot satelliteAccess ∧ x.concerns [stores lspPlmnAtLocation]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true), (satelliteAccess, false)], deed := stores lspPlmnAtLocation, done := true }
  broken := { facts := [(satelliteFeatures, true), (satelliteAccess, false)], deed := stores lspPlmnAtLocation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereTerrestrial.watch : Watch notHereTerrestrial where read := fun es => onlyAbout [stores lspPlmnAtLocation] (ueSteps (refused [78]) .whole es ++ rejectedAs (refused [78]) [78] es)

/-- #78 (PLMN not allowed to operate at the present UE location): the UE starts a corresponding timer instance, enters 5GMM-DEREGISTERED.PLMN-SEARCH and performs a PLMN selection. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev notHereSearch : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.concerns [starts locationTimer, enters plmnSearch, performs plmnSelection]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true)], deed := starts locationTimer, done := true }
  broken := { facts := [(satelliteFeatures, true)], deed := starts locationTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereSearch.watch : Watch notHereSearch where read := fun es => onlyAbout [starts locationTimer, enters plmnSearch, performs plmnSelection] (ueSteps (refused [78]) .whole es ++ rejectedAs (refused [78]) [78] es)

/-- #78 (PLMN not allowed to operate at the present UE location): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it handles the EMM parameters as 24.301 says for a DETACH REQUEST with the EMM cause of the same value and "re-attach not required". This is not asked after a SERVICE REJECT. -/
abbrev notHereEmm : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.exceptService [] ∧ x.concerns [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true), (singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := true }
  broken := { facts := [(satelliteFeatures, true), (singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereEmm.watch : Watch notHereEmm where read := fun es => onlyAbout [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter] (ueSteps (refused [78]) .whole es)

end FiveG.Nas
