import FiveG.Nas.Reading

/-! What the UE does with "re-registration not required" and 5GMM causes #11, #12, #13, #15, #78 (24.501 5.5.2.3.2). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## #11 (PLMN not allowed) -/

/-- #11 (PLMN not allowed): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, deletes any 5G-GUTI, last visited registered TAI, TAI list and ngKSI, deletes the list of equivalent PLMNs and resets the registration attempt counter. -/
abbrev noPlmnStatus : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnStatus.watch : Watch noPlmnStatus where read := ueSteps (refused [11])

/-- #11 (PLMN not allowed): for 3GPP access, the UE enters 5GMM-DEREGISTERED.PLMN-SEARCH and performs a PLMN selection. -/
abbrev noPlmnSearch : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.is (requestFor .gpp) ∧ x.concerns [(enters plmnSearch).over .gpp, performs plmnSelection]
  demands x := x.done = true
  respected := { facts := [(requestFor .gpp, true)], deed := (enters plmnSearch).over .gpp, done := true }
  broken := { facts := [(requestFor .gpp, true)], deed := (enters plmnSearch).over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnSearch.watch : Watch noPlmnSearch where read := ueSteps (refused [11])

/-- #11 (PLMN not allowed): for non-3GPP access, the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE and performs network selection as 24.502 says. -/
abbrev noPlmnSearchNon3gpp : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.is (requestFor .non) ∧ x.concerns [(enters limitedService).over .non, performs networkSelection]
  demands x := x.done = true
  respected := { facts := [(requestFor .non, true)], deed := (enters limitedService).over .non, done := true }
  broken := { facts := [(requestFor .non, true)], deed := (enters limitedService).over .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnSearchNon3gpp.watch : Watch noPlmnSearchNon3gpp where read := ueSteps (refused [11])

/-- #11 (PLMN not allowed): the UE stores the PLMN identity in the forbidden PLMN list as 5.3.13A says. -/
abbrev noPlmnForbids : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.concerns [stores plmnForbidden]
  demands x := x.done = true
  respected := { facts := [], deed := stores plmnForbidden, done := true }
  broken := { facts := [], deed := stores plmnForbidden, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnForbids.watch : Watch noPlmnForbids where read := ueSteps (refused [11])

/-- #11 (PLMN not allowed): if the UE is configured to use T3245, it starts T3245 and proceeds as 5.3.19A.1 says. -/
abbrev noPlmnT3245 : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.is usesT3245 ∧ x.concerns [starts t3245, performs t3245Handling]
  demands x := x.done = true
  respected := { facts := [(usesT3245, true)], deed := starts t3245, done := true }
  broken := { facts := [(usesT3245, true)], deed := starts t3245, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnT3245.watch : Watch noPlmnT3245 where read := ueSteps (refused [11])

/-- #11 (PLMN not allowed): if the UE is not configured to use T3245, it does not start it. -/
abbrev noPlmnNoT3245 : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.isNot usesT3245 ∧ x.concerns [starts t3245]
  demands x := x.done = false
  respected := { facts := [(usesT3245, false)], deed := starts t3245, done := false }
  broken := { facts := [(usesT3245, false)], deed := starts t3245, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnNoT3245.watch : Watch noPlmnNoT3245 where read := ueSteps (refused [11])

/-- #11 (PLMN not allowed): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it handles the EMM parameters as 24.301 says for a DETACH REQUEST with the EMM cause of the same value and "re-attach not required". -/
abbrev noPlmnEmm : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.concerns [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnEmm.watch : Watch noPlmnEmm where read := ueSteps (refused [11])

/-- #11 (PLMN not allowed): if the UE also supports the registration procedure over the other access to the same PLMN, it in addition handles the 5GMM parameters and state for this access likewise. -/
abbrev noPlmnOtherAccess : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.is supportsOtherAccessToSamePlmn ∧ x.concerns [performs otherAccessLikewise]
  demands x := x.done = true
  respected := { facts := [(supportsOtherAccessToSamePlmn, true)], deed := performs otherAccessLikewise, done := true }
  broken := { facts := [(supportsOtherAccessToSamePlmn, true)], deed := performs otherAccessLikewise, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnOtherAccess.watch : Watch noPlmnOtherAccess where read := ueSteps (refused [11])

/-- #11 (PLMN not allowed): if the UE receives the Disaster return wait range IE and supports MINT, it deletes the disaster return wait range stored, if any, and stores the one received. -/
abbrev noPlmnWaitRange : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ x.is (carries 0x2c) ∧ x.is supportsMint ∧ x.concerns [deletes waitRange, stores waitRange]
  demands x := x.done = true
  respected := { facts := [(carries 0x2c, true), (supportsMint, true)], deed := deletes waitRange, done := true }
  broken := { facts := [(carries 0x2c, true), (supportsMint, true)], deed := deletes waitRange, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnWaitRange.watch : Watch noPlmnWaitRange where read := ueSteps (refused [11])

/-- #11 (PLMN not allowed): the UE does not store a disaster return wait range if it does not support MINT. -/
abbrev noPlmnNoWaitRange : Rule (Step (refused [11])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.is snpnCell ∧ x.is snpnMode) ∧ (x.isNot supportsMint) ∧ x.concerns [stores waitRange]
  demands x := x.done = false
  respected := { facts := [(supportsMint, false)], deed := stores waitRange, done := false }
  broken := { facts := [(supportsMint, false)], deed := stores waitRange, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPlmnNoWaitRange.watch : Watch noPlmnNoWaitRange where read := ueSteps (refused [11])

/-! ## #12 (Tracking area not allowed) -/

/-- #12 (Tracking area not allowed): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, and resets the registration attempt counter. -/
abbrev noAreaStatus : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaStatus.watch : Watch noAreaStatus where read := ueSteps (refused [12])

/-- #12 (Tracking area not allowed): the UE deletes last visited registered TAI and TAI list. -/
abbrev noAreaForgetsArea : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [deletes lastTai, deletes taiList]
  demands x := x.done = true
  respected := { facts := [], deed := deletes lastTai, done := true }
  broken := { facts := [], deed := deletes lastTai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaForgetsArea.watch : Watch noAreaForgetsArea where read := ueSteps (refused [12])

/-- #12 (Tracking area not allowed): if the UE is not registering or has not registered to the same PLMN over both accesses, it additionally deletes 5G-GUTI and ngKSI. -/
abbrev noAreaForgetsIds : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot samePlmnOnBoth ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, false)], deed := deletes guti5g, done := true }
  broken := { facts := [(samePlmnOnBoth, false)], deed := deletes guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaForgetsIds.watch : Watch noAreaForgetsIds where read := ueSteps (refused [12])

/-- #12 (Tracking area not allowed): if the UE is registering or has registered to the same PLMN over both accesses, it does not delete 5G-GUTI and ngKSI. -/
abbrev noAreaKeepsIds : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is samePlmnOnBoth ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = false
  respected := { facts := [(samePlmnOnBoth, true)], deed := deletes guti5g, done := false }
  broken := { facts := [(samePlmnOnBoth, true)], deed := deletes guti5g, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaKeepsIds.watch : Watch noAreaKeepsIds where read := ueSteps (refused [12])

/-- #12 (Tracking area not allowed): the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE. -/
abbrev noAreaLimited : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [enters limitedService]
  demands x := x.done = true
  respected := { facts := [], deed := enters limitedService, done := true }
  broken := { facts := [], deed := enters limitedService, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaLimited.watch : Watch noAreaLimited where read := ueSteps (refused [12])

/-- #12 (Tracking area not allowed): a UE outside SNPN mode that gets no list of forbidden TAIs for regional service with the message stores the current TAI in the list of "5GS forbidden tracking areas for regional provision of service". -/
abbrev noAreaStoresTai : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot snpnMode ∧ x.isNot (carries 0x1e) ∧ x.concerns [stores currentTaiRegional]
  demands x := x.done = true
  respected := { facts := [(snpnMode, false), (carries 0x1e, false)], deed := stores currentTaiRegional, done := true }
  broken := { facts := [(snpnMode, false), (carries 0x1e, false)], deed := stores currentTaiRegional, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaStoresTai.watch : Watch noAreaStoresTai where read := ueSteps (refused [12])

/-- #12 (Tracking area not allowed): otherwise, the current TAI is not stored in this list. -/
abbrev noAreaLeavesTai : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is snpnMode ∨ x.is (carries 0x1e)) ∧ x.concerns [stores currentTaiRegional]
  demands x := x.done = false
  respected := { facts := [(snpnMode, true)], deed := stores currentTaiRegional, done := false }
  broken := { facts := [(snpnMode, true)], deed := stores currentTaiRegional, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaLeavesTai.watch : Watch noAreaLeavesTai where read := ueSteps (refused [12])

/-- #12 (Tracking area not allowed): a UE in SNPN mode stores the current TAI in the list of "5GS forbidden tracking areas for regional provision of service" for the current SNPN, kept apart for each subscription (entry of subscriber data or PLMN subscription). -/
abbrev noAreaStoresTaiOfSnpn : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnMode ∧ x.concerns [stores currentTaiRegionalSnpn]
  demands x := x.done = true
  respected := { facts := [(snpnMode, true)], deed := stores currentTaiRegionalSnpn, done := true }
  broken := { facts := [(snpnMode, true)], deed := stores currentTaiRegionalSnpn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaStoresTaiOfSnpn.watch : Watch noAreaStoresTaiOfSnpn where read := ueSteps (refused [12])

/-- #12 (Tracking area not allowed): if the SNPN is an SNPN selected for localized services in SNPN, the UE stores the current TAI there along with the GINs broadcast by the SNPN, if any. -/
abbrev noAreaStoresTaiWithGins : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is localizedSnpn ∧ x.concerns [stores currentTaiRegionalGin]
  demands x := x.done = true
  respected := { facts := [(localizedSnpn, true)], deed := stores currentTaiRegionalGin, done := true }
  broken := { facts := [(localizedSnpn, true)], deed := stores currentTaiRegionalGin, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaStoresTaiWithGins.watch : Watch noAreaStoresTaiWithGins where read := ueSteps (refused [12])

/-- #12 (Tracking area not allowed): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it handles the EMM parameters as 24.301 says for a DETACH REQUEST with the EMM cause of the same value and "re-attach not required". -/
abbrev noAreaEmm : Rule (Step (refused [12])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.concerns [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAreaEmm.watch : Watch noAreaEmm where read := ueSteps (refused [12])

/-! ## #13 (Roaming not allowed in this tracking area) -/

/-- #13 (Roaming not allowed in this tracking area): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, and resets the registration attempt counter. -/
abbrev noRoamingStatus : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingStatus.watch : Watch noRoamingStatus where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): the UE deletes last visited registered TAI and TAI list. -/
abbrev noRoamingForgetsArea : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [deletes lastTai, deletes taiList]
  demands x := x.done = true
  respected := { facts := [], deed := deletes lastTai, done := true }
  broken := { facts := [], deed := deletes lastTai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingForgetsArea.watch : Watch noRoamingForgetsArea where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): if the UE is not registering or has not registered to the same PLMN over both accesses, it additionally deletes 5G-GUTI and ngKSI. -/
abbrev noRoamingForgetsIds : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot samePlmnOnBoth ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, false)], deed := deletes guti5g, done := true }
  broken := { facts := [(samePlmnOnBoth, false)], deed := deletes guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingForgetsIds.watch : Watch noRoamingForgetsIds where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): if the UE is registering or has registered to the same PLMN over both accesses, it does not delete 5G-GUTI and ngKSI. -/
abbrev noRoamingKeepsIds : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is samePlmnOnBoth ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = false
  respected := { facts := [(samePlmnOnBoth, true)], deed := deletes guti5g, done := false }
  broken := { facts := [(samePlmnOnBoth, true)], deed := deletes guti5g, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingKeepsIds.watch : Watch noRoamingKeepsIds where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): if the UE is not registering or has not registered to the same PLMN over both accesses, it additionally deletes the list of equivalent PLMNs, if available. -/
abbrev noRoamingForgetsPlmns : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot samePlmnOnBoth ∧ x.isNot snpnMode ∧ x.concerns [deletes equivalentPlmns]
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, false), (snpnMode, false)], deed := deletes equivalentPlmns, done := true }
  broken := { facts := [(samePlmnOnBoth, false), (snpnMode, false)], deed := deletes equivalentPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingForgetsPlmns.watch : Watch noRoamingForgetsPlmns where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): if the UE is not registering or has not registered to the same PLMN over both accesses, it additionally deletes the list of equivalent SNPNs, if available. -/
abbrev noRoamingForgetsSnpns : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot samePlmnOnBoth ∧ x.is snpnMode ∧ x.concerns [deletes equivalentSnpns]
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, false), (snpnMode, true)], deed := deletes equivalentSnpns, done := true }
  broken := { facts := [(samePlmnOnBoth, false), (snpnMode, true)], deed := deletes equivalentSnpns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingForgetsSnpns.watch : Watch noRoamingForgetsSnpns where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): otherwise it does not delete these lists. -/
abbrev noRoamingKeepsPlmns : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is samePlmnOnBoth ∧ x.concerns [deletes equivalentPlmns, deletes equivalentSnpns]
  demands x := x.done = false
  respected := { facts := [(samePlmnOnBoth, true)], deed := deletes equivalentPlmns, done := false }
  broken := { facts := [(samePlmnOnBoth, true)], deed := deletes equivalentPlmns, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingKeepsPlmns.watch : Watch noRoamingKeepsPlmns where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): for 3GPP access, the UE enters 5GMM-DEREGISTERED.PLMN-SEARCH and performs a PLMN selection or SNPN selection. -/
abbrev noRoamingSearch : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (requestFor .gpp) ∧ x.concerns [(enters plmnSearch).over .gpp, performs plmnOrSnpnSelection]
  demands x := x.done = true
  respected := { facts := [(requestFor .gpp, true)], deed := (enters plmnSearch).over .gpp, done := true }
  broken := { facts := [(requestFor .gpp, true)], deed := (enters plmnSearch).over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingSearch.watch : Watch noRoamingSearch where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): for non-3GPP access, the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE and performs network selection as 24.502 says. -/
abbrev noRoamingSearchNon3gpp : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (requestFor .non) ∧ x.concerns [(enters limitedService).over .non, performs networkSelection]
  demands x := x.done = true
  respected := { facts := [(requestFor .non, true)], deed := (enters limitedService).over .non, done := true }
  broken := { facts := [(requestFor .non, true)], deed := (enters limitedService).over .non, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingSearchNon3gpp.watch : Watch noRoamingSearchNon3gpp where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): a UE outside SNPN mode that gets no list of forbidden TAIs for roaming with the message stores the current TAI in the list of "5GS forbidden tracking areas for roaming". -/
abbrev noRoamingStoresTai : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot snpnMode ∧ x.isNot (carries 0x1d) ∧ x.concerns [stores currentTaiRoaming]
  demands x := x.done = true
  respected := { facts := [(snpnMode, false), (carries 0x1d, false)], deed := stores currentTaiRoaming, done := true }
  broken := { facts := [(snpnMode, false), (carries 0x1d, false)], deed := stores currentTaiRoaming, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingStoresTai.watch : Watch noRoamingStoresTai where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): otherwise, the current TAI is not stored in this list. -/
abbrev noRoamingLeavesTai : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is snpnMode ∨ x.is (carries 0x1d)) ∧ x.concerns [stores currentTaiRoaming]
  demands x := x.done = false
  respected := { facts := [(snpnMode, true)], deed := stores currentTaiRoaming, done := false }
  broken := { facts := [(snpnMode, true)], deed := stores currentTaiRoaming, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingLeavesTai.watch : Watch noRoamingLeavesTai where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): a UE in SNPN mode stores the current TAI in the list of "5GS forbidden tracking areas for roaming" for the current SNPN, kept apart for each subscription (entry of subscriber data or PLMN subscription). -/
abbrev noRoamingStoresTaiOfSnpn : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnMode ∧ x.concerns [stores currentTaiRoamingSnpn]
  demands x := x.done = true
  respected := { facts := [(snpnMode, true)], deed := stores currentTaiRoamingSnpn, done := true }
  broken := { facts := [(snpnMode, true)], deed := stores currentTaiRoamingSnpn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingStoresTaiOfSnpn.watch : Watch noRoamingStoresTaiOfSnpn where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): if the SNPN is an SNPN selected for localized services in SNPN, the UE stores the current TAI there along with the GINs broadcast by the SNPN, if any. -/
abbrev noRoamingStoresTaiWithGins : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is localizedSnpn ∧ x.concerns [stores currentTaiRoamingGin]
  demands x := x.done = true
  respected := { facts := [(localizedSnpn, true)], deed := stores currentTaiRoamingGin, done := true }
  broken := { facts := [(localizedSnpn, true)], deed := stores currentTaiRoamingGin, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingStoresTaiWithGins.watch : Watch noRoamingStoresTaiWithGins where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it handles the EMM parameters as 24.301 says for a DETACH REQUEST with the EMM cause of the same value and "re-attach not required". -/
abbrev noRoamingEmm : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.concerns [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingEmm.watch : Watch noRoamingEmm where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): if the PLMN of the AMF is an allowable PLMN of the UE, the UE receives the Disaster return wait range IE and supports MINT, it deletes the disaster return wait range stored, if any, and stores the one received. -/
abbrev noRoamingWaitRange : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot forbiddenPlmn ∧ x.is (carries 0x2c) ∧ x.is supportsMint ∧ x.concerns [deletes waitRange, stores waitRange]
  demands x := x.done = true
  respected := { facts := [(forbiddenPlmn, false), (carries 0x2c, true), (supportsMint, true)], deed := deletes waitRange, done := true }
  broken := { facts := [(forbiddenPlmn, false), (carries 0x2c, true), (supportsMint, true)], deed := deletes waitRange, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingWaitRange.watch : Watch noRoamingWaitRange where read := ueSteps (refused [13])

/-- #13 (Roaming not allowed in this tracking area): the UE does not store a disaster return wait range if it does not support MINT, or if the PLMN is a forbidden PLMN. -/
abbrev noRoamingNoWaitRange : Rule (Step (refused [13])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isNot supportsMint ∨ x.is forbiddenPlmn) ∧ x.concerns [stores waitRange]
  demands x := x.done = false
  respected := { facts := [(supportsMint, false)], deed := stores waitRange, done := false }
  broken := { facts := [(supportsMint, false)], deed := stores waitRange, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRoamingNoWaitRange.watch : Watch noRoamingNoWaitRange where read := ueSteps (refused [13])

/-! ## #15 (No suitable cells in tracking area) -/

/-- #15 (No suitable cells in tracking area): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, and resets the registration attempt counter. -/
abbrev noCellStatus : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(over .gpp, true)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellStatus.watch : Watch noCellStatus where read := ueSteps (refused [15])

/-- #15 (No suitable cells in tracking area): the UE deletes last visited registered TAI and TAI list. -/
abbrev noCellForgetsArea : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.concerns [deletes lastTai, deletes taiList]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true)], deed := deletes lastTai, done := true }
  broken := { facts := [(over .gpp, true)], deed := deletes lastTai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellForgetsArea.watch : Watch noCellForgetsArea where read := ueSteps (refused [15])

/-- #15 (No suitable cells in tracking area): if the UE is not registering or has not registered to the same PLMN over both accesses, it additionally deletes 5G-GUTI and ngKSI. -/
abbrev noCellForgetsIds : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.isNot samePlmnOnBoth ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (samePlmnOnBoth, false)], deed := deletes guti5g, done := true }
  broken := { facts := [(over .gpp, true), (samePlmnOnBoth, false)], deed := deletes guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellForgetsIds.watch : Watch noCellForgetsIds where read := ueSteps (refused [15])

/-- #15 (No suitable cells in tracking area): if the UE is registering or has registered to the same PLMN over both accesses, it does not delete 5G-GUTI and ngKSI. -/
abbrev noCellKeepsIds : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.is samePlmnOnBoth ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = false
  respected := { facts := [(over .gpp, true), (samePlmnOnBoth, true)], deed := deletes guti5g, done := false }
  broken := { facts := [(over .gpp, true), (samePlmnOnBoth, true)], deed := deletes guti5g, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellKeepsIds.watch : Watch noCellKeepsIds where read := ueSteps (refused [15])

/-- #15 (No suitable cells in tracking area): the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE and searches for a suitable cell in another tracking area. -/
abbrev noCellLimited : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.concerns [enters limitedService, performs cellSearch]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true)], deed := enters limitedService, done := true }
  broken := { facts := [(over .gpp, true)], deed := enters limitedService, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellLimited.watch : Watch noCellLimited where read := ueSteps (refused [15])

/-- #15 (No suitable cells in tracking area): a UE outside SNPN mode that gets, with the message, neither forbidden TAIs for roaming nor an access technology utilization control stores the current TAI in the list of "5GS forbidden tracking areas for roaming". -/
abbrev noCellStoresTai : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.isNot snpnMode ∧ x.isNot (carries 0x1d) ∧ x.isNot (carries 0x63) ∧ x.concerns [stores currentTaiRoaming]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (snpnMode, false), (carries 0x1d, false), (carries 0x63, false)], deed := stores currentTaiRoaming, done := true }
  broken := { facts := [(over .gpp, true), (snpnMode, false), (carries 0x1d, false), (carries 0x63, false)], deed := stores currentTaiRoaming, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellStoresTai.watch : Watch noCellStoresTai where read := ueSteps (refused [15])

/-- #15 (No suitable cells in tracking area): otherwise, the current TAI is not stored in this list. -/
abbrev noCellLeavesTai : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ (x.is snpnMode ∨ x.is (carries 0x1d) ∨ x.is (carries 0x63)) ∧ x.concerns [stores currentTaiRoaming]
  demands x := x.done = false
  respected := { facts := [(over .gpp, true), (snpnMode, true)], deed := stores currentTaiRoaming, done := false }
  broken := { facts := [(over .gpp, true), (snpnMode, true)], deed := stores currentTaiRoaming, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellLeavesTai.watch : Watch noCellLeavesTai where read := ueSteps (refused [15])

/-- #15 (No suitable cells in tracking area): a UE in SNPN mode stores the current TAI in the list of "5GS forbidden tracking areas for roaming" for the current SNPN, kept apart for each subscription (entry of subscriber data or PLMN subscription). -/
abbrev noCellStoresTaiOfSnpn : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.is snpnMode ∧ x.concerns [stores currentTaiRoamingSnpn]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (snpnMode, true)], deed := stores currentTaiRoamingSnpn, done := true }
  broken := { facts := [(over .gpp, true), (snpnMode, true)], deed := stores currentTaiRoamingSnpn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellStoresTaiOfSnpn.watch : Watch noCellStoresTaiOfSnpn where read := ueSteps (refused [15])

/-- #15 (No suitable cells in tracking area): if the SNPN is an SNPN selected for localized services in SNPN, the UE stores the current TAI there along with the GINs broadcast by the SNPN, if any. -/
abbrev noCellStoresTaiWithGins : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.is localizedSnpn ∧ x.concerns [stores currentTaiRoamingGin]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (localizedSnpn, true)], deed := stores currentTaiRoamingGin, done := true }
  broken := { facts := [(over .gpp, true), (localizedSnpn, true)], deed := stores currentTaiRoamingGin, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellStoresTaiWithGins.watch : Watch noCellStoresTaiWithGins where read := ueSteps (refused [15])

/-- #15 (No suitable cells in tracking area): if the Access technology utilization control IE is present, the UE stores the information received together with the PLMN identity of the current PLMN in the list of "PLMNs with associated access technology restrictions". -/
abbrev noCellUtilization : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.is (carries 0x63) ∧ x.concerns [stores utilizationWithPlmn]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (carries 0x63, true)], deed := stores utilizationWithPlmn, done := true }
  broken := { facts := [(over .gpp, true), (carries 0x63, true)], deed := stores utilizationWithPlmn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellUtilization.watch : Watch noCellUtilization where read := ueSteps (refused [15])

/-- #15 (No suitable cells in tracking area): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it handles the EMM parameters as 24.301 says for a DETACH REQUEST with the EMM cause of the same value and "re-attach not required". -/
abbrev noCellEmm : Rule (Step (refused [15])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∨ x.is (requestFor .gpp)) ∧ x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.concerns [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := true }
  broken := { facts := [(over .gpp, true), (singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCellEmm.watch : Watch noCellEmm where read := ueSteps (refused [15])

/-! ## #78 (PLMN not allowed to operate at the present UE location) -/

/-- #78 (PLMN not allowed to operate at the present UE location): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, and resets the registration attempt counter. -/
abbrev notHereStatus : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(satelliteFeatures, true)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereStatus.watch : Watch notHereStatus where read := ueSteps (refused [78])

/-- #78 (PLMN not allowed to operate at the present UE location): the UE deletes last visited registered TAI and TAI list. -/
abbrev notHereForgetsArea : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.concerns [deletes lastTai, deletes taiList]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true)], deed := deletes lastTai, done := true }
  broken := { facts := [(satelliteFeatures, true)], deed := deletes lastTai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereForgetsArea.watch : Watch notHereForgetsArea where read := ueSteps (refused [78])

/-- #78 (PLMN not allowed to operate at the present UE location): if the UE is not registering or has not registered to the same PLMN over both accesses, it additionally deletes 5G-GUTI and ngKSI. -/
abbrev notHereForgetsIds : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.isNot samePlmnOnBoth ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, false)], deed := deletes guti5g, done := true }
  broken := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, false)], deed := deletes guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereForgetsIds.watch : Watch notHereForgetsIds where read := ueSteps (refused [78])

/-- #78 (PLMN not allowed to operate at the present UE location): if the UE is registering or has registered to the same PLMN over both accesses, it does not delete 5G-GUTI and ngKSI. -/
abbrev notHereKeepsIds : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.is samePlmnOnBoth ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = false
  respected := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, true)], deed := deletes guti5g, done := false }
  broken := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, true)], deed := deletes guti5g, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereKeepsIds.watch : Watch notHereKeepsIds where read := ueSteps (refused [78])

/-- #78 (PLMN not allowed to operate at the present UE location): if the UE is not registering or has not registered to the same PLMN over both accesses, it additionally deletes the list of equivalent PLMNs. -/
abbrev notHereForgetsPlmns : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.isNot samePlmnOnBoth ∧ x.concerns [deletes equivalentPlmns]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, false)], deed := deletes equivalentPlmns, done := true }
  broken := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, false)], deed := deletes equivalentPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereForgetsPlmns.watch : Watch notHereForgetsPlmns where read := ueSteps (refused [78])

/-- #78 (PLMN not allowed to operate at the present UE location): otherwise it does not delete this list. -/
abbrev notHereKeepsPlmns : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.is samePlmnOnBoth ∧ x.concerns [deletes equivalentPlmns]
  demands x := x.done = false
  respected := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, true)], deed := deletes equivalentPlmns, done := false }
  broken := { facts := [(satelliteFeatures, true), (samePlmnOnBoth, true)], deed := deletes equivalentPlmns, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereKeepsPlmns.watch : Watch notHereKeepsPlmns where read := ueSteps (refused [78])

/-- #78 (PLMN not allowed to operate at the present UE location): for satellite NG-RAN access, the UE stores the PLMN identity and, if known, the current geographical location in the list of "PLMNs not allowed to operate at the present UE location". -/
abbrev notHereSatellite : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.is satelliteAccess ∧ x.concerns [stores plmnAtLocation]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true), (satelliteAccess, true)], deed := stores plmnAtLocation, done := true }
  broken := { facts := [(satelliteFeatures, true), (satelliteAccess, true)], deed := stores plmnAtLocation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereSatellite.watch : Watch notHereSatellite where read := ueSteps (refused [78])

/-- #78 (PLMN not allowed to operate at the present UE location): for NG-RAN access, the UE stores the PLMN/access technology combination and, if known, the current geographical location in the list of "LSP PLMNs not allowed to operate at the present UE location". -/
abbrev notHereTerrestrial : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.isNot satelliteAccess ∧ x.concerns [stores lspPlmnAtLocation]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true), (satelliteAccess, false)], deed := stores lspPlmnAtLocation, done := true }
  broken := { facts := [(satelliteFeatures, true), (satelliteAccess, false)], deed := stores lspPlmnAtLocation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereTerrestrial.watch : Watch notHereTerrestrial where read := ueSteps (refused [78])

/-- #78 (PLMN not allowed to operate at the present UE location): the UE starts a corresponding timer instance, enters 5GMM-DEREGISTERED.PLMN-SEARCH and performs a PLMN selection. -/
abbrev notHereSearch : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.concerns [starts locationTimer, enters plmnSearch, performs plmnSelection]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true)], deed := starts locationTimer, done := true }
  broken := { facts := [(satelliteFeatures, true)], deed := starts locationTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereSearch.watch : Watch notHereSearch where read := ueSteps (refused [78])

/-- #78 (PLMN not allowed to operate at the present UE location): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it handles the EMM parameters as 24.301 says for a DETACH REQUEST with the EMM cause of the same value and "re-attach not required". -/
abbrev notHereEmm : Rule (Step (refused [78])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is satelliteFeatures ∨ x.is satelliteAccess) ∧ x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.concerns [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
  demands x := x.done = true
  respected := { facts := [(satelliteFeatures, true), (singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := true }
  broken := { facts := [(satelliteFeatures, true), (singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notHereEmm.watch : Watch notHereEmm where read := ueSteps (refused [78])

end FiveG.Nas
