import FiveG.Nas.Registration.Rejection
import FiveG.Nas.Reading

/-! What the UE does with "re-registration not required" and 5GMM causes #36, #74, #75, #93 (24.501 5.5.2.3.2). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## #36 (IAB-node operation not authorized) -/

/-- #36 (IAB-node operation not authorized): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, deletes any 5G-GUTI, last visited registered TAI, TAI list and ngKSI, and resets the registration attempt counter. The same after a SERVICE REJECT, but for the registration attempt counter. The same after a REGISTRATION REJECT. -/
abbrev noIabStatus : Rule (Step (refused [36])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is iabNode ∧ x.exceptService [resets registrationCounter] ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (iabNode, true)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(over .gpp, true), (iabNode, true)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIabStatus.watch : Watch noIabStatus where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, resets registrationCounter] (ueSteps (refused [36]) .whole es ++ rejectedAs (refused [36]) [36] es)

/-- #36 (IAB-node operation not authorized): if the UE is not operating in SNPN access operation mode, it deletes the list of equivalent PLMNs, enters 5GMM-DEREGISTERED.PLMN-SEARCH and performs a PLMN selection. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noIabSearch : Rule (Step (refused [36])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is iabNode ∧ x.isNot snpnMode ∧ x.concerns [deletes equivalentPlmns, enters plmnSearch, performs plmnSelection]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, false)], deed := deletes equivalentPlmns, done := true }
  broken := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, false)], deed := deletes equivalentPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIabSearch.watch : Watch noIabSearch where read := fun es => onlyAbout [deletes equivalentPlmns, enters plmnSearch, performs plmnSelection] (ueSteps (refused [36]) .whole es ++ rejectedAs (refused [36]) [36] es)

/-- #36 (IAB-node operation not authorized): the UE stores the PLMN identity in the forbidden PLMN list as 5.3.13A says. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noIabForbids : Rule (Step (refused [36])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is iabNode ∧ x.isNot snpnMode ∧ x.concerns [stores plmnForbidden]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, false)], deed := stores plmnForbidden, done := true }
  broken := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, false)], deed := stores plmnForbidden, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIabForbids.watch : Watch noIabForbids where read := fun es => onlyAbout [stores plmnForbidden] (ueSteps (refused [36]) .whole es ++ rejectedAs (refused [36]) [36] es)

/-- #36 (IAB-node operation not authorized): if the UE is configured to use T3245, it starts T3245 and proceeds as 5.3.19A.1 says. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noIabT3245 : Rule (Step (refused [36])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is iabNode ∧ x.isNot snpnMode ∧ x.is usesT3245 ∧ x.concerns [starts t3245, performs t3245Handling]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, false), (usesT3245, true)], deed := starts t3245, done := true }
  broken := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, false), (usesT3245, true)], deed := starts t3245, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIabT3245.watch : Watch noIabT3245 where read := fun es => onlyAbout [starts t3245, performs t3245Handling] (ueSteps (refused [36]) .whole es ++ rejectedAs (refused [36]) [36] es)

/-- #36 (IAB-node operation not authorized): if the UE is not configured to use T3245, it does not start it. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noIabNoT3245 : Rule (Step (refused [36])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is iabNode ∧ x.isNot snpnMode ∧ x.isNot usesT3245 ∧ x.concerns [starts t3245]
  demands x := x.done = false
  respected := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, false), (usesT3245, false)], deed := starts t3245, done := false }
  broken := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, false), (usesT3245, false)], deed := starts t3245, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIabNoT3245.watch : Watch noIabNoT3245 where read := fun es => onlyAbout [starts t3245] (ueSteps (refused [36]) .whole es ++ rejectedAs (refused [36]) [36] es)

/-- #36 (IAB-node operation not authorized): if the UE is not operating in SNPN access operation mode and is in single-registration mode, it in addition handles the EMM parameters as 24.301 says for a DETACH REQUEST with the EMM cause of the same value and "re-attach not required". This is not asked after a SERVICE REJECT. -/
abbrev noIabEmm : Rule (Step (refused [36])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is iabNode ∧ x.isNot snpnMode ∧ x.is singleRegistration ∧ x.exceptService [] ∧ x.concerns [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, false), (singleRegistration, true)], deed := asDetachRequest emmState, done := true }
  broken := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, false), (singleRegistration, true)], deed := asDetachRequest emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIabEmm.watch : Watch noIabEmm where read := fun es => onlyAbout [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter] (ueSteps (refused [36]) .whole es)

/-- #36 (IAB-node operation not authorized): if the UE is operating in SNPN access operation mode, it enters 5GMM-DEREGISTERED.PLMN-SEARCH and performs an SNPN selection. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noIabSearchSnpn : Rule (Step (refused [36])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is iabNode ∧ x.is snpnMode ∧ x.concerns [enters plmnSearch, performs snpnSelection]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, true)], deed := enters plmnSearch, done := true }
  broken := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, true)], deed := enters plmnSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIabSearchSnpn.watch : Watch noIabSearchSnpn where read := fun es => onlyAbout [enters plmnSearch, performs snpnSelection] (ueSteps (refused [36]) .whole es ++ rejectedAs (refused [36]) [36] es)

/-- #36 (IAB-node operation not authorized): if the UE supports neither credentials from a credentials holder nor equivalent SNPNs, it stores the SNPN identity in the "temporarily forbidden SNPNs" list, for 3GPP access. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noIabListPlain : Rule (Step (refused [36])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is iabNode ∧ x.is snpnMode ∧ x.isNot localizedSnpn ∧ x.isNot registeringForOnboarding ∧ x.isNot supportsCredentialsHolder ∧ x.isNot supportsEquivalentSnpns ∧ x.concerns [stores snpnTemporarily]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, true), (localizedSnpn, false), (registeringForOnboarding, false), (supportsCredentialsHolder, false), (supportsEquivalentSnpns, false)], deed := stores snpnTemporarily, done := true }
  broken := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, true), (localizedSnpn, false), (registeringForOnboarding, false), (supportsCredentialsHolder, false), (supportsEquivalentSnpns, false)], deed := stores snpnTemporarily, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIabListPlain.watch : Watch noIabListPlain where read := fun es => onlyAbout [stores snpnTemporarily] (ueSteps (refused [36]) .whole es ++ rejectedAs (refused [36]) [36] es)

/-- #36 (IAB-node operation not authorized): if the UE supports credentials from a credentials holder, equivalent SNPNs or both, the UE stores the SNPN identity in the "temporarily forbidden SNPNs" list for the access over which the message came and the selected entry of the "list of subscriber data" or the selected PLMN subscription, unless the SNPN is selected for localized services or the UE is performing initial registration for onboarding services in SNPN. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noIabList : Rule (Step (refused [36])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is iabNode ∧ x.is snpnMode ∧ x.isNot localizedSnpn ∧ x.isNot registeringForOnboarding ∧ (x.is supportsCredentialsHolder ∨ x.is supportsEquivalentSnpns) ∧ x.concerns [stores snpnTemporarilyEntry]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, true), (localizedSnpn, false), (registeringForOnboarding, false), (supportsCredentialsHolder, true)], deed := stores snpnTemporarilyEntry, done := true }
  broken := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, true), (localizedSnpn, false), (registeringForOnboarding, false), (supportsCredentialsHolder, true)], deed := stores snpnTemporarilyEntry, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIabList.watch : Watch noIabList where read := fun es => onlyAbout [stores snpnTemporarilyEntry] (ueSteps (refused [36]) .whole es ++ rejectedAs (refused [36]) [36] es)

/-- #36 (IAB-node operation not authorized): if the SNPN is an SNPN selected for localized services in SNPN, the UE stores the SNPN identity in the "temporarily forbidden SNPNs for access for localized services in SNPN" list for the access over which the message came and the selected entry or the selected PLMN subscription. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noIabListLocalized : Rule (Step (refused [36])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is iabNode ∧ x.is snpnMode ∧ x.is localizedSnpn ∧ x.isNot registeringForOnboarding ∧ x.concerns [stores snpnTemporarilyLocalized]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, true), (localizedSnpn, true), (registeringForOnboarding, false)], deed := stores snpnTemporarilyLocalized, done := true }
  broken := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, true), (localizedSnpn, true), (registeringForOnboarding, false)], deed := stores snpnTemporarilyLocalized, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIabListLocalized.watch : Watch noIabListLocalized where read := fun es => onlyAbout [stores snpnTemporarilyLocalized] (ueSteps (refused [36]) .whole es ++ rejectedAs (refused [36]) [36] es)

/-- #36 (IAB-node operation not authorized): if the UE is performing initial registration for onboarding services in SNPN, it stores the SNPN identity in the "temporarily forbidden SNPNs for onboarding services in SNPN" list for the access over which the message came. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noIabListOnboarding : Rule (Step (refused [36])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is iabNode ∧ x.is snpnMode ∧ x.is registeringForOnboarding ∧ x.concerns [stores snpnTemporarilyOnboarding]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, true), (registeringForOnboarding, true)], deed := stores snpnTemporarilyOnboarding, done := true }
  broken := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, true), (registeringForOnboarding, true)], deed := stores snpnTemporarilyOnboarding, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIabListOnboarding.watch : Watch noIabListOnboarding where read := fun es => onlyAbout [stores snpnTemporarilyOnboarding] (ueSteps (refused [36]) .whole es ++ rejectedAs (refused [36]) [36] es)

/-- #36 (IAB-node operation not authorized): if the UE supports access to an SNPN using credentials from a credentials holder, it stores the SNPN identity in the "temporarily forbidden SNPNs" list along with the GINs broadcast by the SNPN, if any, for the selected entry or the selected PLMN subscription. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noIabListWithGins : Rule (Step (refused [36])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is iabNode ∧ x.is snpnMode ∧ x.is supportsCredentialsHolder ∧ x.concerns [stores snpnTemporarilyGin]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, true), (supportsCredentialsHolder, true)], deed := stores snpnTemporarilyGin, done := true }
  broken := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, true), (supportsCredentialsHolder, true)], deed := stores snpnTemporarilyGin, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIabListWithGins.watch : Watch noIabListWithGins where read := fun es => onlyAbout [stores snpnTemporarilyGin] (ueSteps (refused [36]) .whole es ++ rejectedAs (refused [36]) [36] es)

/-- #36 (IAB-node operation not authorized): if access for localized services in SNPN is supported and enabled and the SNPN is selected for localized services, the UE stores the SNPN identity in the "temporarily forbidden SNPNs for access for localized services in SNPN" list along with the GINs broadcast by the SNPN, if any, for the selected entry or the selected PLMN subscription. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noIabListLocalizedWithGins : Rule (Step (refused [36])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.is iabNode ∧ x.is snpnMode ∧ x.is localizedServicesEnabled ∧ x.is localizedSnpn ∧ x.concerns [stores snpnTemporarilyLocalizedGin]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, true), (localizedServicesEnabled, true), (localizedSnpn, true)], deed := stores snpnTemporarilyLocalizedGin, done := true }
  broken := { facts := [(over .gpp, true), (iabNode, true), (snpnMode, true), (localizedServicesEnabled, true), (localizedSnpn, true)], deed := stores snpnTemporarilyLocalizedGin, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noIabListLocalizedWithGins.watch : Watch noIabListLocalizedWithGins where read := fun es => onlyAbout [stores snpnTemporarilyLocalizedGin] (ueSteps (refused [36]) .whole es ++ rejectedAs (refused [36]) [36] es)

/-! ## #74 (Temporarily not authorized for this SNPN) -/

/-- #74 (Temporarily not authorized for this SNPN): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, deletes the list of equivalent SNPNs, if available, any 5G-GUTI, last visited registered TAI, TAI list and ngKSI, and resets the registration attempt counter. The same after a SERVICE REJECT, but for the registration attempt counter. The same after a REGISTRATION REJECT. -/
abbrev snpnForNowStatus : Rule (Step (refused [74])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is snpnMode ∧ x.exceptService [resets registrationCounter] ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (snpnMode, true)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(snpnCell, true), (snpnMode, true)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForNowStatus.watch : Watch snpnForNowStatus where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter] (ueSteps (refused [74]) .whole es ++ rejectedAs (refused [74]) [74] es)

/-- #74 (Temporarily not authorized for this SNPN): the UE stores the SNPN identity in the "temporarily forbidden SNPNs" list for the access over which the message came and the selected entry of the "list of subscriber data" or the selected PLMN subscription, unless the SNPN is selected for localized services or the UE is registered for onboarding services in SNPN. After a SERVICE REJECT, 5.6.1.5 names no other list for an SNPN selected for localized services. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev snpnForNowList : Rule (Step (refused [74])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is snpnMode ∧ (x.isNot localizedSnpn ∨ x.is serviceRefused) ∧ x.isNot registeredForOnboarding ∧ x.concerns [stores snpnTemporarilyEntry]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (snpnMode, true), (localizedSnpn, false), (registeredForOnboarding, false)], deed := stores snpnTemporarilyEntry, done := true }
  broken := { facts := [(snpnCell, true), (snpnMode, true), (localizedSnpn, false), (registeredForOnboarding, false)], deed := stores snpnTemporarilyEntry, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForNowList.watch : Watch snpnForNowList where read := fun es => onlyAbout [stores snpnTemporarilyEntry] (ueSteps (refused [74]) .whole es ++ rejectedAs (refused [74]) [74] es)

/-- #74 (Temporarily not authorized for this SNPN): if the SNPN is an SNPN selected for localized services in SNPN, the UE stores the SNPN identity in the "temporarily forbidden SNPNs for access for localized services in SNPN" list for the access over which the message came and the selected entry or the selected PLMN subscription. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev snpnForNowListLocalized : Rule (Step (refused [74])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is snpnMode ∧ x.is localizedSnpn ∧ x.isNot registeredForOnboarding ∧ x.exceptService [] ∧ x.concerns [stores snpnTemporarilyLocalized]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (snpnMode, true), (localizedSnpn, true), (registeredForOnboarding, false)], deed := stores snpnTemporarilyLocalized, done := true }
  broken := { facts := [(snpnCell, true), (snpnMode, true), (localizedSnpn, true), (registeredForOnboarding, false)], deed := stores snpnTemporarilyLocalized, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForNowListLocalized.watch : Watch snpnForNowListLocalized where read := fun es => onlyAbout [stores snpnTemporarilyLocalized] (ueSteps (refused [74]) .whole es ++ rejectedAs (refused [74]) [74] es)

/-- #74 (Temporarily not authorized for this SNPN): if the UE is registered for onboarding services in SNPN, it stores the SNPN identity in the "temporarily forbidden SNPNs for onboarding services in SNPN" list for the access over which the message came. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev snpnForNowListOnboarding : Rule (Step (refused [74])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is snpnMode ∧ x.is registeredForOnboarding ∧ x.concerns [stores snpnTemporarilyOnboarding]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (snpnMode, true), (registeredForOnboarding, true)], deed := stores snpnTemporarilyOnboarding, done := true }
  broken := { facts := [(snpnCell, true), (snpnMode, true), (registeredForOnboarding, true)], deed := stores snpnTemporarilyOnboarding, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForNowListOnboarding.watch : Watch snpnForNowListOnboarding where read := fun es => onlyAbout [stores snpnTemporarilyOnboarding] (ueSteps (refused [74]) .whole es ++ rejectedAs (refused [74]) [74] es)

/-- #74 (Temporarily not authorized for this SNPN): if the UE supports access to an SNPN using credentials from a credentials holder, it stores the SNPN identity in the "temporarily forbidden SNPNs" list along with the GINs broadcast by the SNPN, if any, for the selected entry or the selected PLMN subscription. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev snpnForNowListWithGins : Rule (Step (refused [74])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is snpnMode ∧ x.is supportsCredentialsHolder ∧ x.concerns [stores snpnTemporarilyGin]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (snpnMode, true), (supportsCredentialsHolder, true)], deed := stores snpnTemporarilyGin, done := true }
  broken := { facts := [(snpnCell, true), (snpnMode, true), (supportsCredentialsHolder, true)], deed := stores snpnTemporarilyGin, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForNowListWithGins.watch : Watch snpnForNowListWithGins where read := fun es => onlyAbout [stores snpnTemporarilyGin] (ueSteps (refused [74]) .whole es ++ rejectedAs (refused [74]) [74] es)

/-- #74 (Temporarily not authorized for this SNPN): if access for localized services in SNPN is supported and enabled and the SNPN is selected for localized services, the UE stores the SNPN identity in the "temporarily forbidden SNPNs for access for localized services in SNPN" list along with the GINs broadcast by the SNPN, if any, for the selected entry or the selected PLMN subscription. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev snpnForNowListLocalizedWithGins : Rule (Step (refused [74])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is snpnMode ∧ x.is localizedServicesEnabled ∧ x.is localizedSnpn ∧ x.concerns [stores snpnTemporarilyLocalizedGin]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (snpnMode, true), (localizedServicesEnabled, true), (localizedSnpn, true)], deed := stores snpnTemporarilyLocalizedGin, done := true }
  broken := { facts := [(snpnCell, true), (snpnMode, true), (localizedServicesEnabled, true), (localizedSnpn, true)], deed := stores snpnTemporarilyLocalizedGin, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForNowListLocalizedWithGins.watch : Watch snpnForNowListLocalizedWithGins where read := fun es => onlyAbout [stores snpnTemporarilyLocalizedGin] (ueSteps (refused [74]) .whole es ++ rejectedAs (refused [74]) [74] es)

/-- #74 (Temporarily not authorized for this SNPN): the UE enters 5GMM-DEREGISTERED.PLMN-SEARCH. The same after a SERVICE REJECT. -/
abbrev snpnForNowSearch : Rule (Step (refused [74])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is snpnMode ∧ x.concerns [enters plmnSearch]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (snpnMode, true)], deed := enters plmnSearch, done := true }
  broken := { facts := [(snpnCell, true), (snpnMode, true)], deed := enters plmnSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForNowSearch.watch : Watch snpnForNowSearch where read := fun es => onlyAbout [enters plmnSearch] (ueSteps (refused [74]) .whole es)

/-- #74 (Temporarily not authorized for this SNPN): if the UE is not registered for onboarding services in SNPN, it performs an SNPN selection. The same after a SERVICE REJECT. -/
abbrev snpnForNowSelection : Rule (Step (refused [74])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is snpnMode ∧ x.isNot registeredForOnboarding ∧ x.concerns [performs snpnSelection]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (snpnMode, true), (registeredForOnboarding, false)], deed := performs snpnSelection, done := true }
  broken := { facts := [(snpnCell, true), (snpnMode, true), (registeredForOnboarding, false)], deed := performs snpnSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForNowSelection.watch : Watch snpnForNowSelection where read := fun es => onlyAbout [performs snpnSelection] (ueSteps (refused [74]) .whole es)

/-- #74 (Temporarily not authorized for this SNPN): if the UE is registered for onboarding services in SNPN, it performs an SNPN selection or an SNPN selection for onboarding services. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev snpnForNowSelectionAny : Rule (Step (refused [74])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is snpnMode ∧ x.is registeredForOnboarding ∧ x.concerns [performs snpnSelectionAny]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (snpnMode, true), (registeredForOnboarding, true)], deed := performs snpnSelectionAny, done := true }
  broken := { facts := [(snpnCell, true), (snpnMode, true), (registeredForOnboarding, true)], deed := performs snpnSelectionAny, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForNowSelectionAny.watch : Watch snpnForNowSelectionAny where read := fun es => onlyAbout [performs snpnSelectionAny] (ueSteps (refused [74]) .whole es ++ rejectedAs (refused [74]) [74] es)

/-! ## #75 (Permanently not authorized for this SNPN) -/

/-- #75 (Permanently not authorized for this SNPN): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, deletes the list of equivalent SNPNs, if available, any 5G-GUTI, last visited registered TAI, TAI list and ngKSI, and resets the registration attempt counter. The same after a SERVICE REJECT, but for the registration attempt counter. The same after a REGISTRATION REJECT. -/
abbrev snpnForGoodStatus : Rule (Step (refused [75])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is globallyUniqueSnpn ∧ x.is snpnMode ∧ x.exceptService [resets registrationCounter] ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForGoodStatus.watch : Watch snpnForGoodStatus where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentSnpns, resets registrationCounter] (ueSteps (refused [75]) .whole es ++ rejectedAs (refused [75]) [75] es)

/-- #75 (Permanently not authorized for this SNPN): the UE stores the SNPN identity in the "permanently forbidden SNPNs" list for the access over which the message came and the selected entry of the "list of subscriber data" or the selected PLMN subscription, unless the SNPN is selected for localized services or the UE is registered for onboarding services in SNPN. After a SERVICE REJECT, 5.6.1.5 names no other list for an SNPN selected for localized services. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev snpnForGoodList : Rule (Step (refused [75])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is globallyUniqueSnpn ∧ x.is snpnMode ∧ (x.isNot localizedSnpn ∨ x.is serviceRefused) ∧ x.isNot registeredForOnboarding ∧ x.concerns [stores snpnPermanently]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true), (localizedSnpn, false), (registeredForOnboarding, false)], deed := stores snpnPermanently, done := true }
  broken := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true), (localizedSnpn, false), (registeredForOnboarding, false)], deed := stores snpnPermanently, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForGoodList.watch : Watch snpnForGoodList where read := fun es => onlyAbout [stores snpnPermanently] (ueSteps (refused [75]) .whole es ++ rejectedAs (refused [75]) [75] es)

/-- #75 (Permanently not authorized for this SNPN): if the SNPN is an SNPN selected for localized services in SNPN, the UE stores the SNPN identity in the "permanently forbidden SNPNs for access for localized services in SNPN" list for the access over which the message came and the selected entry or the selected PLMN subscription. This is not asked after a SERVICE REJECT. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev snpnForGoodListLocalized : Rule (Step (refused [75])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is globallyUniqueSnpn ∧ x.is snpnMode ∧ x.is localizedSnpn ∧ x.isNot registeredForOnboarding ∧ x.exceptService [] ∧ x.concerns [stores snpnPermanentlyLocalized]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true), (localizedSnpn, true), (registeredForOnboarding, false)], deed := stores snpnPermanentlyLocalized, done := true }
  broken := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true), (localizedSnpn, true), (registeredForOnboarding, false)], deed := stores snpnPermanentlyLocalized, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForGoodListLocalized.watch : Watch snpnForGoodListLocalized where read := fun es => onlyAbout [stores snpnPermanentlyLocalized] (ueSteps (refused [75]) .whole es ++ rejectedAs (refused [75]) [75] es)

/-- #75 (Permanently not authorized for this SNPN): if the UE is registered for onboarding services in SNPN, it stores the SNPN identity in the "permanently forbidden SNPNs for onboarding services in SNPN" list for the access over which the message came. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev snpnForGoodListOnboarding : Rule (Step (refused [75])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is globallyUniqueSnpn ∧ x.is snpnMode ∧ x.is registeredForOnboarding ∧ x.concerns [stores snpnPermanentlyOnboarding]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true), (registeredForOnboarding, true)], deed := stores snpnPermanentlyOnboarding, done := true }
  broken := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true), (registeredForOnboarding, true)], deed := stores snpnPermanentlyOnboarding, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForGoodListOnboarding.watch : Watch snpnForGoodListOnboarding where read := fun es => onlyAbout [stores snpnPermanentlyOnboarding] (ueSteps (refused [75]) .whole es ++ rejectedAs (refused [75]) [75] es)

/-- #75 (Permanently not authorized for this SNPN): if the UE supports access to an SNPN using credentials from a credentials holder, it stores the SNPN identity in the "permanently forbidden SNPNs" list along with the GINs broadcast by the SNPN, if any, for the selected entry or the selected PLMN subscription. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev snpnForGoodListWithGins : Rule (Step (refused [75])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is globallyUniqueSnpn ∧ x.is snpnMode ∧ x.is supportsCredentialsHolder ∧ x.concerns [stores snpnPermanentlyGin]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true), (supportsCredentialsHolder, true)], deed := stores snpnPermanentlyGin, done := true }
  broken := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true), (supportsCredentialsHolder, true)], deed := stores snpnPermanentlyGin, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForGoodListWithGins.watch : Watch snpnForGoodListWithGins where read := fun es => onlyAbout [stores snpnPermanentlyGin] (ueSteps (refused [75]) .whole es ++ rejectedAs (refused [75]) [75] es)

/-- #75 (Permanently not authorized for this SNPN): if access for localized services in SNPN is supported and enabled and the SNPN is selected for localized services, the UE stores the SNPN identity in the "permanently forbidden SNPNs for access for localized services in SNPN" list along with the GINs broadcast by the SNPN, if any, for the selected entry or the selected PLMN subscription. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev snpnForGoodListLocalizedWithGins : Rule (Step (refused [75])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is globallyUniqueSnpn ∧ x.is snpnMode ∧ x.is localizedServicesEnabled ∧ x.is localizedSnpn ∧ x.concerns [stores snpnPermanentlyLocalizedGin]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true), (localizedServicesEnabled, true), (localizedSnpn, true)], deed := stores snpnPermanentlyLocalizedGin, done := true }
  broken := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true), (localizedServicesEnabled, true), (localizedSnpn, true)], deed := stores snpnPermanentlyLocalizedGin, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForGoodListLocalizedWithGins.watch : Watch snpnForGoodListLocalizedWithGins where read := fun es => onlyAbout [stores snpnPermanentlyLocalizedGin] (ueSteps (refused [75]) .whole es ++ rejectedAs (refused [75]) [75] es)

/-- #75 (Permanently not authorized for this SNPN): the UE enters 5GMM-DEREGISTERED.PLMN-SEARCH. The same after a SERVICE REJECT. -/
abbrev snpnForGoodSearch : Rule (Step (refused [75])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is globallyUniqueSnpn ∧ x.is snpnMode ∧ x.concerns [enters plmnSearch]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true)], deed := enters plmnSearch, done := true }
  broken := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true)], deed := enters plmnSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForGoodSearch.watch : Watch snpnForGoodSearch where read := fun es => onlyAbout [enters plmnSearch] (ueSteps (refused [75]) .whole es)

/-- #75 (Permanently not authorized for this SNPN): if the UE is not registered for onboarding services in SNPN, it performs an SNPN selection. The same after a SERVICE REJECT. -/
abbrev snpnForGoodSelection : Rule (Step (refused [75])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is globallyUniqueSnpn ∧ x.is snpnMode ∧ x.isNot registeredForOnboarding ∧ x.concerns [performs snpnSelection]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true), (registeredForOnboarding, false)], deed := performs snpnSelection, done := true }
  broken := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true), (registeredForOnboarding, false)], deed := performs snpnSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForGoodSelection.watch : Watch snpnForGoodSelection where read := fun es => onlyAbout [performs snpnSelection] (ueSteps (refused [75]) .whole es)

/-- #75 (Permanently not authorized for this SNPN): if the UE is registered for onboarding services in SNPN, it performs an SNPN selection or an SNPN selection for onboarding services. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev snpnForGoodSelectionAny : Rule (Step (refused [75])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnCell ∧ x.is globallyUniqueSnpn ∧ x.is snpnMode ∧ x.is registeredForOnboarding ∧ x.concerns [performs snpnSelectionAny]
  demands x := x.done = true
  respected := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true), (registeredForOnboarding, true)], deed := performs snpnSelectionAny, done := true }
  broken := { facts := [(snpnCell, true), (globallyUniqueSnpn, true), (snpnMode, true), (registeredForOnboarding, true)], deed := performs snpnSelectionAny, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnForGoodSelectionAny.watch : Watch snpnForGoodSelectionAny where read := fun es => onlyAbout [performs snpnSelectionAny] (ueSteps (refused [75]) .whole es ++ rejectedAs (refused [75]) [75] es)

/-! ## #93 (Onboarding services terminated) -/

/-- #93 (Onboarding services terminated): if the UE is not operating in SNPN access operation mode, it enters 5GMM-DEREGISTERED.PLMN-SEARCH and performs a PLMN selection. -/
abbrev onboardingEndsPlmn : Rule (Step (refused [93])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.isNot registeredForOnboarding ∧ x.is snpnCell ∧ x.is snpnMode) ∧ x.isNot snpnMode ∧ x.concerns [enters plmnSearch, performs plmnSelection]
  demands x := x.done = true
  respected := { facts := [(snpnMode, false)], deed := enters plmnSearch, done := true }
  broken := { facts := [(snpnMode, false)], deed := enters plmnSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingEndsPlmn.watch : Watch onboardingEndsPlmn where read := fun es => onlyAbout [enters plmnSearch, performs plmnSelection] (ueSteps (refused [93]) .whole es)

/-- #93 (Onboarding services terminated): if the UE is operating in SNPN access operation mode, it enters 5GMM-DEREGISTERED.PLMN-SEARCH and performs an SNPN selection. -/
abbrev onboardingEndsSnpn : Rule (Step (refused [93])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ¬ (x.isNot registeredForOnboarding ∧ x.is snpnCell ∧ x.is snpnMode) ∧ x.is snpnMode ∧ x.concerns [enters plmnSearch, performs snpnSelection]
  demands x := x.done = true
  respected := { facts := [(snpnMode, true), (registeredForOnboarding, true)], deed := enters plmnSearch, done := true }
  broken := { facts := [(snpnMode, true), (registeredForOnboarding, true)], deed := enters plmnSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingEndsSnpn.watch : Watch onboardingEndsSnpn where read := fun es => onlyAbout [enters plmnSearch, performs snpnSelection] (ueSteps (refused [93]) .whole es)

end FiveG.Nas
