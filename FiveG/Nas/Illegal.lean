import FiveG.Nas.Registration.Rejection
import FiveG.Nas.Reading

/-! What the UE does with "re-registration not required" and 5GMM causes #3, #6, #7 (24.501 5.5.2.3.2). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## An invalidity ends -/

/-- Until switching off, the UICC containing the USIM is removed or T3245 expires, the UE considers the USIM as invalid for 5GS services. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT that made it invalid. -/
abbrev usimInvalidFor5gs : Rule Revalidation where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.item = usimFor5gs
  demands x := ∃ e ∈ [isOff, uiccRemoved, expires t3245], e ∈ x.since
  respected := ⟨usimFor5gs, [isOff]⟩
  broken := ⟨usimFor5gs, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimInvalidFor5gs.watch : Watch usimInvalidFor5gs where read := revalidations

/-- The UE considers the USIM as invalid for non-EPS services until switching off, the UICC containing the USIM is removed or T3245 expires. The same after a SERVICE REJECT. The same after an AUTHENTICATION REJECT that is integrity protected, or with T3245 in use. The same after a REGISTRATION REJECT that made it invalid. -/
abbrev usimInvalidForNonEps : Rule Revalidation where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.3.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.item = usimForNonEps
  demands x := ∃ e ∈ [isOff, uiccRemoved, expires t3245], e ∈ x.since
  respected := ⟨usimForNonEps, [isOff]⟩
  broken := ⟨usimForNonEps, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimInvalidForNonEps.watch : Watch usimInvalidForNonEps where read := revalidations

/-- Until switching off, the UICC containing the USIM is removed or T3245 expires, the UE considers the USIM as invalid for the current SNPN. The same after a SERVICE REJECT. The same after an AUTHENTICATION REJECT that is integrity protected, or with T3245 in use. The same after a REGISTRATION REJECT that made it invalid. -/
abbrev usimInvalidForSnpn : Rule Revalidation where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.3.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.item = usimForSnpn
  demands x := ∃ e ∈ [isOff, uiccRemoved, expires t3245], e ∈ x.since
  respected := ⟨usimForSnpn, [isOff]⟩
  broken := ⟨usimForSnpn, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimInvalidForSnpn.watch : Watch usimInvalidForSnpn where read := revalidations

/-- The UE considers the selected entry of the "list of subscriber data" as invalid until it is switched off, the entry is updated or T3245 expires. The same after a SERVICE REJECT. The same after an AUTHENTICATION REJECT that is integrity protected, or with T3245 in use. The same after a REGISTRATION REJECT that made it invalid. -/
abbrev entryInvalid : Rule Revalidation where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.3.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.item = subscriberEntry
  demands x := ∃ e ∈ [isOff, subscriberDataUpdated, expires t3245], e ∈ x.since
  respected := ⟨subscriberEntry, [isOff]⟩
  broken := ⟨subscriberEntry, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entryInvalid.watch : Watch entryInvalid where read := revalidations

/-- The UE considers the selected entry of the "list of subscriber data" as invalid for 3GPP access until it is switched off, the entry is updated or T3245 expires. The same after a SERVICE REJECT. The same after an AUTHENTICATION REJECT that is integrity protected, or with T3245 in use. The same after a REGISTRATION REJECT that made it invalid. -/
abbrev entryInvalidFor3gpp : Rule Revalidation where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.4.1.3.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.item = subscriberEntryFor3gpp
  demands x := ∃ e ∈ [isOff, subscriberDataUpdated, expires t3245], e ∈ x.since
  respected := ⟨subscriberEntryFor3gpp, [isOff]⟩
  broken := ⟨subscriberEntryFor3gpp, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def entryInvalidFor3gpp.watch : Watch entryInvalidFor3gpp where read := revalidations

/-! ## #3 (Illegal UE), #6 (Illegal ME) -/

/-- #3 (Illegal UE), #6 (Illegal ME): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, and deletes any 5G-GUTI, last visited registered TAI, TAI list and ngKSI. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev illegalStatus : Rule (Step (refused [3, 6])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi]
  demands x := x.done = true
  respected := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def illegalStatus.watch : Watch illegalStatus where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi] (ueSteps (refused [3, 6]) .whole es ++ rejectedAs (refused [3, 6]) [3, 6] es)

/-- #3 (Illegal UE), #6 (Illegal ME): in case of PLMN, the UE considers the USIM as invalid for 5GS services. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev illegalUsim : Rule (Step (refused [3, 6])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot snpnMode ∧ x.concerns [invalidates usimFor5gs]
  demands x := x.done = true
  respected := { facts := [(snpnMode, false)], deed := invalidates usimFor5gs, done := true }
  broken := { facts := [(snpnMode, false)], deed := invalidates usimFor5gs, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def illegalUsim.watch : Watch illegalUsim where read := fun es => onlyAbout [invalidates usimFor5gs] (ueSteps (refused [3, 6]) .whole es ++ rejectedAs (refused [3, 6]) [3, 6] es)

/-- #3 (Illegal UE), #6 (Illegal ME): for an SNPN, a UE that is not registered for onboarding services in SNPN and supports neither access to an SNPN using credentials from a credentials holder nor equivalent SNPNs considers the selected entry of the "list of subscriber data" as invalid. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev illegalEntry : Rule (Step (refused [3, 6])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnMode ∧ x.isNot registeredForOnboarding ∧ x.isNot supportsCredentialsHolder ∧ x.isNot supportsEquivalentSnpns ∧ x.concerns [invalidates subscriberEntry]
  demands x := x.done = true
  respected := { facts := [(snpnMode, true), (registeredForOnboarding, false), (supportsCredentialsHolder, false), (supportsEquivalentSnpns, false)], deed := invalidates subscriberEntry, done := true }
  broken := { facts := [(snpnMode, true), (registeredForOnboarding, false), (supportsCredentialsHolder, false), (supportsEquivalentSnpns, false)], deed := invalidates subscriberEntry, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def illegalEntry.watch : Watch illegalEntry where read := fun es => onlyAbout [invalidates subscriberEntry] (ueSteps (refused [3, 6]) .whole es ++ rejectedAs (refused [3, 6]) [3, 6] es)

/-- #3 (Illegal UE), #6 (Illegal ME): for an SNPN, a UE that supports access to an SNPN using credentials from a credentials holder, equivalent SNPNs, or both considers the selected entry of the "list of subscriber data" as invalid for 3GPP access. The same after a SERVICE REJECT, if the UE is not registered for onboarding services in SNPN. The same after a REGISTRATION REJECT, if the UE is not registering for onboarding services in SNPN. -/
abbrev illegalEntryFor3gpp : Rule (Step (refused [3, 6])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnMode ∧ (x.is supportsCredentialsHolder ∨ x.is supportsEquivalentSnpns) ∧ (¬ x.is serviceRefused ∧ ¬ x.is registrationRefused ∨ x.isNot registeredForOnboarding) ∧ x.concerns [invalidates subscriberEntryFor3gpp]
  demands x := x.done = true
  respected := { facts := [(snpnMode, true), (supportsCredentialsHolder, true)], deed := invalidates subscriberEntryFor3gpp, done := true }
  broken := { facts := [(snpnMode, true), (supportsCredentialsHolder, true)], deed := invalidates subscriberEntryFor3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def illegalEntryFor3gpp.watch : Watch illegalEntryFor3gpp where read := fun es => onlyAbout [invalidates subscriberEntryFor3gpp] (ueSteps (refused [3, 6]) .whole es ++ rejectedAs (refused [3, 6]) [3, 6] es)

/-- #3 (Illegal UE), #6 (Illegal ME): in case of SNPN, if EAP-AKA' or 5G AKA based primary authentication was performed in the current SNPN, the UE considers the USIM as invalid for the current SNPN. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev illegalUsimInSnpn : Rule (Step (refused [3, 6])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnMode ∧ x.is akaInSnpn ∧ x.concerns [invalidates usimForSnpn]
  demands x := x.done = true
  respected := { facts := [(snpnMode, true), (akaInSnpn, true)], deed := invalidates usimForSnpn, done := true }
  broken := { facts := [(snpnMode, true), (akaInSnpn, true)], deed := invalidates usimForSnpn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def illegalUsimInSnpn.watch : Watch illegalUsimInSnpn where read := fun es => onlyAbout [invalidates usimForSnpn] (ueSteps (refused [3, 6]) .whole es ++ rejectedAs (refused [3, 6]) [3, 6] es)

/-- #3 (Illegal UE), #6 (Illegal ME): if the UE is not registered for onboarding services in SNPN, it deletes the list of equivalent PLMNs, if any. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev illegalPlmns : Rule (Step (refused [3, 6])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot registeredForOnboarding ∧ x.isNot snpnMode ∧ x.concerns [deletes equivalentPlmns]
  demands x := x.done = true
  respected := { facts := [(registeredForOnboarding, false), (snpnMode, false)], deed := deletes equivalentPlmns, done := true }
  broken := { facts := [(registeredForOnboarding, false), (snpnMode, false)], deed := deletes equivalentPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def illegalPlmns.watch : Watch illegalPlmns where read := fun es => onlyAbout [deletes equivalentPlmns] (ueSteps (refused [3, 6]) .whole es ++ rejectedAs (refused [3, 6]) [3, 6] es)

/-- #3 (Illegal UE), #6 (Illegal ME): if the UE is not registered for onboarding services in SNPN, it deletes the list of equivalent SNPNs, if any. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev illegalSnpns : Rule (Step (refused [3, 6])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot registeredForOnboarding ∧ x.is snpnMode ∧ x.concerns [deletes equivalentSnpns]
  demands x := x.done = true
  respected := { facts := [(registeredForOnboarding, false), (snpnMode, true)], deed := deletes equivalentSnpns, done := true }
  broken := { facts := [(registeredForOnboarding, false), (snpnMode, true)], deed := deletes equivalentSnpns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def illegalSnpns.watch : Watch illegalSnpns where read := fun es => onlyAbout [deletes equivalentSnpns] (ueSteps (refused [3, 6]) .whole es ++ rejectedAs (refused [3, 6]) [3, 6] es)

/-- #3 (Illegal UE), #6 (Illegal ME): if the UE is not registered for onboarding services in SNPN, it enters 5GMM-DEREGISTERED.NO-SUPI. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev illegalNoSupi : Rule (Step (refused [3, 6])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot registeredForOnboarding ∧ x.concerns [enters noSupi]
  demands x := x.done = true
  respected := { facts := [(registeredForOnboarding, false)], deed := enters noSupi, done := true }
  broken := { facts := [(registeredForOnboarding, false)], deed := enters noSupi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def illegalNoSupi.watch : Watch illegalNoSupi where read := fun es => onlyAbout [enters noSupi] (ueSteps (refused [3, 6]) .whole es ++ rejectedAs (refused [3, 6]) [3, 6] es)

/-- #3 (Illegal UE), #6 (Illegal ME): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it handles these EMM parameters, not the last visited registered TAI, as 24.301 says for a DETACH REQUEST with the EMM cause of the same value and "re-attach not required". This is not asked after a SERVICE REJECT. -/
abbrev illegalEmm : Rule (Step (refused [3, 6])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.exceptService [] ∧ x.concerns [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsTaiList, asDetachRequest eKsi]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def illegalEmm.watch : Watch illegalEmm where read := fun es => onlyAbout [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsTaiList, asDetachRequest eKsi] (ueSteps (refused [3, 6]) .whole es)

/-- #3 (Illegal UE), #6 (Illegal ME): in this case, the UE considers the USIM as invalid also for non-EPS services. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, the access being the one over which it came. -/
abbrev illegalNonEps : Rule (Step (refused [3, 6])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.concerns [invalidates usimForNonEps]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := invalidates usimForNonEps, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := invalidates usimForNonEps, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def illegalNonEps.watch : Watch illegalNonEps where read := fun es => onlyAbout [invalidates usimForNonEps] (ueSteps (refused [3, 6]) .whole es ++ rejectedAs (refused [3, 6]) [3, 6] es)

/-- #3 (Illegal UE), #6 (Illegal ME): if the UE is registered for onboarding services in SNPN, it resets the registration attempt counter, stores the SNPN identity in the "permanently forbidden SNPNs for onboarding services in SNPN" list, enters 5GMM-DEREGISTERED.PLMN-SEARCH and performs an SNPN selection or an SNPN selection for onboarding services. The same after a SERVICE REJECT, but for the registration attempt counter. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev illegalOnboarding : Rule (Step (refused [3, 6])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is registeredForOnboarding ∧ x.exceptService [resets registrationCounter] ∧ x.concerns [resets registrationCounter, stores snpnPermanentlyOnboarding, enters plmnSearch, performs snpnSelectionAny]
  demands x := x.done = true
  respected := { facts := [(registeredForOnboarding, true)], deed := resets registrationCounter, done := true }
  broken := { facts := [(registeredForOnboarding, true)], deed := resets registrationCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def illegalOnboarding.watch : Watch illegalOnboarding where read := fun es => onlyAbout [resets registrationCounter, stores snpnPermanentlyOnboarding, enters plmnSearch, performs snpnSelectionAny] (ueSteps (refused [3, 6]) .whole es ++ rejectedAs (refused [3, 6]) [3, 6] es)

/-- #3 (Illegal UE), #6 (Illegal ME): if the UE also supports the registration procedure over the other access, it in addition handles the 5GMM parameters and state for this access likewise. The same after a SERVICE REJECT, if it was successfully integrity checked. The same after a REGISTRATION REJECT, if it was successfully integrity checked. -/
abbrev illegalOtherAccess : Rule (Step (refused [3, 6])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is supportsOtherAccess ∧ x.checkedIfReject ∧ x.concerns [performs otherAccessLikewise]
  demands x := x.done = true
  respected := { facts := [(supportsOtherAccess, true)], deed := performs otherAccessLikewise, done := true }
  broken := { facts := [(supportsOtherAccess, true)], deed := performs otherAccessLikewise, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def illegalOtherAccess.watch : Watch illegalOtherAccess where read := fun es => onlyAbout [performs otherAccessLikewise] (ueSteps (refused [3, 6]) .whole es ++ rejectedAs (refused [3, 6]) [3, 6] es)

/-! ## #7 (5GS services not allowed) -/

/-- #7 (5GS services not allowed): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED and stores it, and deletes any 5G-GUTI, last visited registered TAI, TAI list and ngKSI. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noServicesStatus : Rule (Step (refused [7])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi]
  demands x := x.done = true
  respected := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServicesStatus.watch : Watch noServicesStatus where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi] (ueSteps (refused [7]) .whole es ++ rejectedAs (refused [7]) [7] es)

/-- #7 (5GS services not allowed): in case of PLMN, the UE considers the USIM as invalid for 5GS services. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noServicesUsim : Rule (Step (refused [7])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot snpnMode ∧ x.concerns [invalidates usimFor5gs]
  demands x := x.done = true
  respected := { facts := [(snpnMode, false)], deed := invalidates usimFor5gs, done := true }
  broken := { facts := [(snpnMode, false)], deed := invalidates usimFor5gs, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServicesUsim.watch : Watch noServicesUsim where read := fun es => onlyAbout [invalidates usimFor5gs] (ueSteps (refused [7]) .whole es ++ rejectedAs (refused [7]) [7] es)

/-- #7 (5GS services not allowed): for an SNPN, a UE that is not registered for onboarding services in SNPN and supports neither access to an SNPN using credentials from a credentials holder nor equivalent SNPNs considers the selected entry of the "list of subscriber data" as invalid. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev noServicesEntry : Rule (Step (refused [7])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnMode ∧ x.isNot registeredForOnboarding ∧ x.isNot supportsCredentialsHolder ∧ x.isNot supportsEquivalentSnpns ∧ x.concerns [invalidates subscriberEntry]
  demands x := x.done = true
  respected := { facts := [(snpnMode, true), (registeredForOnboarding, false), (supportsCredentialsHolder, false), (supportsEquivalentSnpns, false)], deed := invalidates subscriberEntry, done := true }
  broken := { facts := [(snpnMode, true), (registeredForOnboarding, false), (supportsCredentialsHolder, false), (supportsEquivalentSnpns, false)], deed := invalidates subscriberEntry, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServicesEntry.watch : Watch noServicesEntry where read := fun es => onlyAbout [invalidates subscriberEntry] (ueSteps (refused [7]) .whole es ++ rejectedAs (refused [7]) [7] es)

/-- #7 (5GS services not allowed): for an SNPN, a UE that is not registered for onboarding services in SNPN and supports access to an SNPN using credentials from a credentials holder, equivalent SNPNs, or both considers the selected entry of the "list of subscriber data" as invalid for 3GPP access. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev noServicesEntryFor3gpp : Rule (Step (refused [7])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnMode ∧ x.isNot registeredForOnboarding ∧ (x.is supportsCredentialsHolder ∨ x.is supportsEquivalentSnpns) ∧ x.concerns [invalidates subscriberEntryFor3gpp]
  demands x := x.done = true
  respected := { facts := [(snpnMode, true), (registeredForOnboarding, false), (supportsCredentialsHolder, true)], deed := invalidates subscriberEntryFor3gpp, done := true }
  broken := { facts := [(snpnMode, true), (registeredForOnboarding, false), (supportsCredentialsHolder, true)], deed := invalidates subscriberEntryFor3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServicesEntryFor3gpp.watch : Watch noServicesEntryFor3gpp where read := fun es => onlyAbout [invalidates subscriberEntryFor3gpp] (ueSteps (refused [7]) .whole es ++ rejectedAs (refused [7]) [7] es)

/-- #7 (5GS services not allowed): in case of SNPN, if EAP-AKA' or 5G AKA based primary authentication was performed in the current SNPN, the UE considers the USIM as invalid for the current SNPN. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT. -/
abbrev noServicesUsimInSnpn : Rule (Step (refused [7])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is snpnMode ∧ x.is akaInSnpn ∧ x.concerns [invalidates usimForSnpn]
  demands x := x.done = true
  respected := { facts := [(snpnMode, true), (akaInSnpn, true)], deed := invalidates usimForSnpn, done := true }
  broken := { facts := [(snpnMode, true), (akaInSnpn, true)], deed := invalidates usimForSnpn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServicesUsimInSnpn.watch : Watch noServicesUsimInSnpn where read := fun es => onlyAbout [invalidates usimForSnpn] (ueSteps (refused [7]) .whole es ++ rejectedAs (refused [7]) [7] es)

/-- #7 (5GS services not allowed): if the UE is not registered for onboarding services in SNPN, it enters 5GMM-DEREGISTERED.NO-SUPI. The same after a SERVICE REJECT. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev noServicesNoSupi : Rule (Step (refused [7])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot registeredForOnboarding ∧ x.concerns [enters noSupi]
  demands x := x.done = true
  respected := { facts := [(registeredForOnboarding, false)], deed := enters noSupi, done := true }
  broken := { facts := [(registeredForOnboarding, false)], deed := enters noSupi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServicesNoSupi.watch : Watch noServicesNoSupi where read := fun es => onlyAbout [enters noSupi] (ueSteps (refused [7]) .whole es ++ rejectedAs (refused [7]) [7] es)

/-- #7 (5GS services not allowed): if the request is for 3GPP access only or for both and the UE is in single-registration mode, it handles the EMM parameters as 24.301 says for a DETACH REQUEST with the EMM cause of the same value and "re-attach not required". This is not asked after a SERVICE REJECT. -/
abbrev noServicesEmm : Rule (Step (refused [7])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.exceptService [] ∧ x.concerns [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := asDetachRequest emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServicesEmm.watch : Watch noServicesEmm where read := fun es => onlyAbout [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi] (ueSteps (refused [7]) .whole es)

/-- #7 (5GS services not allowed): if the UE is registered for onboarding services in SNPN, it resets the registration attempt counter, stores the SNPN identity in the "permanently forbidden SNPNs for onboarding services in SNPN" list, enters 5GMM-DEREGISTERED.PLMN-SEARCH and performs an SNPN selection or an SNPN selection for onboarding services. The same after a SERVICE REJECT, but for the registration attempt counter. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev noServicesOnboarding : Rule (Step (refused [7])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is registeredForOnboarding ∧ x.exceptService [resets registrationCounter] ∧ x.concerns [resets registrationCounter, stores snpnPermanentlyOnboarding, enters plmnSearch, performs snpnSelectionAny]
  demands x := x.done = true
  respected := { facts := [(registeredForOnboarding, true)], deed := resets registrationCounter, done := true }
  broken := { facts := [(registeredForOnboarding, true)], deed := resets registrationCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServicesOnboarding.watch : Watch noServicesOnboarding where read := fun es => onlyAbout [resets registrationCounter, stores snpnPermanentlyOnboarding, enters plmnSearch, performs snpnSelectionAny] (ueSteps (refused [7]) .whole es ++ rejectedAs (refused [7]) [7] es)

/-- #7 (5GS services not allowed): if the UE also supports the registration procedure over the other access, it in addition handles the 5GMM parameters and state for this access likewise. The same after a SERVICE REJECT, if it was successfully integrity checked. The same after a REGISTRATION REJECT, if it was successfully integrity checked. -/
abbrev noServicesOtherAccess : Rule (Step (refused [7])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is supportsOtherAccess ∧ x.checkedIfReject ∧ x.concerns [performs otherAccessLikewise]
  demands x := x.done = true
  respected := { facts := [(supportsOtherAccess, true)], deed := performs otherAccessLikewise, done := true }
  broken := { facts := [(supportsOtherAccess, true)], deed := performs otherAccessLikewise, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noServicesOtherAccess.watch : Watch noServicesOtherAccess where read := fun es => onlyAbout [performs otherAccessLikewise] (ueSteps (refused [7]) .whole es ++ rejectedAs (refused [7]) [7] es)

end FiveG.Nas
