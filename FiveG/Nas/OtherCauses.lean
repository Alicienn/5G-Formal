import FiveG.Nas.Reading

/-! What the UE does with "re-registration not required" and any 5GMM cause: when it leaves the EMM parameters alone, and the abnormal case (24.501 5.5.2.3.2, 5.5.2.3.4 b). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-! ## Without single-registration mode -/

/-- A UE that is not in single-registration mode, or that gets over non-3GPP access a request for non-3GPP access only, does not handle EMM parameters because of the DEREGISTRATION REQUEST. -/
abbrev leavesEpsAlone : Rule (Step (refused [])) where
  sources := [⟨"24.501", "5.5.2.3.2"⟩, ⟨"24.501", "5.5.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isNot singleRegistration ∨ (x.isNot (requestFor .gpp) ∧ x.isNot (over .gpp))) ∧ x.concerns [asDetachRequest emmState, asDetachRequest epsStatus, asDetachRequest guti4g, asDetachRequest epsLastTai, asDetachRequest epsTaiList, asDetachRequest eKsi, asDetachRequest attachCounter, setsEpsStatus epsNotUpdated, setsEpsStatus epsRoamingNotAllowed, resets attachCounter]
  demands x := x.done = false
  respected := { facts := [(singleRegistration, false)], deed := asDetachRequest emmState, done := false }
  broken := { facts := [(singleRegistration, false)], deed := asDetachRequest emmState, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesEpsAlone.watch : Watch leavesEpsAlone where read := ueSteps (refused [])

/-! ## The abnormal case -/

/-- No 5GMM cause IE, another 5GMM cause than those treated, or one considered as an abnormal case, with "re-registration not required": the UE deletes TAI list and last visited registered TAI, sets the 5GS update status to 5U2 NOT UPDATED and starts T3502. -/
abbrev abnormalStatus : Rule (Step (refused [])) where
  sources := [⟨"24.501", "5.5.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.abnormal ∧ x.concerns [deletes taiList, deletes lastTai, setsUpdateStatus notUpdated, starts t3502]
  demands x := x.done = true
  respected := { facts := [], deed := deletes taiList, done := true }
  broken := { facts := [], deed := deletes taiList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abnormalStatus.watch : Watch abnormalStatus where read := ueSteps (refused [])

/-- No 5GMM cause IE, another 5GMM cause than those treated, or one considered as an abnormal case, with "re-registration not required": the UE deletes the list of equivalent PLMNs, if any. -/
abbrev abnormalPlmns : Rule (Step (refused [])) where
  sources := [⟨"24.501", "5.5.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.abnormal ∧ x.isNot snpnMode ∧ x.concerns [deletes equivalentPlmns]
  demands x := x.done = true
  respected := { facts := [(snpnMode, false)], deed := deletes equivalentPlmns, done := true }
  broken := { facts := [(snpnMode, false)], deed := deletes equivalentPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abnormalPlmns.watch : Watch abnormalPlmns where read := ueSteps (refused [])

/-- No 5GMM cause IE, another 5GMM cause than those treated, or one considered as an abnormal case, with "re-registration not required": the UE deletes the list of equivalent SNPNs, if any. -/
abbrev abnormalSnpns : Rule (Step (refused [])) where
  sources := [⟨"24.501", "5.5.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.abnormal ∧ x.is snpnMode ∧ x.concerns [deletes equivalentSnpns]
  demands x := x.done = true
  respected := { facts := [(snpnMode, true)], deed := deletes equivalentSnpns, done := true }
  broken := { facts := [(snpnMode, true)], deed := deletes equivalentSnpns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abnormalSnpns.watch : Watch abnormalSnpns where read := ueSteps (refused [])

/-- No 5GMM cause IE, another 5GMM cause than those treated, or one considered as an abnormal case, with "re-registration not required": if the UE is not registering or has not registered to the same PLMN over both accesses, it additionally deletes 5G-GUTI and ngKSI. -/
abbrev abnormalForgetsIds : Rule (Step (refused [])) where
  sources := [⟨"24.501", "5.5.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.abnormal ∧ x.isNot samePlmnOnBoth ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, false)], deed := deletes guti5g, done := true }
  broken := { facts := [(samePlmnOnBoth, false)], deed := deletes guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abnormalForgetsIds.watch : Watch abnormalForgetsIds where read := ueSteps (refused [])

/-- No 5GMM cause IE, another 5GMM cause than those treated, or one considered as an abnormal case, with "re-registration not required": if the UE is registering or has registered to the same PLMN over both accesses, it does not delete 5G-GUTI and ngKSI. -/
abbrev abnormalKeepsIds : Rule (Step (refused [])) where
  sources := [⟨"24.501", "5.5.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.abnormal ∧ x.is samePlmnOnBoth ∧ x.concerns [deletes guti5g, deletes ngKsi]
  demands x := x.done = false
  respected := { facts := [(samePlmnOnBoth, true)], deed := deletes guti5g, done := false }
  broken := { facts := [(samePlmnOnBoth, true)], deed := deletes guti5g, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abnormalKeepsIds.watch : Watch abnormalKeepsIds where read := ueSteps (refused [])

/-- No 5GMM cause IE, another 5GMM cause than those treated, or one considered as an abnormal case, with "re-registration not required": a UE not supporting S1 mode may enter 5GMM-DEREGISTERED.PLMN-SEARCH in order to perform a PLMN selection or SNPN selection. -/
abbrev abnormalMaySearch : Rule (Step (refused [])) where
  sources := [⟨"24.501", "5.5.2.3.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.abnormal ∧ x.isNot supportsS1 ∧ x.concerns [enters plmnSearch, performs plmnOrSnpnSelection]
  demands x := x.done = true
  respected := { facts := [(supportsS1, false)], deed := enters plmnSearch, done := true }
  broken := { facts := [(supportsS1, false)], deed := enters plmnSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abnormalMaySearch.watch : Watch abnormalMaySearch where read := ueSteps (refused [])

/-- No 5GMM cause IE, another 5GMM cause than those treated, or one considered as an abnormal case, with "re-registration not required": a UE supporting S1 mode, unless it is in single-registration mode and the request is for 3GPP access only or for both, enters 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION. -/
abbrev abnormalAttempts : Rule (Step (refused [])) where
  sources := [⟨"24.501", "5.5.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.abnormal ∧ x.is supportsS1 ∧ (x.isNot singleRegistration ∨ x.isNot (requestFor .gpp)) ∧ x.done = true ∧ x.deed.verb = (enters "").verb ∧ x.deed.value ≠ deregistered
  demands x := x.deed.value ∈ [attemptingRegistration]
  respected := { facts := [(supportsS1, true), (singleRegistration, false)], deed := enters attemptingRegistration, done := true }
  broken := { facts := [(supportsS1, true), (singleRegistration, false)], deed := enters plmnSearch, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abnormalAttempts.watch : Watch abnormalAttempts where read := ueSteps (refused [])

/-- No 5GMM cause IE, another 5GMM cause than those treated, or one considered as an abnormal case, with "re-registration not required": a UE not supporting S1 mode enters 5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION if it does not enter 5GMM-DEREGISTERED.PLMN-SEARCH. -/
abbrev abnormalAttemptsOrSearches : Rule (Step (refused [])) where
  sources := [⟨"24.501", "5.5.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.abnormal ∧ x.isNot supportsS1 ∧ x.done = true ∧ x.deed.verb = (enters "").verb ∧ x.deed.value ≠ deregistered
  demands x := x.deed.value ∈ [attemptingRegistration, plmnSearch]
  respected := { facts := [(supportsS1, false)], deed := enters attemptingRegistration, done := true }
  broken := { facts := [(supportsS1, false)], deed := enters limitedService, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abnormalAttemptsOrSearches.watch : Watch abnormalAttemptsOrSearches where read := ueSteps (refused [])

/-- No 5GMM cause IE, another 5GMM cause than those treated, or one considered as an abnormal case, with "re-registration not required": if the request is for 3GPP access only or for both and the UE is in single-registration mode, it enters 5GMM-DEREGISTERED, without a substate, or 5GMM-DEREGISTERED.PLMN-SEARCH. -/
abbrev abnormalSingleState : Rule (Step (refused [])) where
  sources := [⟨"24.501", "5.5.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.abnormal ∧ x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.done = true ∧ x.deed.verb = (enters "").verb ∧ x.deed.value ≠ deregistered
  demands x := x.deed.value ∈ [plmnSearch]
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := enters plmnSearch, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := enters limitedService, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abnormalSingleState.watch : Watch abnormalSingleState where read := ueSteps (refused [])

/-- No 5GMM cause IE, another 5GMM cause than those treated, or one considered as an abnormal case, with "re-registration not required": in this case the UE attempts to select E-UTRAN and proceeds with the appropriate EMM specific procedures, or performs a PLMN selection: it may do the first. -/
abbrev abnormalSelectsEutran : Rule (Step (refused [])) where
  sources := [⟨"24.501", "5.5.2.3.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.abnormal ∧ x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.concerns [performs eutranSelection]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := performs eutranSelection, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := performs eutranSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abnormalSelectsEutran.watch : Watch abnormalSelectsEutran where read := ueSteps (refused [])

/-- No 5GMM cause IE, another 5GMM cause than those treated, or one considered as an abnormal case, with "re-registration not required": in this case the UE may do the second: a PLMN selection. -/
abbrev abnormalSelectsPlmn : Rule (Step (refused [])) where
  sources := [⟨"24.501", "5.5.2.3.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.abnormal ∧ x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.concerns [performs plmnSelection]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := performs plmnSelection, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := performs plmnSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abnormalSelectsPlmn.watch : Watch abnormalSelectsPlmn where read := ueSteps (refused [])

/-- No 5GMM cause IE, another 5GMM cause than those treated, or one considered as an abnormal case, with "re-registration not required": in the first case, the UE may disable the N1 mode capability. -/
abbrev abnormalDisablesN1 : Rule (Step (refused [])) where
  sources := [⟨"24.501", "5.5.2.3.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.abnormal ∧ x.is singleRegistration ∧ x.is (requestFor .gpp) ∧ x.concerns [disablesN1 .gpp]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := disablesN1 .gpp, done := true }
  broken := { facts := [(singleRegistration, true), (requestFor .gpp, true)], deed := disablesN1 .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abnormalDisablesN1.watch : Watch abnormalDisablesN1 where read := ueSteps (refused [])

/-- No 5GMM cause IE, another 5GMM cause than those treated, or one considered as an abnormal case, with "re-registration not required": if the message was received via 3GPP access and the UE is in single-registration mode, it sets the EPS update status to EU2 NOT UPDATED, enters EMM-DEREGISTERED and deletes 4G-GUTI, last visited registered TAI, TAI list and eKSI. -/
abbrev abnormalEps : Rule (Step (refused [])) where
  sources := [⟨"24.501", "5.5.2.3.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.abnormal ∧ x.is (over .gpp) ∧ x.is singleRegistration ∧ x.concerns [setsEpsStatus epsNotUpdated, entersEmm emmDeregistered, deletes guti4g, deletes epsLastTai, deletes epsTaiList, deletes eKsi]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (singleRegistration, true)], deed := setsEpsStatus epsNotUpdated, done := true }
  broken := { facts := [(over .gpp, true), (singleRegistration, true)], deed := setsEpsStatus epsNotUpdated, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abnormalEps.watch : Watch abnormalEps where read := ueSteps (refused [])

end FiveG.Nas
