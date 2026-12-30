import FiveG.Nas.Registration.Rejection
import FiveG.Nas.Reading

/-! What a UE does upon SERVICE REJECT (24.501 5.6.1.5), where the rules of the DEREGISTRATION REQUEST with the same 5GMM cause do not say it already. -/
namespace FiveG.Nas

/-- If SERVICE REJECT with #76 or #78 was received without integrity protection, the UE discards the message. -/
abbrev discardsUnprotected : Rule (Step (gets serviceRejectName)) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (∃ n ∈ [76, 78], x.is (causeIs n)) ∧ x.isNot integrityProtected ∧ x.concerns [ignores theMessage]
  demands x := x.done = true
  respected := { facts := [(causeIs 78, true), (integrityProtected, false)], deed := ignores theMessage, done := true }
  broken := { facts := [(causeIs 78, true), (integrityProtected, false)], deed := ignores theMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsUnprotected.watch : Watch discardsUnprotected where read := fun es => onlyAbout [ignores theMessage] (ueSteps (gets serviceRejectName) .whole es)

/-- On receipt of SERVICE REJECT in the state 5GMM-SERVICE-REQUEST-INITIATED, the UE resets the service request attempt counter and stops T3517 if running. Left out: a message that it discards. -/
abbrev rejectResetsCounter : Rule (Step (gets serviceRejectName)) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is servicePending ∧ (∀ n ∈ [76, 78], x.is (causeIs n) → x.is integrityProtected) ∧ (x.otherThan (stops t3517) ∨ x.is (runs t3517)) ∧ x.concerns [resets serviceCounter, stops t3517]
  demands x := x.done = true
  respected := { facts := [(servicePending, true), (causeIs 3, true), (runs t3517, true)], deed := resets serviceCounter, done := true }
  broken := { facts := [(servicePending, true), (causeIs 3, true), (runs t3517, true)], deed := resets serviceCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectResetsCounter.watch : Watch rejectResetsCounter where read := fun es => onlyAbout [resets serviceCounter, stops t3517] (ueSteps (gets serviceRejectName) .whole es)

/-- For #31 and #78, and for #76 received via 3GPP access by a UE operating in single-registration mode, the UE resets the service request attempt counter. -/
abbrev resetsCounterByCause : Rule (Step (rejectedService [31, 76, 78])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (¬ x.is (causeIs 76) ∨ x.is singleRegistration ∧ x.is (over .gpp)) ∧ x.concerns [resets serviceCounter]
  demands x := x.done = true
  respected := { facts := [(causeIs 31, true)], deed := resets serviceCounter, done := true }
  broken := { facts := [(causeIs 31, true)], deed := resets serviceCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetsCounterByCause.watch : Watch resetsCounterByCause where read := fun es => onlyAbout [resets serviceCounter] (ueSteps (rejectedService [31, 76, 78]) .whole es)

/-- For #3, #6, #7, #9, #11, #12, #78 and, for a UE not operating in SNPN access operation mode, #36: a UE operating in single-registration mode that received the message via 3GPP access handles the EMM state, EPS update status, 4G-GUTI, last visited registered TAI, TAI list and eKSI in the way 24.301 specifies for a service request rejected with the EMM cause with the same value. -/
abbrev rejectHandlesEmm : Rule (Step (rejectedService [3, 6, 7, 9, 11, 12, 36, 78])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is singleRegistration ∧ x.is (over .gpp) ∧ (¬ x.is (causeIs 36) ∨ x.isNot snpnMode) ∧ x.concerns [asServiceReject emmState, asServiceReject epsStatus, asServiceReject guti4g, asServiceReject epsLastTai, asServiceReject epsTaiList, asServiceReject eKsi]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (over .gpp, true), (causeIs 9, true)], deed := asServiceReject emmState, done := true }
  broken := { facts := [(singleRegistration, true), (over .gpp, true), (causeIs 9, true)], deed := asServiceReject emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectHandlesEmm.watch : Watch rejectHandlesEmm where read := fun es => onlyAbout [asServiceReject emmState, asServiceReject epsStatus, asServiceReject guti4g, asServiceReject epsLastTai, asServiceReject epsTaiList, asServiceReject eKsi] (ueSteps (rejectedService [3, 6, 7, 9, 11, 12, 36, 78]) .whole es)

/-- For #13, #15, #22 and #31, in the same conditions, the UE so handles the EMM state and the EPS update status; for #10, the EMM state. -/
abbrev rejectHandlesEmmState : Rule (Step (rejectedService [10, 13, 15, 22, 31])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is singleRegistration ∧ x.is (over .gpp) ∧ (x.otherThan (asServiceReject epsStatus) ∨ ¬ x.is (causeIs 10)) ∧ x.concerns [asServiceReject emmState, asServiceReject epsStatus]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (over .gpp, true), (causeIs 13, true)], deed := asServiceReject emmState, done := true }
  broken := { facts := [(singleRegistration, true), (over .gpp, true), (causeIs 13, true)], deed := asServiceReject emmState, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectHandlesEmmState.watch : Watch rejectHandlesEmmState where read := fun es => onlyAbout [asServiceReject emmState, asServiceReject epsStatus] (ueSteps (rejectedService [10, 13, 15, 22, 31]) .whole es)

/-- For #27 and #76, in the same conditions, the UE enters the state EMM-REGISTERED. -/
abbrev rejectKeepsEmmRegistered : Rule (Step (rejectedService [27, 76])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is singleRegistration ∧ x.is (over .gpp) ∧ x.concerns [entersEmm emmRegistered]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (over .gpp, true)], deed := entersEmm emmRegistered, done := true }
  broken := { facts := [(singleRegistration, true), (over .gpp, true)], deed := entersEmm emmRegistered, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectKeepsEmmRegistered.watch : Watch rejectKeepsEmmRegistered where read := fun es => onlyAbout [entersEmm emmRegistered] (ueSteps (rejectedService [27, 76]) .whole es)

/-- If the message was not received via 3GPP access or the UE is not operating in single-registration mode, it does not change the EMM parameters because of SERVICE REJECT. -/
abbrev rejectLeavesEmm : Rule (Step (gets serviceRejectName)) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isNot singleRegistration ∨ x.isNot (over .gpp)) ∧ x.concerns [asServiceReject emmState, asServiceReject epsStatus, asServiceReject guti4g, asServiceReject epsLastTai, asServiceReject epsTaiList, asServiceReject eKsi, setsEpsStatus epsRoamingNotAllowed, entersEmm emmDeregistered, entersEmm emmRegistered]
  demands x := x.done = false
  respected := { facts := [(singleRegistration, false)], deed := asServiceReject emmState, done := false }
  broken := { facts := [(singleRegistration, false)], deed := asServiceReject emmState, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectLeavesEmm.watch : Watch rejectLeavesEmm where read := fun es => onlyAbout [asServiceReject emmState, asServiceReject epsStatus, asServiceReject guti4g, asServiceReject epsLastTai, asServiceReject epsTaiList, asServiceReject eKsi, setsEpsStatus epsRoamingNotAllowed, entersEmm emmDeregistered, entersEmm emmRegistered] (ueSteps (gets serviceRejectName) .whole es)

/-- #3, #6, #7: if the message has been successfully integrity checked and the UE is not registered for onboarding services in SNPN, it sets the counters of the invalid USIM for GPRS services and for 5GS services over non-3GPP access, in case of PLMN, or those of the invalid entry for 3GPP access and for non-3GPP access, in case of SNPN, to its implementation-specific maximum value, if it maintains them. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev invalidCounters : Rule (Step (rejectedService [3, 6, 7])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is integrityProtected ∧ x.is maintainsCounters ∧ x.isNot registeredForOnboarding ∧ (x.isNot snpnMode ∧ x.deed ∈ [setsToMaximum usimCounter, setsToMaximum usimCounterNon3gpp] ∨ x.is snpnMode ∧ x.deed ∈ [setsToMaximum entryCounter, setsToMaximum entryCounterNon3gpp])
  demands x := x.done = true
  respected := { facts := [(integrityProtected, true), (maintainsCounters, true), (registeredForOnboarding, false), (snpnMode, false)], deed := setsToMaximum usimCounter, done := true }
  broken := { facts := [(integrityProtected, true), (maintainsCounters, true), (registeredForOnboarding, false), (snpnMode, false)], deed := setsToMaximum usimCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invalidCounters.watch : Watch invalidCounters where read := fun es => onlyAbout ([usimCounter, usimCounterNon3gpp, entryCounter, entryCounterNon3gpp].map setsToMaximum) (ueSteps (rejectedService [3, 6, 7]) .whole es ++ rejectedAs (rejectedService [3, 6, 7]) [3, 6, 7] es)

/-- #3, #6: if the message was received via 3GPP access, the UE is operating in single-registration mode, the message has been successfully integrity checked, and the UE maintains a counter for "SIM/USIM considered invalid for non-GPRS services", it sets this counter to its maximum value. The same after a REGISTRATION REJECT. -/
abbrev nonEpsCounter : Rule (Step (rejectedService [3, 6])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is singleRegistration ∧ x.is (over .gpp) ∧ x.is integrityProtected ∧ x.is maintainsCounters ∧ x.concerns [setsToMaximum nonGprsCounter]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (over .gpp, true), (integrityProtected, true), (maintainsCounters, true)], deed := setsToMaximum nonGprsCounter, done := true }
  broken := { facts := [(singleRegistration, true), (over .gpp, true), (integrityProtected, true), (maintainsCounters, true)], deed := setsToMaximum nonGprsCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonEpsCounter.watch : Watch nonEpsCounter where read := fun es => onlyAbout [setsToMaximum nonGprsCounter] (ueSteps (rejectedService [3, 6]) .whole es ++ rejectedAs (rejectedService [3, 6]) [3, 6] es)

/-- #3, #6, #7: if the UE is registered for onboarding services in SNPN and the message has been successfully integrity checked, it sets the SNPN-specific attempt counter to its maximum value. The same after a REGISTRATION REJECT, registering for onboarding services counting as being registered for them. -/
abbrev onboardingCounter : Rule (Step (rejectedService [3, 6, 7])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is registeredForOnboarding ∧ x.is integrityProtected ∧ x.concerns [setsToMaximum snpnCounterAny]
  demands x := x.done = true
  respected := { facts := [(registeredForOnboarding, true), (integrityProtected, true)], deed := setsToMaximum snpnCounterAny, done := true }
  broken := { facts := [(registeredForOnboarding, true), (integrityProtected, true)], deed := setsToMaximum snpnCounterAny, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingCounter.watch : Watch onboardingCounter where read := fun es => onlyAbout [setsToMaximum snpnCounterAny] (ueSteps (rejectedService [3, 6, 7]) .whole es ++ rejectedAs (rejectedService [3, 6, 7]) [3, 6, 7] es)

/-- #11 and #73: if the message has been successfully integrity checked, the UE sets the PLMN-specific attempt counter and the PLMN-specific attempt counter for non-3GPP access to their maximum value for that PLMN; for #11, if it maintains them. The same after a REGISTRATION REJECT. -/
abbrev plmnCounters : Rule (Step (rejectedService [11, 73])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is integrityProtected ∧ (¬ x.is (causeIs 11) ∨ x.is maintainsCounters) ∧ x.concerns [setsToMaximum plmnCounter, setsToMaximum plmnCounterNon3gpp]
  demands x := x.done = true
  respected := { facts := [(integrityProtected, true), (causeIs 73, true)], deed := setsToMaximum plmnCounter, done := true }
  broken := { facts := [(integrityProtected, true), (causeIs 73, true)], deed := setsToMaximum plmnCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def plmnCounters.watch : Watch plmnCounters where read := fun es => onlyAbout [setsToMaximum plmnCounter, setsToMaximum plmnCounterNon3gpp] (ueSteps (rejectedService [11, 73]) .whole es ++ rejectedAs (rejectedService [11, 73]) [11, 73] es)

/-- #27: if the message has been successfully integrity checked, the UE sets the PLMN-specific N1 mode attempt counters for 3GPP access and for non-3GPP access for that PLMN, or the SNPN-specific attempt counters for 3GPP access and for non-3GPP access for the current SNPN, to its maximum value. The same after a REGISTRATION REJECT. -/
abbrev n1Counters : Rule (Step (rejectedService [27])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is integrityProtected ∧ (x.isNot snpnMode ∧ x.deed ∈ [setsToMaximum n1Counter, setsToMaximum n1CounterNon3gpp] ∨ x.is snpnMode ∧ x.deed ∈ [setsToMaximum snpnCounter, setsToMaximum snpnCounterNon3gpp])
  demands x := x.done = true
  respected := { facts := [(integrityProtected, true), (snpnMode, false)], deed := setsToMaximum n1Counter, done := true }
  broken := { facts := [(integrityProtected, true), (snpnMode, false)], deed := setsToMaximum n1Counter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n1Counters.watch : Watch n1Counters where read := fun es => onlyAbout ([n1Counter, n1CounterNon3gpp, snpnCounter, snpnCounterNon3gpp].map setsToMaximum) (ueSteps (rejectedService [27]) .whole es ++ rejectedAs (rejectedService [27]) [27] es)

/-- #72: if the message has been successfully integrity checked, the UE sets the PLMN-specific N1 mode attempt counter for non-3GPP access for that PLMN, or the SNPN-specific attempt counter for non-3GPP access for that SNPN, to its maximum value. The same after a REGISTRATION REJECT. -/
abbrev n1CounterNon3gppOnly : Rule (Step (rejectedService [72])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is integrityProtected ∧ (x.isNot snpnMode ∧ x.deed = setsToMaximum n1CounterNon3gpp ∨ x.is snpnMode ∧ x.deed = setsToMaximum snpnCounterNon3gpp)
  demands x := x.done = true
  respected := { facts := [(integrityProtected, true), (snpnMode, false)], deed := setsToMaximum n1CounterNon3gpp, done := true }
  broken := { facts := [(integrityProtected, true), (snpnMode, false)], deed := setsToMaximum n1CounterNon3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n1CounterNon3gppOnly.watch : Watch n1CounterNon3gppOnly where read := fun es => onlyAbout ([n1CounterNon3gpp, snpnCounterNon3gpp].map setsToMaximum) (ueSteps (rejectedService [72]) .whole es ++ rejectedAs (rejectedService [72]) [72] es)

/-- #36: if the message has been successfully integrity checked, the UE sets the PLMN-specific attempt counter for 3GPP access for that PLMN, if it maintains it, or the SNPN-specific attempt counter for 3GPP access for the current SNPN, to its maximum value. The same after a REGISTRATION REJECT. -/
abbrev iabCounter : Rule (Step (rejectedService [36])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is integrityProtected ∧ (x.isNot snpnMode ∧ x.is maintainsCounters ∧ x.deed = setsToMaximum plmnCounter ∨ x.is snpnMode ∧ x.deed = setsToMaximum snpnCounter)
  demands x := x.done = true
  respected := { facts := [(integrityProtected, true), (snpnMode, false), (maintainsCounters, true)], deed := setsToMaximum plmnCounter, done := true }
  broken := { facts := [(integrityProtected, true), (snpnMode, false), (maintainsCounters, true)], deed := setsToMaximum plmnCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def iabCounter.watch : Watch iabCounter where read := fun es => onlyAbout ([plmnCounter, snpnCounter].map setsToMaximum) (ueSteps (rejectedService [36]) .whole es ++ rejectedAs (rejectedService [36]) [36] es)

/-- #74 and #75: if the message has been successfully integrity checked, the UE sets the SNPN-specific attempt counters for 3GPP access and for non-3GPP access for the current SNPN to its maximum value. The same after a REGISTRATION REJECT. -/
abbrev snpnCounters : Rule (Step (rejectedService [74, 75])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is integrityProtected ∧ x.concerns [setsToMaximum snpnCounter, setsToMaximum snpnCounterNon3gpp]
  demands x := x.done = true
  respected := { facts := [(integrityProtected, true)], deed := setsToMaximum snpnCounter, done := true }
  broken := { facts := [(integrityProtected, true)], deed := setsToMaximum snpnCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnCounters.watch : Watch snpnCounters where read := fun es => onlyAbout [setsToMaximum snpnCounter, setsToMaximum snpnCounterNon3gpp] (ueSteps (rejectedService [74, 75]) .whole es ++ rejectedAs (rejectedService [74, 75]) [74, 75] es)

/-- If the message has not been successfully integrity checked, the UE sets none of these counters to its maximum value. The same after a REGISTRATION REJECT. -/
abbrev noCounterUnprotected : Rule (Step (rejectedService [3, 6, 7, 11, 27, 36, 72, 73, 74, 75])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot integrityProtected ∧ x.concerns [setsToMaximum usimCounter, setsToMaximum usimCounterNon3gpp, setsToMaximum nonGprsCounter, setsToMaximum entryCounter, setsToMaximum entryCounterNon3gpp, setsToMaximum plmnCounter, setsToMaximum plmnCounterNon3gpp, setsToMaximum n1Counter, setsToMaximum n1CounterNon3gpp, setsToMaximum snpnCounter, setsToMaximum snpnCounterNon3gpp, setsToMaximum snpnCounterAny]
  demands x := x.done = false
  respected := { facts := [(integrityProtected, false)], deed := setsToMaximum usimCounter, done := false }
  broken := { facts := [(integrityProtected, false)], deed := setsToMaximum usimCounter, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCounterUnprotected.watch : Watch noCounterUnprotected where read := fun es => onlyAbout [setsToMaximum usimCounter, setsToMaximum usimCounterNon3gpp, setsToMaximum nonGprsCounter, setsToMaximum entryCounter, setsToMaximum entryCounterNon3gpp, setsToMaximum plmnCounter, setsToMaximum plmnCounterNon3gpp, setsToMaximum n1Counter, setsToMaximum n1CounterNon3gpp, setsToMaximum snpnCounter, setsToMaximum snpnCounterNon3gpp, setsToMaximum snpnCounterAny] (ueSteps (rejectedService [3, 6, 7, 11, 27, 36, 72, 73, 74, 75]) .whole es ++ rejectedAs (rejectedService [3, 6, 7, 11, 27, 36, 72, 73, 74, 75]) [3, 6, 7, 11, 27, 36, 72, 73, 74, 75] es)

/-- #9 (UE identity cannot be derived by the network): the UE sets the 5GS update status to 5U2 NOT UPDATED, stores it, deletes any 5G-GUTI, last visited registered TAI, TAI list and ngKSI, and enters the state 5GMM-DEREGISTERED. -/
abbrev unknownStatus : Rule (Step (rejectedService [9])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [setsUpdateStatus notUpdated, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, enters deregistered]
  demands x := x.done = true
  respected := { facts := [], deed := setsUpdateStatus notUpdated, done := true }
  broken := { facts := [], deed := setsUpdateStatus notUpdated, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownStatus.watch : Watch unknownStatus where read := fun es => onlyAbout [setsUpdateStatus notUpdated, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, enters deregistered] (ueSteps (rejectedService [9]) .whole es)

/-- #10 (Implicitly de-registered): the UE enters the state 5GMM-DEREGISTERED.NORMAL-SERVICE and deletes any mapped 5G NAS security context or partial native 5G NAS security context. -/
abbrev implicitlyDeregistered : Rule (Step (rejectedService [10])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [enters normalService, deletes mappedContext, deletes partialContext]
  demands x := x.done = true
  respected := { facts := [], deed := enters normalService, done := true }
  broken := { facts := [], deed := enters normalService, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def implicitlyDeregistered.watch : Watch implicitlyDeregistered where read := fun es => onlyAbout [enters normalService, deletes mappedContext, deletes partialContext] (ueSteps (rejectedService [10]) .whole es)

/-- #9 and #10: unless the service request was initiated for emergency services fallback or for initiating an emergency PDU session, the UE performs a new initial registration procedure. -/
abbrev registersAnew : Rule (Step (rejectedService [9, 10])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot (serviceFor caseH) ∧ x.isNot forEmergency ∧ x.concerns [initial (comesToSend registrationRequestName)]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseH, false), (forEmergency, false)], deed := initial (comesToSend registrationRequestName), done := true }
  broken := { facts := [(serviceFor caseH, false), (forEmergency, false)], deed := initial (comesToSend registrationRequestName), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registersAnew.watch : Watch registersAnew where read := fun es => onlyAbout [initial (comesToSend registrationRequestName)] (ueSteps (rejectedService [9, 10]) .whole es)

/-- #9, #10 and #15: if the service request was initiated for emergency services fallback, the UE attempts to select an E-UTRA cell connected to EPC or 5GCN. -/
abbrev selectsEutra : Rule (Step (rejectedService [9, 10, 15])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (serviceFor caseH) ∧ x.concerns [performs eutraCellSelection]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseH, true)], deed := performs eutraCellSelection, done := true }
  broken := { facts := [(serviceFor caseH, true)], deed := performs eutraCellSelection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectsEutra.watch : Watch selectsEutra where read := fun es => onlyAbout [performs eutraCellSelection] (ueSteps (rejectedService [9, 10, 15]) .whole es)

/-- #31 (Redirection to EPC required): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED, stores it, enters the state 5GMM-REGISTERED.LIMITED-SERVICE, enables the E-UTRA capability if it was disabled, and disables the N1 mode capability for 3GPP access. -/
abbrev redirectedStatus : Rule (Step (rejectedService [31])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.otherThan enablesEutra ∨ x.is eutraDisabled) ∧ x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, enters registeredLimited, enablesEutra, disablesN1 .gpp]
  demands x := x.done = true
  respected := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectedStatus.watch : Watch redirectedStatus where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, enters registeredLimited, enablesEutra, disablesN1 .gpp] (ueSteps (rejectedService [31]) .whole es)

/-- #73 (Serving network not authorized): the UE sets the 5GS update status to 5U3 ROAMING NOT ALLOWED, stores it, deletes any 5G-GUTI, last visited registered TAI, TAI list, ngKSI and the list of equivalent PLMNs, and stores the PLMN identity in the forbidden PLMN list. The same after a REGISTRATION REJECT. -/
abbrev unauthorizedStatus : Rule (Step (rejectedService [73])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, stores plmnForbidden]
  demands x := x.done = true
  respected := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorizedStatus.watch : Watch unauthorizedStatus where read := fun es => onlyAbout [setsUpdateStatus roamingNotAllowed, storesUpdateStatus, deletes guti5g, deletes lastTai, deletes taiList, deletes ngKsi, deletes equivalentPlmns, stores plmnForbidden] (ueSteps (rejectedService [73]) .whole es ++ rejectedAs (rejectedService [73]) [73] es)

/-- #73: for 3GPP access, the UE enters 5GMM-DEREGISTERED.PLMN-SEARCH in order to perform a PLMN selection. The same after a REGISTRATION REJECT. -/
abbrev unauthorizedSearch : Rule (Step (rejectedService [73])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .gpp) ∧ x.concerns [enters plmnSearch, performs plmnSelection]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true)], deed := enters plmnSearch, done := true }
  broken := { facts := [(over .gpp, true)], deed := enters plmnSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorizedSearch.watch : Watch unauthorizedSearch where read := fun es => onlyAbout [enters plmnSearch, performs plmnSelection] (ueSteps (rejectedService [73]) .whole es ++ rejectedAs (rejectedService [73]) [73] es)

/-- #73: for non-3GPP access, the UE enters 5GMM-DEREGISTERED.LIMITED-SERVICE in order to perform network selection. The same after a REGISTRATION REJECT. -/
abbrev unauthorizedSearchNon3gpp : Rule (Step (rejectedService [73])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (over .non) ∧ x.concerns [enters limitedService, performs networkSelection]
  demands x := x.done = true
  respected := { facts := [(over .non, true)], deed := enters limitedService, done := true }
  broken := { facts := [(over .non, true)], deed := enters limitedService, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorizedSearchNon3gpp.watch : Watch unauthorizedSearchNon3gpp where read := fun es => onlyAbout [enters limitedService, performs networkSelection] (ueSteps (rejectedService [73]) .whole es ++ rejectedAs (rejectedService [73]) [73] es)

/-- #73: a UE operating in single-registration mode that received the message via 3GPP access sets the EPS update status to EU3 ROAMING NOT ALLOWED, enters the state EMM-DEREGISTERED and deletes any 4G-GUTI, last visited registered TAI, TAI list and eKSI. The same after a REGISTRATION REJECT. -/
abbrev unauthorizedEps : Rule (Step (rejectedService [73])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is singleRegistration ∧ x.is (over .gpp) ∧ x.concerns [setsEpsStatus epsRoamingNotAllowed, entersEmm emmDeregistered, deletes guti4g, deletes epsLastTai, deletes epsTaiList, deletes eKsi]
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (over .gpp, true)], deed := setsEpsStatus epsRoamingNotAllowed, done := true }
  broken := { facts := [(singleRegistration, true), (over .gpp, true)], deed := setsEpsStatus epsRoamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorizedEps.watch : Watch unauthorizedEps where read := fun es => onlyAbout [setsEpsStatus epsRoamingNotAllowed, entersEmm emmDeregistered, deletes guti4g, deletes epsLastTai, deletes epsTaiList, deletes eKsi] (ueSteps (rejectedService [73]) .whole es ++ rejectedAs (rejectedService [73]) [73] es)

/-- #13 (Roaming not allowed in this tracking area): for 3GPP access, the UE enters the state 5GMM-REGISTERED.PLMN-SEARCH; for non-3GPP access, 5GMM-REGISTERED.LIMITED-SERVICE. -/
abbrev rejectedRoamingState : Rule (Step (rejectedService [13])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (over .gpp) ∧ x.deed = enters registeredPlmnSearch ∨ x.is (over .non) ∧ x.deed = enters registeredLimited)
  demands x := x.done = true
  respected := { facts := [(over .gpp, true)], deed := enters registeredPlmnSearch, done := true }
  broken := { facts := [(over .gpp, true)], deed := enters registeredPlmnSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectedRoamingState.watch : Watch rejectedRoamingState where read := fun es => onlyAbout [enters registeredPlmnSearch, enters registeredLimited] (ueSteps (rejectedService [13]) .whole es)

/-- #15 (No suitable cells in tracking area) and #27 (N1 mode not allowed): the UE enters the state 5GMM-REGISTERED.LIMITED-SERVICE. -/
abbrev rejectedCellState : Rule (Step (rejectedService [15, 27])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [enters registeredLimited]
  demands x := x.done = true
  respected := { facts := [], deed := enters registeredLimited, done := true }
  broken := { facts := [], deed := enters registeredLimited, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectedCellState.watch : Watch rejectedCellState where read := fun es => onlyAbout [enters registeredLimited] (ueSteps (rejectedService [15, 27]) .whole es)

/-- #15: if the service request was not initiated for emergency services fallback, the UE searches for a suitable cell in another tracking area. -/
abbrev searchesOtherArea : Rule (Step (rejectedService [15])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot (serviceFor caseH) ∧ x.concerns [performs cellSearch]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseH, false)], deed := performs cellSearch, done := true }
  broken := { facts := [(serviceFor caseH, false)], deed := performs cellSearch, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def searchesOtherArea.watch : Watch searchesOtherArea where read := fun es => onlyAbout [performs cellSearch] (ueSteps (rejectedService [15]) .whole es)

/-- #13 and #15: the UE removes the current TAI from the stored TAI list if present; for #15, when it stores this TAI in the list of "5GS forbidden tracking areas for roaming". -/
abbrev rejectRemovesTai : Rule (Step (rejectedService [13, 15])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (causeIs 13) ∨ x.is snpnMode ∨ x.isNot (carries 0x1d) ∧ (x.isNot (carries 0x63) ∨ x.isNot integrityProtected)) ∧ x.concerns [deletes currentTaiInTaiList]
  demands x := x.done = true
  respected := { facts := [(causeIs 13, true)], deed := deletes currentTaiInTaiList, done := true }
  broken := { facts := [(causeIs 13, true)], deed := deletes currentTaiInTaiList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectRemovesTai.watch : Watch rejectRemovesTai where read := fun es => onlyAbout [deletes currentTaiInTaiList] (ueSteps (rejectedService [13, 15]) .whole es)

/-- #12, #13 and #15: if SERVICE REJECT is not integrity protected, the UE memorizes, for non-integrity protected NAS reject message, that it added the current TAI to the list of "5GS forbidden tracking areas for regional provision of service" (#12) or "for roaming" (#13, #15); in SNPN access operation mode, in that of the current SNPN and the selected entry or PLMN subscription. The same after a REGISTRATION REJECT, if the message did not bring the list of forbidden TAIs that concerns this cause. -/
abbrev memorizesTai : Rule (Step (rejectedService [12, 13, 15])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot integrityProtected ∧ (x.isNot snpnMode ∧ (x.is (causeIs 12) ∧ (¬ x.is registrationRefused ∨ x.isNot (carries 0x1e)) ∧ x.deed = memorizes currentTaiRegional ∨ (x.is (causeIs 13) ∧ (¬ x.is registrationRefused ∨ x.isNot (carries 0x1d) ∧ ¬ x.choosesAs483) ∨ x.is (causeIs 15) ∧ x.isNot (carries 0x1d)) ∧ x.deed = memorizes currentTaiRoaming) ∨ x.is snpnMode ∧ (x.is (causeIs 12) ∧ x.deed = memorizes currentTaiRegionalSnpn ∨ (x.is (causeIs 13) ∧ ¬ x.choosesAs483 ∨ x.is (causeIs 15)) ∧ x.deed = memorizes currentTaiRoamingSnpn))
  demands x := x.done = true
  respected := { facts := [(integrityProtected, false), (snpnMode, false), (causeIs 12, true)], deed := memorizes currentTaiRegional, done := true }
  broken := { facts := [(integrityProtected, false), (snpnMode, false), (causeIs 12, true)], deed := memorizes currentTaiRegional, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def memorizesTai.watch : Watch memorizesTai where read := fun es => onlyAbout ([currentTaiRegional, currentTaiRoaming, currentTaiRegionalSnpn, currentTaiRoamingSnpn].map memorizes) (ueSteps (rejectedService [12, 13, 15]) .whole es ++ rejectedAs (rejectedService [12, 13, 15]) [12, 13, 15] es)

/-- #12, #13 and #15: if SERVICE REJECT is integrity protected, the UE memorizes nothing of this kind. The same after a REGISTRATION REJECT. -/
abbrev memorizesNoProtected : Rule (Step (rejectedService [12, 13, 15])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is integrityProtected ∧ x.concerns [memorizes currentTaiRegional, memorizes currentTaiRoaming, memorizes currentTaiRegionalSnpn, memorizes currentTaiRoamingSnpn]
  demands x := x.done = false
  respected := { facts := [(integrityProtected, true)], deed := memorizes currentTaiRegional, done := false }
  broken := { facts := [(integrityProtected, true)], deed := memorizes currentTaiRegional, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def memorizesNoProtected.watch : Watch memorizesNoProtected where read := fun es => onlyAbout [memorizes currentTaiRegional, memorizes currentTaiRoaming, memorizes currentTaiRegionalSnpn, memorizes currentTaiRoamingSnpn] (ueSteps (rejectedService [12, 13, 15]) .whole es ++ rejectedAs (rejectedService [12, 13, 15]) [12, 13, 15] es)

/-- #15: if SERVICE REJECT has the Access technology utilization control IE and is not successfully integrity checked, the UE ignores this IE. The same after a REGISTRATION REJECT. -/
abbrev ignoresUtilization : Rule (Step (rejectedService [15])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (carries 0x63) ∧ x.isNot integrityProtected ∧ x.concerns [ignores utilizationIe]
  demands x := x.done = true
  respected := { facts := [(carries 0x63, true), (integrityProtected, false)], deed := ignores utilizationIe, done := true }
  broken := { facts := [(carries 0x63, true), (integrityProtected, false)], deed := ignores utilizationIe, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresUtilization.watch : Watch ignoresUtilization where read := fun es => onlyAbout [ignores utilizationIe] (ueSteps (rejectedService [15]) .whole es ++ rejectedAs (rejectedService [15]) [15] es)

/-- #15: it then does not store the access technology utilization control information. The same after a REGISTRATION REJECT. -/
abbrev storesNoUnprotectedUtilization : Rule (Step (rejectedService [15])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (carries 0x63) ∧ x.isNot integrityProtected ∧ x.concerns [stores utilizationWithPlmn]
  demands x := x.done = false
  respected := { facts := [(carries 0x63, true), (integrityProtected, false)], deed := stores utilizationWithPlmn, done := false }
  broken := { facts := [(carries 0x63, true), (integrityProtected, false)], deed := stores utilizationWithPlmn, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesNoUnprotectedUtilization.watch : Watch storesNoUnprotectedUtilization where read := fun es => onlyAbout [stores utilizationWithPlmn] (ueSteps (rejectedService [15]) .whole es ++ rejectedAs (rejectedService [15]) [15] es)

/-- #28 (Restricted service area): if the service type of the SERVICE REQUEST was not "elevated signalling" and SERVICE REJECT is received over 3GPP access, the UE enters the state 5GMM-REGISTERED.NON-ALLOWED-SERVICE, waits for the release of the N1 NAS signalling connection and performs the registration procedure for mobility and periodic registration update. Left out: this last step after "high priority access", which has its own rules. -/
abbrev restrictedArea : Rule (Step (rejectedService [28])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot (serviceTypeIs 6) ∧ x.is (over .gpp) ∧ (x.otherThan (mobility (comesToSend registrationRequestName)) ∨ x.isNot (serviceTypeIs 5)) ∧ x.concerns [enters registeredNonAllowed, performs connectionReleaseWait, mobility (comesToSend registrationRequestName)]
  demands x := x.done = true
  respected := { facts := [(serviceTypeIs 6, false), (over .gpp, true)], deed := enters registeredNonAllowed, done := true }
  broken := { facts := [(serviceTypeIs 6, false), (over .gpp, true)], deed := enters registeredNonAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictedArea.watch : Watch restrictedArea where read := fun es => onlyAbout [enters registeredNonAllowed, performs connectionReleaseWait, mobility (comesToSend registrationRequestName)] (ueSteps (rejectedService [28]) .whole es)

/-- #22 (Congestion) with a T3346 value that is neither zero nor deactivated: if the rejected request was not for initiating an emergency PDU session, the UE aborts the service request procedure and enters the state 5GMM-REGISTERED. -/
abbrev congestionAborts : Rule (Step (rejectedService [22])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot forEmergency ∧ x.concerns [aborts serviceProcedure, enters registeredState]
  demands x := x.done = true
  respected := { facts := [(forEmergency, false)], deed := aborts serviceProcedure, done := true }
  broken := { facts := [(forEmergency, false)], deed := aborts serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionAborts.watch : Watch congestionAborts where read := fun es => onlyAbout [aborts serviceProcedure, enters registeredState] (ueSteps (rejectedService [22]) .whole es)

/-- #22: if SERVICE REJECT is integrity protected, the UE starts T3346 with the value provided in the T3346 value IE. The same after a REGISTRATION REJECT. -/
abbrev congestionStartsReceived : Rule (Step (rejectedService [22])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is integrityProtected ∧ x.concerns [startsAsReceived t3346]
  demands x := x.done = true
  respected := { facts := [(integrityProtected, true)], deed := startsAsReceived t3346, done := true }
  broken := { facts := [(integrityProtected, true)], deed := startsAsReceived t3346, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionStartsReceived.watch : Watch congestionStartsReceived where read := fun es => onlyAbout [startsAsReceived t3346] (ueSteps (rejectedService [22]) .whole es ++ rejectedAs (rejectedService [22]) [22] es)

/-- #22: if SERVICE REJECT is not integrity protected, the UE starts T3346 with a random value from the default range of 24.008; so also T3448, with that of 24.301, if it uses 5GS services with control plane CIoT 5GS optimization and the T3448 value is neither zero nor deactivated. The same after a REGISTRATION REJECT, for T3346. -/
abbrev congestionStartsRandom : Rule (Step (rejectedService [22])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot integrityProtected ∧ (x.otherThan (startsRandom t3448) ∨ x.is usesControlPlane ∧ x.is t3448Usable) ∧ x.concerns [startsRandom t3346, startsRandom t3448]
  demands x := x.done = true
  respected := { facts := [(integrityProtected, false)], deed := startsRandom t3346, done := true }
  broken := { facts := [(integrityProtected, false)], deed := startsRandom t3346, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionStartsRandom.watch : Watch congestionStartsRandom where read := fun es => onlyAbout [startsRandom t3346, startsRandom t3448] (ueSteps (rejectedService [22]) .whole es ++ rejectedAs (rejectedService [22]) [22] es)

/-- #22: if SERVICE REJECT is not integrity protected, the UE does not start T3346 or T3448 with the value provided. The same after a REGISTRATION REJECT, for T3346. -/
abbrev noUnprotectedValue : Rule (Step (rejectedService [22])) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.5.1.2.5"⟩, ⟨"24.501", "5.5.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot integrityProtected ∧ x.concerns [startsAsReceived t3346, startsAsReceived t3448]
  demands x := x.done = false
  respected := { facts := [(integrityProtected, false)], deed := startsAsReceived t3346, done := false }
  broken := { facts := [(integrityProtected, false)], deed := startsAsReceived t3346, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUnprotectedValue.watch : Watch noUnprotectedValue where read := fun es => onlyAbout [startsAsReceived t3346, startsAsReceived t3448] (ueSteps (rejectedService [22]) .whole es ++ rejectedAs (rejectedService [22]) [22] es)

/-- #22: unless the request was for initiating an emergency PDU session, the UE stays in the current serving cell and applies the normal cell reselection process. -/
abbrev congestionStays : Rule (Step (rejectedService [22])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot forEmergency ∧ x.concerns [performs staysInCell, performs cellReselection]
  demands x := x.done = true
  respected := { facts := [(forEmergency, false)], deed := performs staysInCell, done := true }
  broken := { facts := [(forEmergency, false)], deed := performs staysInCell, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionStays.watch : Watch congestionStays where read := fun es => onlyAbout [performs staysInCell, performs cellReselection] (ueSteps (rejectedService [22]) .whole es)

/-- #22: if the procedure was initiated for an MO MMTEL voice call (access category 4), an MO MMTEL video call (5) or MO IMS registration related signalling (9), upper layers are notified that the service request was not accepted due to congestion. -/
abbrev congestionNotifies : Rule (Step (rejectedService [22])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (∃ n ∈ [4, 5, 9], x.is (accessCategory n)) ∧ x.concerns [performs congestionNotice]
  demands x := x.done = true
  respected := { facts := [(accessCategory 9, true)], deed := performs congestionNotice, done := true }
  broken := { facts := [(accessCategory 9, true)], deed := performs congestionNotice, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionNotifies.watch : Watch congestionNotifies where read := fun es => onlyAbout [performs congestionNotice] (ueSteps (rejectedService [22]) .whole es)

/-- #22: if the UE uses 5GS services with control plane CIoT 5GS optimization and SERVICE REJECT has a T3448 value, whatever it is, the UE stops T3448 if it is running and considers the transport of user data via the control plane as unsuccessful. -/
abbrev congestionT3448 : Rule (Step (rejectedService [22])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is usesControlPlane ∧ x.is (carries 0x6b) ∧ (x.otherThan (stops t3448) ∨ x.is (runs t3448)) ∧ x.concerns [stops t3448, considersTransport unsuccessful]
  demands x := x.done = true
  respected := { facts := [(usesControlPlane, true), (carries 0x6b, true), (runs t3448, true)], deed := stops t3448, done := true }
  broken := { facts := [(usesControlPlane, true), (carries 0x6b, true), (runs t3448, true)], deed := stops t3448, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionT3448.watch : Watch congestionT3448 where read := fun es => onlyAbout [stops t3448, considersTransport unsuccessful] (ueSteps (rejectedService [22]) .whole es)

/-- #22: if this T3448 value is neither zero nor deactivated and SERVICE REJECT is integrity protected, the UE starts T3448 with it. -/
abbrev congestionStartsT3448 : Rule (Step (rejectedService [22])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is usesControlPlane ∧ x.is t3448Usable ∧ x.is integrityProtected ∧ x.concerns [startsAsReceived t3448]
  demands x := x.done = true
  respected := { facts := [(usesControlPlane, true), (t3448Usable, true), (integrityProtected, true)], deed := startsAsReceived t3448, done := true }
  broken := { facts := [(usesControlPlane, true), (t3448Usable, true), (integrityProtected, true)], deed := startsAsReceived t3448, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionStartsT3448.watch : Watch congestionStartsT3448 where read := fun es => onlyAbout [startsAsReceived t3448] (ueSteps (rejectedService [22]) .whole es)

/-- #22: if this T3448 value is zero or deactivated, the UE ignores the T3448 value IE. -/
abbrev congestionIgnoresT3448 : Rule (Step (rejectedService [22])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is usesControlPlane ∧ x.is (carries 0x6b) ∧ x.isNot t3448Usable ∧ x.concerns [ignores t3448Ie]
  demands x := x.done = true
  respected := { facts := [(usesControlPlane, true), (carries 0x6b, true), (t3448Usable, false)], deed := ignores t3448Ie, done := true }
  broken := { facts := [(usesControlPlane, true), (carries 0x6b, true), (t3448Usable, false)], deed := ignores t3448Ie, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionIgnoresT3448.watch : Watch congestionIgnoresT3448 where read := fun es => onlyAbout [ignores t3448Ie] (ueSteps (rejectedService [22]) .whole es)

/-- #22: it then does not start T3448. -/
abbrev congestionNoT3448 : Rule (Step (rejectedService [22])) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is usesControlPlane ∧ x.is (carries 0x6b) ∧ x.isNot t3448Usable ∧ x.concerns [startsAsReceived t3448, startsRandom t3448]
  demands x := x.done = false
  respected := { facts := [(usesControlPlane, true), (carries 0x6b, true), (t3448Usable, false)], deed := startsAsReceived t3448, done := false }
  broken := { facts := [(usesControlPlane, true), (carries 0x6b, true), (t3448Usable, false)], deed := startsAsReceived t3448, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionNoT3448.watch : Watch congestionNoT3448 where read := fun es => onlyAbout [startsAsReceived t3448, startsRandom t3448] (ueSteps (rejectedService [22]) .whole es)

end FiveG.Nas
