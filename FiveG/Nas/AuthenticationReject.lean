import FiveG.Nas.AuthenticationUe
import FiveG.Nas.Illegal

/-! What the UE does with an AUTHENTICATION REJECT (24.501 5.4.1.2.2.11, 5.4.1.2.3.1, 5.4.1.2.3A.1, 5.4.1.2.3B.1, 5.4.1.2.3C.1, 5.4.1.3.5, 5.4.1.3.7). In the EAP based procedure, the message has the EAP-failure message; without EAP message IE it is one of 5G AKA. The invalidity of a USIM or an entry ends as `Illegal.lean` and the rules at the end say. -/
namespace FiveG.Nas

/-- The UE acts on the message as a whole: it was integrity checked, or the UE uses T3245. In 5G AKA, a message without integrity protection is discarded when neither T3516 nor T3520 is running (5.4.1.3.7 m); 5.4.1.3.5 does not repeat it for a UE that uses T3245. -/
def trustedReject : List (List Act × List Act) :=
  [([integrityProtected], [actsForN5gc, actsForAun3]),
   ([usesT3245], [byMethod fiveGAka, actsForN5gc, actsForAun3]),
   ([byMethod fiveGAka, usesT3245, runs t3516], [actsForN5gc, actsForAun3]),
   ([byMethod fiveGAka, usesT3245, runs t3520], [actsForN5gc, actsForAun3])]

/-- The message came without integrity protection, and the UE does not use T3245. The gateways of N5GC and AUN3 devices act so in each case. -/
def untrustedReject : List (List Act × List Act) :=
  [([], [integrityProtected, usesT3245, byMethod fiveGAka, actsForN5gc, actsForAun3]),
   ([byMethod fiveGAka, runs t3516], [integrityProtected, usesT3245, actsForN5gc, actsForAun3]),
   ([byMethod fiveGAka, runs t3520], [integrityProtected, usesT3245, actsForN5gc, actsForAun3])]

/-- The message is not discarded. -/
def handledReject : List (List Act × List Act) :=
  [([], [byMethod fiveGAka]),
   ([byMethod fiveGAka, integrityProtected], []),
   ([byMethod fiveGAka, runs t3516], []),
   ([byMethod fiveGAka, runs t3520], [])]

/-! ## Whatever the protection -/

/-- The timer that runs, and what follows. -/
def endsAfterRejectCases : List StepCase :=
  handledReject.flatMap (fun (so, no) =>
  [(so, no, [aborts anyProcedure, enters deregistered, deletes suciItem]),
   (so ++ [runs t3510], no, [stops t3510]),
   (so ++ [runs t3517], no, [stops t3517]),
   (so ++ [runs t3519], no, [stops t3519]),
   (so ++ [runs t3521], no, [stops t3521]),
   (so ++ [byMethod fiveGAka, runs t3516], no, [stops t3516]),
   (so ++ [byMethod fiveGAka, runs t3520], no, [stops t3520])])

/-- Upon an AUTHENTICATION REJECT that it does not discard, the UE aborts any 5GMM signalling procedure, stops T3510, T3517, T3519 and T3521 if they were running, in 5G AKA also T3516 and T3520, enters 5GMM-DEREGISTERED and deletes any stored SUCI. -/
abbrev endsAfterReject : Rule (Step (gets authenticationRejectName)) where
  sources := [⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.3.5"⟩, ⟨"24.501", "5.4.1.2.3B.1"⟩, ⟨"24.501", "5.4.1.2.3C.1"⟩]
  strength := .must
  actors := ["UE", "W-AGF", "5G-RG"]
  applies x := x.inCase endsAfterRejectCases
  demands x := x.done = true
  respected := { facts := [(byMethod fiveGAka, false)], deed := aborts anyProcedure, done := true }
  broken := { facts := [(byMethod fiveGAka, false)], deed := aborts anyProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsAfterReject.watch : Watch endsAfterReject where read := commonAbout (endsAfterRejectCases.flatMap (·.2.2)) isUe (gets authenticationRejectName)

/-- The method, the protection and the timers. -/
def discardsRejectCases : List StepCase :=
  [([byMethod fiveGAka], [integrityProtected, runs t3516, runs t3520], [ignores theMessage])]

/-- In 5G AKA, if an AUTHENTICATION REJECT comes without integrity protection and neither T3516 nor T3520 is running, the UE discards it. -/
abbrev discardsReject : Rule (Step (gets authenticationRejectName)) where
  sources := [⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase discardsRejectCases
  demands x := x.done = true
  respected := { facts := [(byMethod fiveGAka, true), (integrityProtected, false), (runs t3516, false), (runs t3520, false)], deed := ignores theMessage, done := true }
  broken := { facts := [(byMethod fiveGAka, true), (integrityProtected, false), (runs t3516, false), (runs t3520, false)], deed := ignores theMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardsReject.watch : Watch discardsReject where read := commonAbout (discardsRejectCases.flatMap (·.2.2)) isUe (gets authenticationRejectName)

/-- The same, and what is not done. -/
def doesNotActOnDiscardedCases : List StepCase :=
  [([byMethod fiveGAka], [integrityProtected, runs t3516, runs t3520], [aborts anyProcedure, enters deregistered, deletes suciItem, startsRandom t3247, setsUpdateStatus roamingNotAllowed, deletes guti5g, deletes taiList, deletes lastTai, deletes ngKsi, (setsUpdateStatus roamingNotAllowed).over .gpp, (deletes guti5g).over .gpp, (deletes taiList).over .gpp, (deletes lastTai).over .gpp, (deletes ngKsi).over .gpp, (setsUpdateStatus roamingNotAllowed).over .non, (deletes guti5g).over .non, (deletes taiList).over .non, (deletes lastTai).over .non, (deletes ngKsi).over .non, invalidates usimWhole, invalidates subscriberEntry])]

/-- The UE does nothing of what an AUTHENTICATION REJECT asks upon one that it discards. -/
abbrev doesNotActOnDiscarded : Rule (Step (gets authenticationRejectName)) where
  sources := [⟨"24.501", "5.4.1.3.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase doesNotActOnDiscardedCases
  demands x := x.done = false
  respected := { facts := [(byMethod fiveGAka, true), (integrityProtected, false), (runs t3516, false), (runs t3520, false)], deed := aborts anyProcedure, done := false }
  broken := { facts := [(byMethod fiveGAka, true), (integrityProtected, false), (runs t3516, false), (runs t3520, false)], deed := aborts anyProcedure, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def doesNotActOnDiscarded.watch : Watch doesNotActOnDiscarded where read := commonAbout (doesNotActOnDiscardedCases.flatMap (·.2.2)) isUe (gets authenticationRejectName)

/-- The same, and the option. -/
def mayBarAtDiscardCases : List StepCase :=
  [([byMethod fiveGAka], [integrityProtected, runs t3516, runs t3520], [performs rrcRelease, barsCell])]

/-- The UE may then request RRC to locally release the RRC connection and treat the active cell as barred. -/
abbrev mayBarAtDiscard : Rule (Step (gets authenticationRejectName)) where
  sources := [⟨"24.501", "5.4.1.3.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayBarAtDiscardCases
  demands x := x.done = true
  respected := { facts := [(byMethod fiveGAka, true), (integrityProtected, false), (runs t3516, false), (runs t3520, false)], deed := performs rrcRelease, done := true }
  broken := { facts := [(byMethod fiveGAka, true), (integrityProtected, false), (runs t3516, false), (runs t3520, false)], deed := performs rrcRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayBarAtDiscard.watch : Watch mayBarAtDiscard where read := commonAbout (mayBarAtDiscardCases.flatMap (·.2.2)) isUe (gets authenticationRejectName)

/-! ## With integrity protection, or T3245 in use -/

/-- The method, the procedure, and what is forgotten. -/
def forgetsAtRejectCases : List StepCase :=
  trustedReject.flatMap (fun (so, no) =>
  [(so, no, [setsUpdateStatus roamingNotAllowed, deletes guti5g, deletes taiList, deletes lastTai, deletes ngKsi]),
   (so ++ [byMethod fiveGAka], no, [deletes equivalentPlmns, deletes equivalentSnpns]),
   (so ++ [byMethod fiveGAka, during aRegistration], no, [resets registrationCounter]),
   (so ++ [byMethod fiveGAka, during aService], no, [resets serviceCounter]),
   (so ++ [singleRegistration], no ++ [byMethod otherMethod], [asAuthenticationReject emmParameters, asAuthenticationReject guti4g, asAuthenticationReject epsLastTai, asAuthenticationReject epsTaiList, asAuthenticationReject eKsi])])

/-- If the AUTHENTICATION REJECT was successfully integrity checked or the UE is configured to use T3245, the UE sets the update status to 5U3 ROAMING NOT ALLOWED and deletes the stored 5G-GUTI, TAI list, last visited registered TAI and ngKSI; in 5G AKA also the lists of equivalent PLMNs and SNPNs, if any, and it resets the registration attempt counter or the service request attempt counter if the authentication was initiated as part of such a procedure. In single-registration mode, it handles the EMM parameters, 4G-GUTI, last visited registered TAI, TAI list and eKSI as 24.301 says for an authentication not accepted. -/
abbrev forgetsAtReject : Rule (Step (gets authenticationRejectName)) where
  sources := [⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forgetsAtRejectCases
  demands x := x.done = true
  respected := { facts := [(integrityProtected, true), (actsForN5gc, false), (actsForAun3, false)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(integrityProtected, true), (actsForN5gc, false), (actsForAun3, false)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgetsAtReject.watch : Watch forgetsAtReject where read := commonAbout (forgetsAtRejectCases.flatMap (·.2.2)) isUe (gets authenticationRejectName)

/-- The network, the method, the support, and what is invalid. -/
def invalidatesAtRejectCases : List StepCase :=
  trustedReject.flatMap (fun (so, no) =>
  [(so, no ++ [snpnMode, byMethod otherMethod], [invalidates usimWhole]),
   (so ++ [singleRegistration], no ++ [byMethod otherMethod], [invalidates usimForNonEps]),
   (so ++ [snpnMode], no ++ [inOnboarding, supportsCredentialsHolder, supportsEquivalentSnpns], [invalidates subscriberEntry]),
   (so ++ [snpnMode, supportsCredentialsHolder], no ++ [inOnboarding, byMethod fiveGAka], [invalidates subscriberEntry]),
   (so ++ [snpnMode, supportsEquivalentSnpns], no ++ [inOnboarding, byMethod fiveGAka], [invalidates subscriberEntry]),
   (so ++ [snpnMode, byMethod fiveGAka, supportsCredentialsHolder], no ++ [inOnboarding], [invalidates subscriberEntryFor3gpp]),
   (so ++ [snpnMode, byMethod fiveGAka, supportsEquivalentSnpns], no ++ [inOnboarding], [invalidates subscriberEntryFor3gpp]),
   (so ++ [snpnMode, byMethod fiveGAka], no ++ [inOnboarding, supportsCredentialsHolder, supportsEquivalentSnpns], [invalidates usimForSnpn]),
   (so ++ [snpnMode, byMethod eapAkaPrime], no ++ [inOnboarding, supportsCredentialsHolder, supportsEquivalentSnpns], [invalidates usimForSnpn]),
   (so ++ [snpnMode, byMethod fiveGAka, supportsCredentialsHolder], no ++ [inOnboarding], [invalidates usimForEntry]),
   (so ++ [snpnMode, byMethod fiveGAka, supportsEquivalentSnpns], no ++ [inOnboarding], [invalidates usimForEntry]),
   (so ++ [snpnMode, byMethod eapAkaPrime, supportsCredentialsHolder], no ++ [inOnboarding], [invalidates usimForEntry]),
   (so ++ [snpnMode, byMethod eapAkaPrime, supportsEquivalentSnpns], no ++ [inOnboarding], [invalidates usimForEntry])])

/-- It considers as invalid: in case of PLMN, the USIM; in case of SNPN, if it is neither registered nor registering for onboarding services, the selected entry of the "list of subscriber data" (in 5G AKA, only for 3GPP access if it supports a credentials holder or equivalent SNPNs), and with EAP-AKA' and 5G AKA the USIM, for the current SNPN or, with such a support, for the entry; in single-registration mode, the USIM for non-EPS services. -/
abbrev invalidatesAtReject : Rule (Step (gets authenticationRejectName)) where
  sources := [⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase invalidatesAtRejectCases
  demands x := x.done = true
  respected := { facts := [(integrityProtected, true), (actsForN5gc, false), (actsForAun3, false), (snpnMode, false), (byMethod otherMethod, false)], deed := invalidates usimWhole, done := true }
  broken := { facts := [(integrityProtected, true), (actsForN5gc, false), (actsForAun3, false), (snpnMode, false), (byMethod otherMethod, false)], deed := invalidates usimWhole, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invalidatesAtReject.watch : Watch invalidatesAtReject where read := commonAbout (invalidatesAtRejectCases.flatMap (·.2.2)) isUe (gets authenticationRejectName)

/-- The network, and the counter. -/
def countsAtRejectCases : List StepCase :=
  trustedReject.flatMap (fun (so, no) =>
  [(so, no ++ [inOnboarding, snpnMode, byMethod otherMethod], [setsToMaximum usimCounter, setsToMaximum usimCounterNon3gpp]),
   (so ++ [maintainsCounters], no ++ [inOnboarding, snpnMode, byMethod otherMethod], [setsToMaximum nonGprsCounter]),
   (so ++ [snpnMode], no ++ [inOnboarding], [setsToMaximum entryCounter, setsToMaximum entryCounterNon3gpp]),
   (so ++ [inOnboarding], no, [setsToMaximum snpnCounterAny])])

/-- It sets to their maximum value the counters for the events of an invalid SIM/USIM, for GPRS services, for 5GS services over non-3GPP access and, if maintained, for non-GPRS services, in case of PLMN; the two counters for the events of an invalid entry in case of SNPN; the SNPN-specific attempt counter if it is registered or registering for onboarding services. -/
abbrev countsAtReject : Rule (Step (gets authenticationRejectName)) where
  sources := [⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase countsAtRejectCases
  demands x := x.done = true
  respected := { facts := [(integrityProtected, true), (actsForN5gc, false), (actsForAun3, false), (inOnboarding, false), (snpnMode, false), (byMethod otherMethod, false)], deed := setsToMaximum usimCounter, done := true }
  broken := { facts := [(integrityProtected, true), (actsForN5gc, false), (actsForAun3, false), (inOnboarding, false), (snpnMode, false), (byMethod otherMethod, false)], deed := setsToMaximum usimCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsAtReject.watch : Watch countsAtReject where read := commonAbout (countsAtRejectCases.flatMap (·.2.2)) isUe (gets authenticationRejectName)

/-- The protection, the counter, and what follows; without protection, the UE then also forgets what it holds. -/
def leavesOnboardingSnpnCases : List StepCase :=
  trustedReject.flatMap (fun (so, no) =>
  [(so ++ [inOnboarding], no, [stores snpnPermanentlyOnboarding, enters plmnSearch, performs snpnSelectionAny])]) ++
  untrustedReject.flatMap (fun (so, no) =>
  [(so ++ [inOnboarding], no ++ [belowMaximum], [stores snpnPermanentlyOnboarding, enters plmnSearch, performs snpnSelectionAny, setsUpdateStatus roamingNotAllowed, deletes guti5g, deletes taiList, deletes lastTai, deletes ngKsi])])

/-- A UE that is registered or registering for onboarding services in SNPN stores the SNPN identity in the "permanently forbidden SNPNs for onboarding services in SNPN" list, enters 5GMM-DEREGISTERED.PLMN-SEARCH and performs an SNPN selection or an SNPN selection for onboarding services, if the message was integrity checked or the UE uses T3245, or if the SNPN-specific attempt counter has reached its maximum value. -/
abbrev leavesOnboardingSnpn : Rule (Step (gets authenticationRejectName)) where
  sources := [⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase leavesOnboardingSnpnCases
  demands x := x.done = true
  respected := { facts := [(integrityProtected, true), (inOnboarding, true), (actsForN5gc, false), (actsForAun3, false)], deed := stores snpnPermanentlyOnboarding, done := true }
  broken := { facts := [(integrityProtected, true), (inOnboarding, true), (actsForN5gc, false), (actsForAun3, false)], deed := stores snpnPermanentlyOnboarding, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesOnboardingSnpn.watch : Watch leavesOnboardingSnpn where read := commonAbout (leavesOnboardingSnpnCases.flatMap (·.2.2)) isUe (gets authenticationRejectName)

/-- The situation of the UE, and what is not done. -/
def excludesAtRejectCases : List StepCase :=
  handledReject.flatMap (fun (so, no) =>
  [(so, no ++ [inOnboarding], [stores snpnPermanentlyOnboarding, setsToMaximum snpnCounterAny, increments snpnCounterAny]),
   (so ++ [inOnboarding], no, [invalidates subscriberEntry, invalidates subscriberEntryFor3gpp, invalidates (lasting subscriberEntry), invalidates (lasting subscriberEntryFor3gpp), invalidates (lasting subscriberEntryForNon3gpp), invalidates usimForSnpn, invalidates usimForEntry, invalidates (lasting usimForSnpnOver3gpp), invalidates (lasting usimForSnpnOverNon3gpp), invalidates (lasting usimForEntryOver3gpp), setsToMaximum entryCounter, setsToMaximum entryCounterNon3gpp]),
   (so, no ++ [snpnMode], [invalidates subscriberEntry, invalidates subscriberEntryFor3gpp, invalidates (lasting subscriberEntry), invalidates (lasting subscriberEntryFor3gpp), invalidates (lasting subscriberEntryForNon3gpp), invalidates usimForSnpn, invalidates usimForEntry, invalidates (lasting usimForSnpnOver3gpp), invalidates (lasting usimForSnpnOverNon3gpp), invalidates (lasting usimForEntryOver3gpp), setsToMaximum entryCounter, setsToMaximum entryCounterNon3gpp]),
   (so ++ [snpnMode], no ++ [actsForN5gc, actsForAun3], [invalidates usimWhole, invalidates (lasting usimFor5gsOver3gpp), invalidates (lasting usimFor5gsOverNon3gpp), setsToMaximum usimCounter, setsToMaximum usimCounterNon3gpp])])

/-- The UE does not leave the SNPN for onboarding services nor count for it unless it is registered or registering for them; when it is, it considers no entry of the "list of subscriber data" as invalid and does not count for it. In case of PLMN, it does nothing of what is asked in case of SNPN, and conversely. -/
abbrev excludesAtReject : Rule (Step (gets authenticationRejectName)) where
  sources := [⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.3.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase excludesAtRejectCases
  demands x := x.done = false
  respected := { facts := [(byMethod fiveGAka, false), (inOnboarding, false)], deed := stores snpnPermanentlyOnboarding, done := false }
  broken := { facts := [(byMethod fiveGAka, false), (inOnboarding, false)], deed := stores snpnPermanentlyOnboarding, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludesAtReject.watch : Watch excludesAtReject where read := commonAbout (excludesAtRejectCases.flatMap (·.2.2)) isUe (gets authenticationRejectName)

/-! ## Without integrity protection, and T3245 not in use -/

/-- The access, the counter, and what follows. -/
def delaysAfterRejectCases : List StepCase :=
  untrustedReject.flatMap (fun (so, no) =>
  [(so, no ++ [runs t3247], [startsRandom t3247]),
   (so ++ [over .gpp, (belowMaximum).over .gpp], no ++ [inOnboarding, snpnMode, byMethod otherMethod], [proceedsAs itemPlmn3gpp]),
   (so ++ [over .gpp, (belowMaximum).over .gpp, snpnMode], no ++ [inOnboarding], [proceedsAs itemSnpn3gpp]),
   (so ++ [over .non, (belowMaximum).over .non], no ++ [inOnboarding, snpnMode, byMethod otherMethod], [proceedsAs itemPlmnNon3gpp]),
   (so ++ [over .non, (belowMaximum).over .non, snpnMode], no ++ [inOnboarding], [proceedsAs itemSnpnNon3gpp]),
   (so ++ [inOnboarding, belowMaximum], no, [increments snpnCounterAny])]) ++
  [([actsForN5gc, eapIs eapFailure], [runs t3247, byMethod fiveGAka], [startsRandom t3247]),
   ([actsForAun3, eapIs eapFailure], [runs t3247, byMethod fiveGAka], [startsRandom t3247]),
   ([actsForN5gc, eapIs eapFailure, (belowMaximum).over .non], [byMethod fiveGAka], [proceedsAs itemPlmnNon3gpp]),
   ([actsForAun3, eapIs eapFailure, (belowMaximum).over .non], [byMethod fiveGAka], [proceedsAs itemPlmnNon3gpp])]

/-- Without integrity protection and without T3245 in use, the UE starts T3247 with a random value between 30 and 60 minutes, if it is not running. If the counter for the access has not reached its maximum value, it proceeds as 5.3.20 says for 5GMM cause #3, or for onboarding services increments the SNPN-specific attempt counter. A gateway for an N5GC or AUN3 device does this in each case, with the counter for non-3GPP access. -/
abbrev delaysAfterReject : Rule (Step (gets authenticationRejectName)) where
  sources := [⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.3.5"⟩, ⟨"24.501", "5.4.1.2.3B.1"⟩, ⟨"24.501", "5.4.1.2.3C.1"⟩]
  strength := .must
  actors := ["UE", "W-AGF", "5G-RG"]
  applies x := x.inCase delaysAfterRejectCases
  demands x := x.done = true
  respected := { facts := [(integrityProtected, false), (usesT3245, false), (byMethod fiveGAka, false), (actsForN5gc, false), (actsForAun3, false), (runs t3247, false)], deed := startsRandom t3247, done := true }
  broken := { facts := [(integrityProtected, false), (usesT3245, false), (byMethod fiveGAka, false), (actsForN5gc, false), (actsForAun3, false), (runs t3247, false)], deed := startsRandom t3247, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delaysAfterReject.watch : Watch delaysAfterReject where read := commonAbout (delaysAfterRejectCases.flatMap (·.2.2)) isUe (gets authenticationRejectName)

/-- The access, and what is forgotten and counted. -/
def forgetsForAccessCases : List StepCase :=
  untrustedReject.flatMap (fun (so, no) =>
  [(so ++ [over .gpp], no ++ [inOnboarding, (belowMaximum).over .gpp], [(setsUpdateStatus roamingNotAllowed).over .gpp, (deletes guti5g).over .gpp, (deletes taiList).over .gpp, (deletes lastTai).over .gpp, (deletes ngKsi).over .gpp]),
   (so ++ [over .non], no ++ [inOnboarding, (belowMaximum).over .non], [(setsUpdateStatus roamingNotAllowed).over .non, (deletes guti5g).over .non, (deletes taiList).over .non, (deletes lastTai).over .non, (deletes ngKsi).over .non]),
   (so ++ [over .gpp, singleRegistration], no ++ [inOnboarding, (belowMaximum).over .gpp, byMethod otherMethod], [asAuthenticationReject guti4g, asAuthenticationReject epsTaiList, asAuthenticationReject eKsi]),
   (so ++ [over .gpp], no ++ [inOnboarding, (belowMaximum).over .gpp, snpnMode, byMethod otherMethod], [setsToMaximum usimCounter]),
   (so ++ [over .gpp, maintainsCounters], no ++ [inOnboarding, (belowMaximum).over .gpp, snpnMode, byMethod otherMethod], [setsToMaximum nonGprsCounter]),
   (so ++ [over .gpp, snpnMode], no ++ [inOnboarding, (belowMaximum).over .gpp], [setsToMaximum entryCounter]),
   (so ++ [over .non], no ++ [inOnboarding, (belowMaximum).over .non, snpnMode, byMethod otherMethod], [setsToMaximum usimCounterNon3gpp]),
   (so ++ [over .non, snpnMode], no ++ [inOnboarding, (belowMaximum).over .non], [setsToMaximum entryCounterNon3gpp])]) ++
  [([actsForN5gc, eapIs eapFailure], [(belowMaximum).over .non, byMethod fiveGAka], [setsUpdateStatus roamingNotAllowed, deletes guti5g, deletes taiList, deletes lastTai, deletes ngKsi]),
   ([actsForAun3, eapIs eapFailure], [(belowMaximum).over .non, byMethod fiveGAka], [setsUpdateStatus roamingNotAllowed, deletes guti5g, deletes taiList, deletes lastTai, deletes ngKsi])]

/-- Otherwise, if the counter has reached its maximum value, the UE sets the update status to 5U3 ROAMING NOT ALLOWED and deletes the stored 5G-GUTI, TAI list, last visited registered TAI and ngKSI, for the access of the message only; for 3GPP access in single-registration mode, it handles the 4G-GUTI, TAI list and eKSI as 24.301 says for an authentication not accepted. It sets the counters for the events of an invalid USIM or entry over this access to their maximum value. A gateway for an N5GC or AUN3 device sets the update status and deletes the same. -/
abbrev forgetsForAccess : Rule (Step (gets authenticationRejectName)) where
  sources := [⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.3.5"⟩, ⟨"24.501", "5.4.1.2.3B.1"⟩, ⟨"24.501", "5.4.1.2.3C.1"⟩]
  strength := .must
  actors := ["UE", "W-AGF", "5G-RG"]
  applies x := x.inCase forgetsForAccessCases
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (integrityProtected, false), (usesT3245, false), (byMethod fiveGAka, false), (actsForN5gc, false), (actsForAun3, false), (inOnboarding, false), ((belowMaximum).over .gpp, false)], deed := (setsUpdateStatus roamingNotAllowed).over .gpp, done := true }
  broken := { facts := [(over .gpp, true), (integrityProtected, false), (usesT3245, false), (byMethod fiveGAka, false), (actsForN5gc, false), (actsForAun3, false), (inOnboarding, false), ((belowMaximum).over .gpp, false)], deed := (setsUpdateStatus roamingNotAllowed).over .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgetsForAccess.watch : Watch forgetsForAccess where read := commonAbout (forgetsForAccessCases.flatMap (·.2.2)) isUe (gets authenticationRejectName)

/-- The access, the network, the method, and what is invalid. -/
def invalidatesForAccessCases : List StepCase :=
  untrustedReject.flatMap (fun (so, no) =>
  [(so ++ [over .gpp], no ++ [inOnboarding, (belowMaximum).over .gpp, snpnMode, byMethod otherMethod], [invalidates (lasting usimFor5gsOver3gpp), invalidates (lasting usimForNonEps)]),
   (so ++ [over .gpp, singleRegistration], no ++ [inOnboarding, (belowMaximum).over .gpp, byMethod otherMethod], [invalidates (lasting usimForNonEps)]),
   (so ++ [over .non], no ++ [inOnboarding, (belowMaximum).over .non, snpnMode, byMethod otherMethod], [invalidates (lasting usimFor5gsOverNon3gpp)]),
   (so ++ [over .gpp, snpnMode], no ++ [inOnboarding, (belowMaximum).over .gpp, supportsCredentialsHolder, supportsEquivalentSnpns], [invalidates (lasting subscriberEntryFor3gpp)]),
   (so ++ [over .gpp, snpnMode, supportsCredentialsHolder], no ++ [inOnboarding, (belowMaximum).over .gpp, byMethod otherMethod], [invalidates (lasting subscriberEntryFor3gpp)]),
   (so ++ [over .gpp, snpnMode, supportsEquivalentSnpns], no ++ [inOnboarding, (belowMaximum).over .gpp, byMethod otherMethod], [invalidates (lasting subscriberEntryFor3gpp)]),
   (so ++ [over .gpp, snpnMode, supportsCredentialsHolder, byMethod otherMethod], no ++ [inOnboarding, (belowMaximum).over .gpp], [invalidates (lasting subscriberEntry)]),
   (so ++ [over .gpp, snpnMode, supportsEquivalentSnpns, byMethod otherMethod], no ++ [inOnboarding, (belowMaximum).over .gpp], [invalidates (lasting subscriberEntry)]),
   (so ++ [over .gpp, snpnMode, byMethod fiveGAka], no ++ [inOnboarding, (belowMaximum).over .gpp], [invalidates (lasting usimForSnpnOver3gpp)]),
   (so ++ [over .gpp, snpnMode, byMethod eapAkaPrime], no ++ [inOnboarding, (belowMaximum).over .gpp, supportsCredentialsHolder, supportsEquivalentSnpns], [invalidates (lasting usimForSnpnOver3gpp)]),
   (so ++ [over .gpp, snpnMode, byMethod eapAkaPrime, supportsCredentialsHolder], no ++ [inOnboarding, (belowMaximum).over .gpp], [invalidates (lasting usimForEntryOver3gpp)]),
   (so ++ [over .gpp, snpnMode, byMethod eapAkaPrime, supportsEquivalentSnpns], no ++ [inOnboarding, (belowMaximum).over .gpp], [invalidates (lasting usimForEntryOver3gpp)]),
   (so ++ [over .non, snpnMode], no ++ [inOnboarding, (belowMaximum).over .non], [invalidates (lasting subscriberEntryForNon3gpp)]),
   (so ++ [over .non, snpnMode, byMethod fiveGAka], no ++ [inOnboarding, (belowMaximum).over .non], [invalidates (lasting usimForSnpnOverNon3gpp)]),
   (so ++ [over .non, snpnMode, byMethod eapAkaPrime], no ++ [inOnboarding, (belowMaximum).over .non], [invalidates (lasting usimForSnpnOverNon3gpp)])]) ++
  [([actsForN5gc, eapIs eapFailure], [(belowMaximum).over .non, byMethod fiveGAka], [invalidates (lasting usimFor5gsOverNon3gpp)]),
   ([actsForAun3, eapIs eapFailure], [(belowMaximum).over .non, byMethod fiveGAka], [invalidates (lasting usimFor5gsOverNon3gpp)])]

/-- In this case, it considers as invalid for the access of the message: in case of PLMN, the USIM for 5GS services, over 3GPP access also for non-EPS services; in case of SNPN, the selected entry of the "list of subscriber data" (with an EAP method other than EAP-AKA' and EAP-TLS and a support of a credentials holder or equivalent SNPNs, the text does not say "for 3GPP access"), and with EAP-AKA' and 5G AKA the USIM for the current SNPN or, with EAP-AKA' and such a support, for the entry; over 3GPP access in single-registration mode, the USIM for non-EPS services. For a gateway of an N5GC or AUN3 device: the USIM for 5GS services via non-3GPP access. -/
abbrev invalidatesForAccess : Rule (Step (gets authenticationRejectName)) where
  sources := [⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.3.5"⟩, ⟨"24.501", "5.4.1.2.3B.1"⟩, ⟨"24.501", "5.4.1.2.3C.1"⟩]
  strength := .must
  actors := ["UE", "W-AGF", "5G-RG"]
  applies x := x.inCase invalidatesForAccessCases
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (integrityProtected, false), (usesT3245, false), (byMethod fiveGAka, false), (actsForN5gc, false), (actsForAun3, false), (inOnboarding, false), ((belowMaximum).over .gpp, false), (snpnMode, false), (byMethod otherMethod, false)], deed := invalidates (lasting usimFor5gsOver3gpp), done := true }
  broken := { facts := [(over .gpp, true), (integrityProtected, false), (usesT3245, false), (byMethod fiveGAka, false), (actsForN5gc, false), (actsForAun3, false), (inOnboarding, false), ((belowMaximum).over .gpp, false), (snpnMode, false), (byMethod otherMethod, false)], deed := invalidates (lasting usimFor5gsOver3gpp), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def invalidatesForAccess.watch : Watch invalidatesForAccess where read := commonAbout (invalidatesForAccessCases.flatMap (·.2.2)) isUe (gets authenticationRejectName)

/-- The protection, the access, the counter, and what is not done. -/
def keepsOtherAccessCases : List StepCase :=
  untrustedReject.flatMap (fun (so, no) =>
  [(so, no, [invalidates usimWhole, invalidates subscriberEntry, invalidates subscriberEntryFor3gpp, invalidates usimForSnpn, invalidates usimForEntry, invalidates usimForNonEps]),
   (so ++ [over .gpp], no ++ [over .non], [invalidates (lasting usimFor5gsOverNon3gpp), invalidates (lasting subscriberEntryForNon3gpp), invalidates (lasting usimForSnpnOverNon3gpp), setsToMaximum usimCounterNon3gpp, setsToMaximum entryCounterNon3gpp]),
   (so ++ [over .non], no ++ [over .gpp], [invalidates (lasting usimFor5gsOver3gpp), invalidates (lasting subscriberEntryFor3gpp), invalidates (lasting subscriberEntry), invalidates (lasting usimForSnpnOver3gpp), invalidates (lasting usimForEntryOver3gpp), invalidates (lasting usimForNonEps), setsToMaximum usimCounter, setsToMaximum nonGprsCounter, setsToMaximum entryCounter]),
   (so ++ [over .gpp], no ++ [over .non, inOnboarding], [(setsUpdateStatus roamingNotAllowed).over .non, (deletes guti5g).over .non, (deletes taiList).over .non, (deletes lastTai).over .non, (deletes ngKsi).over .non]),
   (so ++ [over .non], no ++ [over .gpp, inOnboarding], [(setsUpdateStatus roamingNotAllowed).over .gpp, (deletes guti5g).over .gpp, (deletes taiList).over .gpp, (deletes lastTai).over .gpp, (deletes ngKsi).over .gpp]),
   (so ++ [over .gpp, (belowMaximum).over .gpp], no, [invalidates (lasting usimFor5gsOver3gpp), invalidates (lasting subscriberEntryFor3gpp), invalidates (lasting subscriberEntry), invalidates (lasting usimForSnpnOver3gpp), invalidates (lasting usimForEntryOver3gpp), invalidates (lasting usimForNonEps), setsToMaximum usimCounter, setsToMaximum nonGprsCounter, setsToMaximum entryCounter]),
   (so ++ [over .non, (belowMaximum).over .non], no, [invalidates (lasting usimFor5gsOverNon3gpp), invalidates (lasting subscriberEntryForNon3gpp), invalidates (lasting usimForSnpnOverNon3gpp), setsToMaximum usimCounterNon3gpp, setsToMaximum entryCounterNon3gpp]),
   (so ++ [inOnboarding, belowMaximum], no, [stores snpnPermanentlyOnboarding]),
   (so ++ [over .gpp], no ++ [(belowMaximum).over .gpp], [proceedsAs itemPlmn3gpp, proceedsAs itemSnpn3gpp]),
   (so ++ [over .non], no ++ [(belowMaximum).over .non], [proceedsAs itemPlmnNon3gpp, proceedsAs itemSnpnNon3gpp]),
   (so ++ [inOnboarding], no ++ [belowMaximum], [increments snpnCounterAny])]) ++
  trustedReject.flatMap (fun (so, no) =>
  [(so, no, [startsRandom t3247, increments snpnCounterAny, proceedsAs itemPlmn3gpp, proceedsAs itemPlmnNon3gpp, proceedsAs itemSnpn3gpp, proceedsAs itemSnpnNon3gpp, invalidates (lasting usimFor5gsOver3gpp), invalidates (lasting subscriberEntryFor3gpp), invalidates (lasting subscriberEntry), invalidates (lasting usimForSnpnOver3gpp), invalidates (lasting usimForEntryOver3gpp), invalidates (lasting usimForNonEps), invalidates (lasting usimFor5gsOverNon3gpp), invalidates (lasting subscriberEntryForNon3gpp), invalidates (lasting usimForSnpnOverNon3gpp)])]) ++
  [([runs t3247], [], [startsRandom t3247])]

/-- Without integrity protection and without T3245 in use, the UE considers nothing as invalid until an expiry of T3245, nothing as long as the counter is below its maximum value, and leaves the other access as it is. With integrity protection or T3245 in use, it does not start T3247 nor act on one access only; nor does it start T3247 when it runs. -/
abbrev keepsOtherAccess : Rule (Step (gets authenticationRejectName)) where
  sources := [⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.3.5"⟩, ⟨"24.501", "5.4.1.2.3B.1"⟩, ⟨"24.501", "5.4.1.2.3C.1"⟩]
  strength := .must
  actors := ["UE", "W-AGF", "5G-RG"]
  applies x := x.inCase keepsOtherAccessCases
  demands x := x.done = false
  respected := { facts := [(integrityProtected, false), (usesT3245, false), (byMethod fiveGAka, false), (actsForN5gc, false), (actsForAun3, false)], deed := invalidates usimWhole, done := false }
  broken := { facts := [(integrityProtected, false), (usesT3245, false), (byMethod fiveGAka, false), (actsForN5gc, false), (actsForAun3, false)], deed := invalidates usimWhole, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsOtherAccess.watch : Watch keepsOtherAccess where read := commonAbout (keepsOtherAccessCases.flatMap (·.2.2)) isUe (gets authenticationRejectName)

/-! ## The invalidity ends -/

/-- What is invalid, and one of the events that end it. After an AUTHENTICATION REJECT without integrity protection, T3245 ends nothing. -/
def invalidityEnds : List (List String × List Act) :=
  [([usimWhole, usimForEntry], [isOff, uiccRemoved, expires t3245]),
   ([lasting usimFor5gsOver3gpp, lasting usimFor5gsOverNon3gpp, lasting usimForNonEps, lasting usimForSnpnOver3gpp, lasting usimForSnpnOverNon3gpp, lasting usimForEntryOver3gpp], [isOff, uiccRemoved]),
   ([lasting subscriberEntry, lasting subscriberEntryFor3gpp, lasting subscriberEntryForNon3gpp], [isOff, subscriberDataUpdated])]

/-- The UE considers the USIM, or the USIM for the selected entry, as invalid until switching off, the UICC containing the USIM is removed or T3245 expires. After an AUTHENTICATION REJECT without integrity protection, it considers the USIM as invalid until switching off or the UICC is removed, the entry of the "list of subscriber data" until it is switched off or the entry is updated. -/
abbrev staysInvalidAfterReject : Rule Revalidation where
  sources := [⟨"24.501", "5.4.1.2.2.11"⟩, ⟨"24.501", "5.4.1.2.3.1"⟩, ⟨"24.501", "5.4.1.2.3A.1"⟩, ⟨"24.501", "5.4.1.2.3B.1"⟩, ⟨"24.501", "5.4.1.2.3C.1"⟩, ⟨"24.501", "5.4.1.3.5"⟩]
  strength := .must
  actors := ["UE", "W-AGF", "5G-RG"]
  applies x := ∃ r ∈ invalidityEnds, x.item ∈ r.1
  demands x := ∀ r ∈ invalidityEnds, x.item ∈ r.1 → ∃ e ∈ r.2, e ∈ x.since
  respected := ⟨usimWhole, [isOff]⟩
  broken := ⟨lasting usimForNonEps, [expires t3245]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def staysInvalidAfterReject.watch : Watch staysInvalidAfterReject where read := revalidations

end FiveG.Nas
