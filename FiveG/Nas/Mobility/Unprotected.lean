import FiveG.Nas.Mobility.Vocabulary

/-! Requirements for a UE receiving reject messages without integrity protection (24.501 5.3.20). -/
namespace FiveG.Nas

def maintainsPlmnCountersCases : List StepCase :=
  [([], [usesT3245, snpnMode], [keepsPlmnCounters, keepsCountersStored]),
   ([supportsNon3gppAccess], [usesT3245, snpnMode], [keepsNon3gppCounters]),
   ([supportsMint], [usesT3245, snpnMode], [keepsDisasterCounters]),
   ([supportsNonEps], [usesT3245], [keepsNonGprsCounter])]

/-- A UE not configured to use T3245 (5.3.20.1) maintains the PLMN-specific attempt counters and N1 mode attempt counters for 3GPP access and the counter of SIM/USIM invalid for GPRS services events; with non-3GPP access, those for non-3GPP access and the counter of USIM invalid over non-3GPP access events; with MINT, attempt counters for the UE determined PLMN with disaster condition; with non-EPS services, the counter of SIM/USIM invalid for non-GPRS services events; all in non-volatile memory, with maxima of 10 or less. -/
abbrev maintainsPlmnCounters : Rule (Step counterMoment) where
  sources := [⟨"24.501", "5.3.20.1"⟩, ⟨"24.501", "5.3.20.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase maintainsPlmnCountersCases
  demands x := x.done = true
  respected := { facts := [(usesT3245, false), (snpnMode, false)], deed := keepsPlmnCounters, done := true }
  broken := { facts := [(usesT3245, false), (snpnMode, false)], deed := keepsPlmnCounters, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "counters show only through later choices"
def maintainsPlmnCounters.watch : Watch maintainsPlmnCounters where read := fun es => onlyAbout (maintainsPlmnCountersCases.flatMap (·.2.2)) (ueSteps counterMoment .whole es)

def maintainsSnpnEntryCountersCases : List StepCase :=
  [([snpnMode], [usesT3245], [keepsSnpnCounters, keepsCountersStored]),
   ([snpnMode, supportsSnpnOverNon3gpp], [usesT3245], [keepsSnpnNon3gppCounters])]

/-- In SNPN access operation mode, a UE not configured to use T3245 (5.3.20.1) maintains per entry of the list of subscriber data an SNPN-specific attempt counter and a counter of entry invalid events for 3GPP access, and with access to SNPN over non-3GPP access the same for non-3GPP access, in non-volatile memory with maxima of 10 or less. -/
abbrev maintainsSnpnEntryCounters : Rule (Step counterMoment) where
  sources := [⟨"24.501", "5.3.20.1"⟩, ⟨"24.501", "5.3.20.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase maintainsSnpnEntryCountersCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, true), (usesT3245, false)], deed := keepsSnpnCounters, done := true }
  broken := { facts := [(snpnMode, true), (usesT3245, false)], deed := keepsSnpnCounters, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "counters show only through later choices"
def maintainsSnpnEntryCounters.watch : Watch maintainsSnpnEntryCounters where read := fun es => onlyAbout (maintainsSnpnEntryCountersCases.flatMap (·.2.2)) (ueSteps counterMoment .whole es)

def erasesCountersWhenUiccRemovedCases : List StepCase :=
  [([], [usesT3245], [erasesCounters])]

/-- A UE not configured to use T3245 erases the attempt counters and resets the event counters when the UICC is removed, and in SNPN access operation mode also when the selected entry of the list of subscriber data is updated. -/
abbrev erasesCountersWhenUiccRemoved : Rule (Step countersErased) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.3.20.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase erasesCountersWhenUiccRemovedCases
  demands x := x.done = true
  respected := { facts := [(usesT3245, false)], deed := erasesCounters, done := true }
  broken := { facts := [(usesT3245, false)], deed := erasesCounters, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def erasesCountersWhenUiccRemoved.watch : Watch erasesCountersWhenUiccRemoved where read := fun es => onlyAbout (erasesCountersWhenUiccRemovedCases.flatMap (·.2.2)) (ueSteps countersErased .whole es)

def countersSurviveMicoCases : List StepCase :=
  [([], [usesT3245], [changesCounters])]

/-- For a UE not configured to use T3245, activating or deactivating MICO mode or power saving mode does not change the counters. -/
abbrev countersSurviveMico : Rule (Step micoOrPsmToggled) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.3.20.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase countersSurviveMicoCases
  demands x := x.done = false
  respected := { facts := [(usesT3245, false)], deed := changesCounters, done := false }
  broken := { facts := [(usesT3245, false)], deed := changesCounters, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countersSurviveMico.watch : Watch countersSurviveMico where read := fun es => onlyAbout (countersSurviveMicoCases.flatMap (·.2.2)) (ueSteps micoOrPsmToggled .whole es)

def unprotectedStopsTimersPlmnCases : List StepCase :=
  [([notProtected, plmnListedCause, runs t3510], [usesT3245, snpnMode], [stops t3510]),
   ([notProtected, plmnListedCause, runs t3517], [usesT3245, snpnMode], [stops t3517]),
   ([notProtected, plmnListedCause], [usesT3245, snpnMode, runs t3247], [startsT3247Plmn])]

/-- In a PLMN, a UE without T3245 that gets, before secure exchange, a REGISTRATION REJECT or SERVICE REJECT lacking integrity protection, with #3, #6, #7, #11, #12, #13, #15, #27, #31, #36, #62, #72, #73 or #80, stops T3510 and T3517 if they run, and starts T3247 with a random value between 30 and 60 minutes if it does not run. -/
abbrev unprotectedStopsTimersPlmn : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unprotectedStopsTimersPlmnCases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (plmnListedCause, true), ((runs t3510), true), (usesT3245, false), (snpnMode, false)], deed := stops t3510, done := true }
  broken := { facts := [(notProtected, true), (plmnListedCause, true), ((runs t3510), true), (usesT3245, false), (snpnMode, false)], deed := stops t3510, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unprotectedStopsTimersPlmn.watch : Watch unprotectedStopsTimersPlmn where read := fun es => onlyAbout (unprotectedStopsTimersPlmnCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def unprotectedStopsTimersSnpnCases : List StepCase :=
  [([notProtected, snpnMode, snpnListedCause, runs t3510], [usesT3245], [stops t3510]),
   ([notProtected, snpnMode, snpnListedCause, runs t3517], [usesT3245], [stops t3517]),
   ([notProtected, snpnMode, snpnListedCause, localizedWithPeriod], [usesT3245, runs t3247], [startsT3247InPeriod]),
   ([notProtected, snpnMode, snpnListedCause, cause3674], [usesT3245, runs t3247, localizedWithPeriod], [startsT3247Short]),
   ([notProtected, snpnMode, snpnListedCause], [usesT3245, runs t3247, localizedWithPeriod, cause3674], [startsT3247Plmn])]

/-- In an SNPN, for #3, #6, #7, #12, #13, #15, #27, #36, #72, #74 or #75, the UE stops T3510 and T3517 if they run and, if T3247 does not run, starts it: within the next valid time period of an SNPN selected for localized services that has one, and otherwise between 15 and 30 minutes for #36 and #74, between 30 and 60 minutes for the other causes. -/
abbrev unprotectedStopsTimersSnpn : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unprotectedStopsTimersSnpnCases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (snpnMode, true), (snpnListedCause, true), ((runs t3510), true), (usesT3245, false)], deed := stops t3510, done := true }
  broken := { facts := [(notProtected, true), (snpnMode, true), (snpnListedCause, true), ((runs t3510), true), (usesT3245, false)], deed := stops t3510, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unprotectedStopsTimersSnpn.watch : Watch unprotectedStopsTimersSnpn where read := fun es => onlyAbout (unprotectedStopsTimersSnpnCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def unprotectedForbidsTaOtherAccessCases : List StepCase :=
  [([notProtected, cause367, via3gpp, registeredOtherAccess], [usesT3245, snpnMode], [storesTaiForRoaming, enters limitedService, searchesOtherTa]),
   ([notProtected, cause367, registeredOtherAccess], [usesT3245, snpnMode, via3gpp], [enters limitedService]),
   ([notProtected, snpnMode, cause367, via3gpp, registeredOtherAccess], [usesT3245, onboardingNow], [storesTaiForRoaming, enters limitedService, searchesOtherTa]),
   ([notProtected, snpnMode, cause367, registeredOtherAccess], [usesT3245, via3gpp, onboardingNow], [enters limitedService])]

/-- For #3, #6 or #7 over 3GPP access, a UE already registered over the other access stores the current TAI in the list of 5GS forbidden tracking areas for roaming and memorizes why, enters 5GMM-DEREGISTERED.LIMITED-SERVICE and searches for a suitable cell in another tracking area; over non-3GPP access, it enters 5GMM-DEREGISTERED.LIMITED-SERVICE. In SNPN access operation mode, not when onboarding. -/
abbrev unprotectedForbidsTaOtherAccess : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.3.20.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unprotectedForbidsTaOtherAccessCases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause367, true), (via3gpp, true), (registeredOtherAccess, true), (usesT3245, false), (snpnMode, false)], deed := storesTaiForRoaming, done := true }
  broken := { facts := [(notProtected, true), (cause367, true), (via3gpp, true), (registeredOtherAccess, true), (usesT3245, false), (snpnMode, false)], deed := storesTaiForRoaming, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unprotectedForbidsTaOtherAccess.watch : Watch unprotectedForbidsTaOtherAccess where read := fun es => onlyAbout (unprotectedForbidsTaOtherAccessCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def mayTryOtherAccessPointNon3gppCases : List StepCase :=
  [([notProtected, cause367, registeredOtherAccess, otherAccessPointAvailable], [usesT3245, snpnMode, via3gpp], [attemptsOtherAccessPoint])]

/-- In a PLMN, rejected over non-3GPP access while registered over the other access, it may then try to register through another access point of non-3GPP access, when one is available; this case offers no attempt over the other access. -/
abbrev mayTryOtherAccessPointNon3gpp : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayTryOtherAccessPointNon3gppCases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause367, true), (registeredOtherAccess, true), (otherAccessPointAvailable, true), (usesT3245, false), (snpnMode, false), (via3gpp, false)], deed := attemptsOtherAccessPoint, done := true }
  broken := { facts := [(notProtected, true), (cause367, true), (registeredOtherAccess, true), (otherAccessPointAvailable, true), (usesT3245, false), (snpnMode, false), (via3gpp, false)], deed := attemptsOtherAccessPoint, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTryOtherAccessPointNon3gpp.watch : Watch mayTryOtherAccessPointNon3gpp where read := fun es => onlyAbout (mayTryOtherAccessPointNon3gppCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def unprotectedInvalidates3gppCases : List StepCase :=
  [([notProtected, cause367, via3gpp, gprsInvalidBelow], [usesT3245, snpnMode, registeredOtherAccess], [setsUpdateStatus roamingNotAllowed, storesStatusAs51322, dropsAccessIdentities, increments usimCounter, storesTaiForRoaming, enters limitedService, searchesOtherTa]),
   ([notProtected, snpnMode, cause367, via3gpp, entryInvalid3gppBelow], [usesT3245, registeredOtherAccess, onboardingNow], [setsUpdateStatus roamingNotAllowed, storesStatusAs51322, dropsAccessIdentities, increments entryCounter, storesTaiForRoaming, enters limitedService, searchesOtherTa]),
   ([notProtected, cause36Only, via3gpp, gprsInvalidBelow], [usesT3245, snpnMode, registeredOtherAccess], [deletes equivalentPlmnsOrSnpns]),
   ([notProtected, snpnMode, cause36Only, via3gpp, entryInvalid3gppBelow], [usesT3245, registeredOtherAccess, onboardingNow], [deletes equivalentPlmnsOrSnpns]),
   ([notProtected, cause367, via3gpp, gprsInvalidBelow, byRegistration], [usesT3245, snpnMode, registeredOtherAccess], [resets registrationCounter]),
   ([notProtected, cause367, via3gpp, gprsInvalidBelow, byService], [usesT3245, snpnMode, registeredOtherAccess], [resets serviceCounter]),
   ([notProtected, snpnMode, cause367, via3gpp, entryInvalid3gppBelow, byRegistration], [usesT3245, registeredOtherAccess, onboardingNow], [resets registrationCounter]),
   ([notProtected, snpnMode, cause367, via3gpp, entryInvalid3gppBelow, byService], [usesT3245, registeredOtherAccess, onboardingNow], [resets serviceCounter]),
   ([notProtected, cause36Only, via3gpp, gprsInvalidBelow, nonGprsInvalidBelow], [usesT3245, snpnMode, registeredOtherAccess], [increments nonGprsCounter]),
   ([notProtected, cause367, via3gpp, gprsInvalidBelow, singleRegistration], [usesT3245, snpnMode, registeredOtherAccess], [handlesEmmAs24301])]

/-- Not registered over the other access, with the counter of invalid events of the access below its maximum, for #3, #6 or #7 over 3GPP access, the UE sets 5U3 ROAMING NOT ALLOWED and stores it as 5.1.3.2.2 says, deletes the 5G-GUTI, last visited registered TAI, TAI list and ngKSI of 3GPP access, for #3 or #6 deletes the list of equivalent PLMNs or SNPNs, increments that counter, resets the attempt counter of the procedure, stores the current TAI in the list of 5GS forbidden tracking areas for roaming and memorizes why, enters 5GMM-DEREGISTERED.LIMITED-SERVICE and searches for a suitable cell in another tracking area. In a PLMN, for #3 or #6 it also increments the non-GPRS counter below its maximum, and in single-registration mode handles the EMM parameters as 24.301 says. -/
abbrev unprotectedInvalidates3gpp : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.3.20.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unprotectedInvalidates3gppCases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause367, true), (via3gpp, true), (gprsInvalidBelow, true), (usesT3245, false), (snpnMode, false), (registeredOtherAccess, false)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(notProtected, true), (cause367, true), (via3gpp, true), (gprsInvalidBelow, true), (usesT3245, false), (snpnMode, false), (registeredOtherAccess, false)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unprotectedInvalidates3gpp.watch : Watch unprotectedInvalidates3gpp where read := fun es => onlyAbout (unprotectedInvalidates3gppCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def unprotectedInvalidatesNon3gppCases : List StepCase :=
  [([notProtected, cause367, non3gppInvalidBelow], [usesT3245, snpnMode, via3gpp, registeredOtherAccess], [setsUpdateStatus roamingNotAllowed, storesStatusAs51322, dropsAccessIdentities, enters limitedService, increments non3gppInvalidCounter]),
   ([notProtected, snpnMode, cause367, entryInvalidNon3gppBelow], [usesT3245, via3gpp, registeredOtherAccess, onboardingNow], [setsUpdateStatus roamingNotAllowed, storesStatusAs51322, dropsAccessIdentities, enters limitedService, increments entryNon3gppCounter])]

/-- Over non-3GPP access, not registered over the other access, with the counter of invalid events for non-3GPP access below its maximum, for #3, #6 or #7 the UE sets 5U3 ROAMING NOT ALLOWED and stores it, deletes the 5G-GUTI, last visited registered TAI, TAI list and ngKSI of non-3GPP access, enters 5GMM-DEREGISTERED.LIMITED-SERVICE and increments that counter. -/
abbrev unprotectedInvalidatesNon3gpp : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.3.20.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unprotectedInvalidatesNon3gppCases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause367, true), (non3gppInvalidBelow, true), (usesT3245, false), (snpnMode, false), (via3gpp, false), (registeredOtherAccess, false)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(notProtected, true), (cause367, true), (non3gppInvalidBelow, true), (usesT3245, false), (snpnMode, false), (via3gpp, false), (registeredOtherAccess, false)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unprotectedInvalidatesNon3gpp.watch : Watch unprotectedInvalidatesNon3gpp where read := fun es => onlyAbout (unprotectedInvalidatesNon3gppCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def mayTryOtherAccessAfterInvalidCases : List StepCase :=
  [([notProtected, cause367, via3gpp, gprsInvalidBelow, otherAccessUsable], [usesT3245, snpnMode, registeredOtherAccess], [attemptsOverNon3gpp]),
   ([notProtected, cause367, non3gppInvalidBelow, otherAccessPointAvailable], [usesT3245, snpnMode, via3gpp, registeredOtherAccess], [attemptsOtherAccessPoint]),
   ([notProtected, cause367, non3gppInvalidBelow, otherAccessUsable], [usesT3245, snpnMode, via3gpp, registeredOtherAccess], [attemptsOver3gpp]),
   ([notProtected, snpnMode, cause367, via3gpp, entryInvalid3gppBelow, otherAccessUsable], [usesT3245, registeredOtherAccess, onboardingNow], [attemptsOverNon3gpp]),
   ([notProtected, snpnMode, cause367, entryInvalidNon3gppBelow, otherAccessUsable], [usesT3245, via3gpp, registeredOtherAccess, onboardingNow], [attemptsOver3gpp])]

/-- As an implementation option, it may then try to register: rejected over 3GPP access, over non-3GPP access when that access can be used and the USIM or selected entry is valid there; rejected over non-3GPP access, over 3GPP access on the same conditions, or, in a PLMN only, through another access point of non-3GPP access when one is available. -/
abbrev mayTryOtherAccessAfterInvalid : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.3.20.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayTryOtherAccessAfterInvalidCases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause367, true), (via3gpp, true), (gprsInvalidBelow, true), (otherAccessUsable, true), (usesT3245, false), (snpnMode, false), (registeredOtherAccess, false)], deed := attemptsOverNon3gpp, done := true }
  broken := { facts := [(notProtected, true), (cause367, true), (via3gpp, true), (gprsInvalidBelow, true), (otherAccessUsable, true), (usesT3245, false), (snpnMode, false), (registeredOtherAccess, false)], deed := attemptsOverNon3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTryOtherAccessAfterInvalid.watch : Watch mayTryOtherAccessAfterInvalid where read := fun es => onlyAbout (mayTryOtherAccessAfterInvalidCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def unprotectedOtherwiseAs551Cases : List StepCase :=
  [([notProtected, cause367, via3gpp], [usesT3245, snpnMode, registeredOtherAccess, gprsInvalidBelow], [proceedsAs551And561]),
   ([notProtected, cause367], [usesT3245, snpnMode, via3gpp, registeredOtherAccess, non3gppInvalidBelow], [proceedsAs551And561]),
   ([notProtected, snpnMode, cause367, via3gpp], [usesT3245, registeredOtherAccess, entryInvalid3gppBelow, onboardingNow], [proceedsAs551And561]),
   ([notProtected, snpnMode, cause367], [usesT3245, via3gpp, registeredOtherAccess, entryInvalidNon3gppBelow, onboardingNow], [proceedsAs551And561])]

/-- For #3, #6 or #7 with the counter of invalid events at its maximum, the UE proceeds as 5.5.1 and 5.6.1 say. -/
abbrev unprotectedOtherwiseAs551 : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.3.20.3"⟩, ⟨"24.501", "5.5.1"⟩, ⟨"24.501", "5.6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unprotectedOtherwiseAs551Cases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause367, true), (via3gpp, true), (usesT3245, false), (snpnMode, false), (registeredOtherAccess, false), (gprsInvalidBelow, false)], deed := proceedsAs551And561, done := true }
  broken := { facts := [(notProtected, true), (cause367, true), (via3gpp, true), (usesT3245, false), (snpnMode, false), (registeredOtherAccess, false), (gprsInvalidBelow, false)], deed := proceedsAs551And561, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unprotectedOtherwiseAs551.watch : Watch unprotectedOtherwiseAs551 where read := fun es => onlyAbout (unprotectedOtherwiseAs551Cases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def unprotectedAs551ForOthersCases : List StepCase :=
  [([notProtected, cause121315], [usesT3245, snpnMode], [proceedsAs551And561]),
   ([notProtected, cause27Only], [usesT3245, snpnMode], [proceedsAs551And561]),
   ([notProtected, cause72Only], [usesT3245, snpnMode], [proceedsAs551And561]),
   ([notProtected, snpnMode, cause121315], [usesT3245], [proceedsAs551And561]),
   ([notProtected, snpnMode, cause27Only], [usesT3245], [proceedsAs551And561]),
   ([notProtected, snpnMode, cause72Only], [usesT3245], [proceedsAs551And561]),
   ([notProtected, cause113673], [usesT3245, snpnMode, inHomePlmn], [proceedsAs551And561]),
   ([notProtected, cause80Only], [usesT3245, snpnMode], [proceedsAs551Only]),
   ([notProtected, snpnMode, cause367475], [usesT3245], [proceedsAs551And561]),
   ([notProtected, snpnMode, cause367, onboardingNow], [usesT3245], [proceedsAs551And561])]

/-- For #12, #13, #15, #27 and #72, and in a PLMN for #11, #36 and #73 out of its HPLMN or EHPLMN, in an SNPN for #36, #74 and #75 or #3, #6, #7 when onboarding, the UE proceeds as 5.5.1 and 5.6.1 say; for #80, as 5.5.1 says. -/
abbrev unprotectedAs551ForOthers : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.3.20.3"⟩, ⟨"24.501", "5.5.1"⟩, ⟨"24.501", "5.6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unprotectedAs551ForOthersCases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause121315, true), (usesT3245, false), (snpnMode, false)], deed := proceedsAs551And561, done := true }
  broken := { facts := [(notProtected, true), (cause121315, true), (usesT3245, false), (snpnMode, false)], deed := proceedsAs551And561, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unprotectedAs551ForOthers.watch : Watch unprotectedAs551ForOthers where read := fun es => onlyAbout (unprotectedAs551ForOthersCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def mayTryOtherAccessForAreaCases : List StepCase :=
  [([notProtected, cause121315, via3gpp, otherAccessUsable], [usesT3245, snpnMode], [attemptsOverNon3gpp]),
   ([notProtected, cause121315, otherAccessUsable], [usesT3245, snpnMode, via3gpp], [attemptsOver3gpp]),
   ([notProtected, snpnMode, cause121315, via3gpp, otherAccessUsable], [usesT3245], [attemptsOverNon3gpp]),
   ([notProtected, snpnMode, cause121315, otherAccessUsable], [usesT3245, via3gpp], [attemptsOver3gpp])]

/-- For #12, #13 or #15, the UE may try to register over the access that did not reject it, and only there: over non-3GPP access after a reject over 3GPP access, over 3GPP access after one over non-3GPP access; when that access is available, the UE is not registered there yet, and the USIM or selected entry is valid there. -/
abbrev mayTryOtherAccessForArea : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.3.20.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayTryOtherAccessForAreaCases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause121315, true), (via3gpp, true), (otherAccessUsable, true), (usesT3245, false), (snpnMode, false)], deed := attemptsOverNon3gpp, done := true }
  broken := { facts := [(notProtected, true), (cause121315, true), (via3gpp, true), (otherAccessUsable, true), (usesT3245, false), (snpnMode, false)], deed := attemptsOverNon3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTryOtherAccessForArea.watch : Watch mayTryOtherAccessForArea where read := fun es => onlyAbout (mayTryOtherAccessForAreaCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def unprotectedInHomeCases : List StepCase :=
  [([notProtected, cause113673, inHomePlmn], [usesT3245, snpnMode], [setsUpdateStatus roamingNotAllowed, storesStatusAs51322, dropsAccessIdentities, enters limitedService]),
   ([notProtected, cause113673, inHomePlmn, byRegistration], [usesT3245, snpnMode], [resets registrationCounter]),
   ([notProtected, cause113673, inHomePlmn, byService], [usesT3245, snpnMode], [resets serviceCounter]),
   ([notProtected, cause113673, inHomePlmn, via3gpp], [usesT3245, snpnMode], [deletes equivalentPlmns, storesTaiForRoaming, searchesOtherTa]),
   ([notProtected, cause11Only, inHomePlmn, via3gpp, singleRegistration], [usesT3245, snpnMode], [handlesEmmAs24301]),
   ([notProtected, cause73Only, inHomePlmn, via3gpp, singleRegistration], [usesT3245, snpnMode], [eps73])]

/-- In its HPLMN or EHPLMN, for #11, #36 or #73, the UE sets 5U3 ROAMING NOT ALLOWED and stores it, deletes the 5G-GUTI, last visited registered TAI, TAI list and ngKSI of the access, and resets the attempt counter of the procedure; over 3GPP access it also deletes the list of equivalent PLMNs, stores the current TAI in the list of 5GS forbidden tracking areas for roaming and memorizes why, enters 5GMM-DEREGISTERED.LIMITED-SERVICE and searches for a suitable cell in another tracking area; over non-3GPP access it enters 5GMM-DEREGISTERED.LIMITED-SERVICE. In single-registration mode over 3GPP access, for #11 it handles the EMM parameters as 24.301 says, and for #73 it also sets EU3 ROAMING NOT ALLOWED, deletes the 4G identities, resets the EPS attempt counter and enters EMM-DEREGISTERED. -/
abbrev unprotectedInHome : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase unprotectedInHomeCases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause113673, true), (inHomePlmn, true), (usesT3245, false), (snpnMode, false)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(notProtected, true), (cause113673, true), (inHomePlmn, true), (usesT3245, false), (snpnMode, false)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unprotectedInHome.watch : Watch unprotectedInHome where read := fun es => onlyAbout (unprotectedInHomeCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def mayTryOtherAccessInHomeCases : List StepCase :=
  [([notProtected, cause113673, inHomePlmn, via3gpp, otherAccessUsable], [usesT3245, snpnMode], [attemptsOverNon3gpp]),
   ([notProtected, cause113673, inHomePlmn, otherAccessPointAvailable], [usesT3245, snpnMode, via3gpp], [attemptsOtherAccessPoint]),
   ([notProtected, cause113673, inHomePlmn, otherAccessUsable], [usesT3245, snpnMode, via3gpp], [attemptsOver3gpp])]

/-- Then the UE may try to register: rejected over 3GPP access, over non-3GPP access when it is available, the UE is not registered there and the USIM is valid there; rejected over non-3GPP access, through another access point of non-3GPP access when one is available, whatever the state of 3GPP access, or over 3GPP access on the same three conditions. -/
abbrev mayTryOtherAccessInHome : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayTryOtherAccessInHomeCases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause113673, true), (inHomePlmn, true), (via3gpp, true), (otherAccessUsable, true), (usesT3245, false), (snpnMode, false)], deed := attemptsOverNon3gpp, done := true }
  broken := { facts := [(notProtected, true), (cause113673, true), (inHomePlmn, true), (via3gpp, true), (otherAccessUsable, true), (usesT3245, false), (snpnMode, false)], deed := attemptsOverNon3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTryOtherAccessInHome.watch : Watch mayTryOtherAccessInHome where read := fun es => onlyAbout (mayTryOtherAccessInHomeCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def countsRejectsAwayCases : List StepCase :=
  [([notProtected, cause113673, plmnCounterBelow], [usesT3245, snpnMode, inHomePlmn], [increments accessPlmnCounter]),
   ([notProtected, snpnMode, cause367475, snpnCounterBelow], [usesT3245], [increments accessSnpnCounter]),
   ([notProtected, snpnMode, cause367, onboardingNow, snpnCounterBelow], [usesT3245], [increments accessSnpnCounter])]

/-- Out of its HPLMN or EHPLMN, for #11, #36 or #73, the UE increments the PLMN-specific attempt counter of the access for the rejecting PLMN when below its maximum; in an SNPN, for #36, #74 or #75, or #3, #6, #7 when onboarding, the SNPN-specific attempt counter of the access. -/
abbrev countsRejectsAway : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.3.20.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase countsRejectsAwayCases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause113673, true), (plmnCounterBelow, true), (usesT3245, false), (snpnMode, false), (inHomePlmn, false)], deed := increments accessPlmnCounter, done := true }
  broken := { facts := [(notProtected, true), (cause113673, true), (plmnCounterBelow, true), (usesT3245, false), (snpnMode, false), (inHomePlmn, false)], deed := increments accessPlmnCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsRejectsAway.watch : Watch countsRejectsAway where read := fun es => onlyAbout (countsRejectsAwayCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def countsN1RejectsCases : List StepCase :=
  [([notProtected, cause27Only, n1CounterBelow], [usesT3245, snpnMode], [increments accessN1Counter]),
   ([notProtected, cause72Only, n1Non3gppCounterBelow], [usesT3245, snpnMode], [increments n1Non3gppCounter]),
   ([notProtected, snpnMode, cause27Only, snpnCounterBelow], [usesT3245], [increments accessSnpnCounter]),
   ([notProtected, snpnMode, cause72Only, snpnNon3gppCounterBelow], [usesT3245], [increments snpnNon3gppCounter])]

/-- For #27, the UE increments the N1 mode attempt counter of the access for the rejecting PLMN, or the SNPN-specific attempt counter of the access, when below its maximum; for #72, the one for non-3GPP access. -/
abbrev countsN1Rejects : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.3.20.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase countsN1RejectsCases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause27Only, true), (n1CounterBelow, true), (usesT3245, false), (snpnMode, false)], deed := increments accessN1Counter, done := true }
  broken := { facts := [(notProtected, true), (cause27Only, true), (n1CounterBelow, true), (usesT3245, false), (snpnMode, false)], deed := increments accessN1Counter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsN1Rejects.watch : Watch countsN1Rejects where read := fun es => onlyAbout (countsN1RejectsCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def mayDiscardCause31Or62Cases : List StepCase :=
  [([notProtected, cause31Only, supportsCiotOptimizations], [usesT3245, snpnMode], [dropsUnprotectedReject]),
   ([notProtected, cause62Only], [usesT3245, snpnMode], [dropsUnprotectedReject])]

/-- For #31 after indicating CIoT optimizations, or for #62, the UE may discard the message. -/
abbrev mayDiscardCause31Or62 : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayDiscardCause31Or62Cases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause31Only, true), (supportsCiotOptimizations, true), (usesT3245, false), (snpnMode, false)], deed := dropsUnprotectedReject, done := true }
  broken := { facts := [(notProtected, true), (cause31Only, true), (supportsCiotOptimizations, true), (usesT3245, false), (snpnMode, false)], deed := dropsUnprotectedReject, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDiscardCause31Or62.watch : Watch mayDiscardCause31Or62 where read := fun es => onlyAbout (mayDiscardCause31Or62Cases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def shouldForbidForCause31Or62Cases : List StepCase :=
  [([notProtected, cause31Only, supportsCiotOptimizations], [usesT3245, snpnMode, discardingIt], [setsUpdateStatus roamingNotAllowed, storesTaiForRoaming, searchesOtherTa]),
   ([notProtected, cause62Only], [usesT3245, snpnMode, discardingIt], [setsUpdateStatus roamingNotAllowed, storesTaiForRoaming, searchesOtherTa])]

/-- Otherwise it should set 5U3 ROAMING NOT ALLOWED, store the current TAI in the list of 5GS forbidden tracking areas for roaming and memorize why, and search for a suitable cell in another tracking area. -/
abbrev shouldForbidForCause31Or62 : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldForbidForCause31Or62Cases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause31Only, true), (supportsCiotOptimizations, true), (usesT3245, false), (snpnMode, false), (discardingIt, false)], deed := setsUpdateStatus roamingNotAllowed, done := true }
  broken := { facts := [(notProtected, true), (cause31Only, true), (supportsCiotOptimizations, true), (usesT3245, false), (snpnMode, false), (discardingIt, false)], deed := setsUpdateStatus roamingNotAllowed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldForbidForCause31Or62.watch : Watch shouldForbidForCause31Or62 where read := fun es => onlyAbout (shouldForbidForCause31Or62Cases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def storesStatusForCause31Or62Cases : List StepCase :=
  [([notProtected, cause31Only, supportsCiotOptimizations, statusSetRoamingNotAllowed], [usesT3245, snpnMode, discardingIt], [storesStatusAs51322]),
   ([notProtected, cause62Only, statusSetRoamingNotAllowed], [usesT3245, snpnMode, discardingIt], [storesStatusAs51322])]

/-- Having set 5U3 ROAMING NOT ALLOWED in this way, it stores this status as 5.1.3.2.2 says. -/
abbrev storesStatusForCause31Or62 : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.1.3.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesStatusForCause31Or62Cases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause31Only, true), (supportsCiotOptimizations, true), (statusSetRoamingNotAllowed, true), (usesT3245, false), (snpnMode, false), (discardingIt, false)], deed := storesStatusAs51322, done := true }
  broken := { facts := [(notProtected, true), (cause31Only, true), (supportsCiotOptimizations, true), (statusSetRoamingNotAllowed, true), (usesT3245, false), (snpnMode, false), (discardingIt, false)], deed := storesStatusAs51322, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesStatusForCause31Or62.watch : Watch storesStatusForCause31Or62 where read := fun es => onlyAbout (storesStatusForCause31Or62Cases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def countsDisasterRejectsCases : List StepCase :=
  [([notProtected, cause80Only, disasterCounterBelow], [usesT3245, snpnMode], [increments disasterCounter])]

/-- For #80, the UE increments the attempt counter of the rejecting PLMN for the UE determined PLMN with disaster condition when below its maximum. -/
abbrev countsDisasterRejects : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase countsDisasterRejectsCases
  demands x := x.done = true
  respected := { facts := [(notProtected, true), (cause80Only, true), (disasterCounterBelow, true), (usesT3245, false), (snpnMode, false)], deed := increments disasterCounter, done := true }
  broken := { facts := [(notProtected, true), (cause80Only, true), (disasterCounterBelow, true), (usesT3245, false), (snpnMode, false)], deed := increments disasterCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countsDisasterRejects.watch : Watch countsDisasterRejects where read := fun es => onlyAbout (countsDisasterRejectsCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def t3247ExpiryPlmnCases : List StepCase :=
  [([], [usesT3245, snpnMode], [removesUnprotectedTas, clearsNon3gppForbidden, reenablesN1Plmns, registersOrSelects, disasterAvailableAgain]),
   ([gprsInvalidBelow], [usesT3245, snpnMode], [validatesUsim3gpp]),
   ([non3gppInvalidBelow], [usesT3245, snpnMode], [validatesUsimNon3gpp]),
   ([nonGprsInvalidBelow], [usesT3245, snpnMode], [validatesNonEps]),
   ([], [usesT3245, snpnMode], [clearsExtensionButDisasterPlmn]),
   ([supportsAGbOrIu], [usesT3245, snpnMode], [t3247As24008]),
   ([supportsS1], [usesT3245, snpnMode], [t3247As24301])]

/-- When T3247 expires, out of SNPN access operation mode, a UE not using T3245 removes the tracking areas stored for rejects without integrity protection; sets the USIM valid for 5GS services over 3GPP access, over non-3GPP access, and for non-EPS services, each when its event counter is below its maximum; clears the forbidden PLMN lists and the lists of PLMNs where N1 mode is not allowed for PLMNs whose counters are above zero and below their maximum, the extension of the forbidden PLMNs for such PLMNs except the one on which it is registered for disaster roaming, whether or not it is so registered; acts as 24.008 and 24.301 say for A/Gb or Iu mode and S1 mode; registers if needed or performs PLMN selection; and considers the PLMNs whose disaster counter is so available for disaster roaming. -/
abbrev t3247ExpiryPlmn : Rule (Step (expires t3247)) where
  sources := [⟨"24.501", "5.3.20.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3247ExpiryPlmnCases
  demands x := x.done = true
  respected := { facts := [(usesT3245, false), (snpnMode, false)], deed := removesUnprotectedTas, done := true }
  broken := { facts := [(usesT3245, false), (snpnMode, false)], deed := removesUnprotectedTas, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3247ExpiryPlmn.watch : Watch t3247ExpiryPlmn where read := fun es => onlyAbout (t3247ExpiryPlmnCases.flatMap (·.2.2)) (ueSteps (expires t3247) .whole es)

def t3247ExpirySnpnCases : List StepCase :=
  [([snpnMode], [usesT3245], [removesUnprotectedTas, validatesEntries, clearsForbiddenSnpns, reenablesN1Snpns, registersOrSelects])]

/-- In SNPN access operation mode, when T3247 expires, the UE removes for each SNPN the tracking areas stored for rejects without integrity protection, sets valid for each access the entries whose counter of invalid events is below its maximum, clears the lists of forbidden SNPNs and the lists of SNPNs where N1 mode was disabled for SNPNs whose counters are above zero and below their maximum, re-enables the N1 mode capability for both accesses, and registers if needed or performs SNPN selection. -/
abbrev t3247ExpirySnpn : Rule (Step (expires t3247)) where
  sources := [⟨"24.501", "5.3.20.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3247ExpirySnpnCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, true), (usesT3245, false)], deed := removesUnprotectedTas, done := true }
  broken := { facts := [(snpnMode, true), (usesT3245, false)], deed := removesUnprotectedTas, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3247ExpirySnpn.watch : Watch t3247ExpirySnpn where read := fun es => onlyAbout (t3247ExpirySnpnCases.flatMap (·.2.2)) (ueSteps (expires t3247) .whole es)

def clearsForbiddenAtSwitchOffCases : List StepCase :=
  [([], [usesT3245, snpnMode, uiccRemovedNow], [clearsForbiddenPlmns]),
   ([snpnMode], [usesT3245], [clearsForbiddenSnpns])]

/-- For a UE not configured to use T3245: at switch off, out of SNPN access operation mode, the UE removes from the forbidden PLMNs, and from the forbidden PLMNs for non-3GPP access, each PLMN whose attempt counter of the access is above zero and below its maximum, and considers available for disaster roaming the PLMNs whose disaster counter is so; in SNPN access operation mode, at switch off or removal of the UICC, it removes from the lists of forbidden SNPNs the SNPNs whose attempt counter for the access is so. -/
abbrev clearsForbiddenAtSwitchOff : Rule (Step switchOffOrUicc) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.3.20.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase clearsForbiddenAtSwitchOffCases
  demands x := x.done = true
  respected := { facts := [(usesT3245, false), (snpnMode, false), (uiccRemovedNow, false)], deed := clearsForbiddenPlmns, done := true }
  broken := { facts := [(usesT3245, false), (snpnMode, false), (uiccRemovedNow, false)], deed := clearsForbiddenPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clearsForbiddenAtSwitchOff.watch : Watch clearsForbiddenAtSwitchOff where read := fun es => onlyAbout (clearsForbiddenAtSwitchOffCases.flatMap (·.2.2)) (ueSteps switchOffOrUicc .whole es)

def shouldClearForbiddenOnUsimRemovalCases : List StepCase :=
  [([uiccRemovedNow], [usesT3245, snpnMode], [clearsForbiddenPlmns])]

/-- Out of SNPN access operation mode, a UE not configured to use T3245, at removal of the USIM the UE should do the same for the forbidden PLMNs and disaster roaming. -/
abbrev shouldClearForbiddenOnUsimRemoval : Rule (Step switchOffOrUicc) where
  sources := [⟨"24.501", "5.3.20.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldClearForbiddenOnUsimRemovalCases
  demands x := x.done = true
  respected := { facts := [(uiccRemovedNow, true), (usesT3245, false), (snpnMode, false)], deed := clearsForbiddenPlmns, done := true }
  broken := { facts := [(uiccRemovedNow, true), (usesT3245, false), (snpnMode, false)], deed := clearsForbiddenPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldClearForbiddenOnUsimRemoval.watch : Watch shouldClearForbiddenOnUsimRemoval where read := fun es => onlyAbout (shouldClearForbiddenOnUsimRemovalCases.flatMap (·.2.2)) (ueSteps switchOffOrUicc .whole es)

def resetsCounterWhenPlmnAllowedCases : List StepCase :=
  [([], [usesT3245], [resets accessPlmnCounter])]

/-- When a PLMN leaves the forbidden PLMNs, or their extension, for the reasons of 23.122 4.4.6 or annex C, a UE not configured to use T3245 resets its PLMN-specific attempt counter. -/
abbrev resetsCounterWhenPlmnAllowed : Rule (Step plmnLeavesForbidden) where
  sources := [⟨"24.501", "5.3.20.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase resetsCounterWhenPlmnAllowedCases
  demands x := x.done = true
  respected := { facts := [(usesT3245, false)], deed := resets accessPlmnCounter, done := true }
  broken := { facts := [(usesT3245, false)], deed := resets accessPlmnCounter, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resetsCounterWhenPlmnAllowed.watch : Watch resetsCounterWhenPlmnAllowed where read := fun es => onlyAbout (resetsCounterWhenPlmnAllowedCases.flatMap (·.2.2)) (ueSteps plmnLeavesForbidden .whole es)

def clearsSnpnsOnEntryUpdateCases : List StepCase :=
  [([snpnMode], [usesT3245], [clearsEntrySnpns])]

/-- When an entry of the list of subscriber data is updated, a UE not configured to use T3245 removes from the lists of forbidden SNPNs of each access, and those for localized services, the SNPNs of that entry whose attempt counter for the access is above zero and below its maximum. -/
abbrev clearsSnpnsOnEntryUpdate : Rule (Step entryUpdatedSnpn) where
  sources := [⟨"24.501", "5.3.20.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase clearsSnpnsOnEntryUpdateCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, true), (usesT3245, false)], deed := clearsEntrySnpns, done := true }
  broken := { facts := [(snpnMode, true), (usesT3245, false)], deed := clearsEntrySnpns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clearsSnpnsOnEntryUpdate.watch : Watch clearsSnpnsOnEntryUpdate where read := fun es => onlyAbout (clearsSnpnsOnEntryUpdateCases.flatMap (·.2.2)) (ueSteps entryUpdatedSnpn .whole es)

def t3247KeptRunningCases : List StepCase :=
  [([notProtected, plmnListedCause, runs t3247], [usesT3245, snpnMode], [starts t3247, startsT3247Plmn]),
   ([notProtected, snpnMode, snpnListedCause, runs t3247], [usesT3245], [starts t3247, startsT3247Plmn, startsT3247Short, startsT3247InPeriod])]

/-- Such a reject, with one of the causes listed, does not start T3247 again while it runs: the UE starts it only when it is not running. -/
abbrev t3247KeptRunning : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.3.20.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3247KeptRunningCases
  demands x := x.done = false
  respected := { facts := [(notProtected, true), (plmnListedCause, true), ((runs t3247), true), (usesT3245, false), (snpnMode, false)], deed := startsT3247Plmn, done := false }
  broken := { facts := [(notProtected, true), (plmnListedCause, true), ((runs t3247), true), (usesT3245, false), (snpnMode, false)], deed := startsT3247Plmn, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3247KeptRunning.watch : Watch t3247KeptRunning where read := fun es => onlyAbout (t3247KeptRunningCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

def countersStopAtMaximumCases : List StepCase :=
  [([notProtected], [usesT3245, snpnMode, gprsInvalidBelow], [increments usimCounter]),
   ([notProtected], [usesT3245, snpnMode, nonGprsInvalidBelow], [increments nonGprsCounter]),
   ([notProtected], [usesT3245, snpnMode, non3gppInvalidBelow], [increments non3gppInvalidCounter]),
   ([notProtected], [usesT3245, snpnMode, plmnCounterBelow], [increments accessPlmnCounter]),
   ([notProtected], [usesT3245, snpnMode, n1CounterBelow], [increments accessN1Counter]),
   ([notProtected], [usesT3245, snpnMode, n1Non3gppCounterBelow], [increments n1Non3gppCounter]),
   ([notProtected], [usesT3245, snpnMode, disasterCounterBelow], [increments disasterCounter]),
   ([notProtected, snpnMode], [usesT3245, entryInvalid3gppBelow], [increments entryCounter]),
   ([notProtected, snpnMode], [usesT3245, entryInvalidNon3gppBelow], [increments entryNon3gppCounter]),
   ([notProtected, snpnMode], [usesT3245, snpnCounterBelow], [increments accessSnpnCounter]),
   ([notProtected, snpnMode], [usesT3245, snpnNon3gppCounterBelow], [increments snpnNon3gppCounter])]

/-- A counter of these clauses that has reached its maximum is not incremented by such a reject: each step up waits for a value below the maximum. -/
abbrev countersStopAtMaximum : Rule (Step getsUnprotectedReject) where
  sources := [⟨"24.501", "5.3.20.2"⟩, ⟨"24.501", "5.3.20.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase countersStopAtMaximumCases
  demands x := x.done = false
  respected := { facts := [(notProtected, true), (usesT3245, false), (snpnMode, false), (gprsInvalidBelow, false)], deed := increments usimCounter, done := false }
  broken := { facts := [(notProtected, true), (usesT3245, false), (snpnMode, false), (gprsInvalidBelow, false)], deed := increments usimCounter, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def countersStopAtMaximum.watch : Watch countersStopAtMaximum where read := fun es => onlyAbout (countersStopAtMaximumCases.flatMap (·.2.2)) (ueSteps getsUnprotectedReject .whole es)

end FiveG.Nas
