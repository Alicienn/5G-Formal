import FiveG.Nas.Mobility.Vocabulary

/-! Lists of equivalent PLMNs and SNPNs, and abnormal cases in the UE (24.501 5.3.14, 5.3.14A, 5.3.15, 5.3.15A). -/
namespace FiveG.Nas

def storesEquivalentPlmnListCases : List StepCase :=
  [([], [], [storesEquivalentPlmns]),
   ([], [dualRegistration], [sharesWithOtherSublayers]),
   ([differentPlmnsPerAccess], [], [storesNon3gppEquivalents])]

/-- The UE stores a list of equivalent PLMNs, regarded as equivalent for PLMN selection and cell selection and re-selection; except in dual-registration mode the same list serves EMM, GMM and MM. Registered to different PLMNs over 3GPP and non-3GPP accesses, it stores another list for non-3GPP access, and manages the two apart. -/
abbrev storesEquivalentPlmnList : Rule (Step keepsEquivalentList) where
  sources := [⟨"24.501", "5.3.14"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesEquivalentPlmnListCases
  demands x := x.done = true
  respected := { facts := [], deed := storesEquivalentPlmns, done := true }
  broken := { facts := [], deed := storesEquivalentPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "how lists are kept shows only through later choices"
def storesEquivalentPlmnList.watch : Watch storesEquivalentPlmnList where read := fun es => onlyAbout (storesEquivalentPlmnListCases.flatMap (·.2.2)) (ueSteps keepsEquivalentList .whole es)

def equivalentListAtRegistrationEndCases : List StepCase :=
  [([], [snpnMode], [updatesEquivalentList, listIsDownloadedPlusPlmn])]

/-- At the end of each registration procedure, the UE updates or deletes the list of equivalent PLMNs; the list stored is the one downloaded plus the PLMN code of the registered PLMN that downloaded it. -/
abbrev equivalentListAtRegistrationEnd : Rule (Step registrationEnds) where
  sources := [⟨"24.501", "5.3.14"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase equivalentListAtRegistrationEndCases
  demands x := x.done = true
  respected := { facts := [(snpnMode, false)], deed := updatesEquivalentList, done := true }
  broken := { facts := [(snpnMode, false)], deed := updatesEquivalentList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equivalentListAtRegistrationEnd.watch : Watch equivalentListAtRegistrationEnd where read := fun es => onlyAbout (equivalentListAtRegistrationEndCases.flatMap (·.2.2)) (ueSteps registrationEnds .whole es)

def keepsEquivalentsAtSwitchOffCases : List StepCase :=
  [([], [], [deletes equivalentPlmns, deletes equivalentSnpns])]

/-- At switch off the UE keeps the stored lists of equivalent PLMNs and SNPNs for selection after switch on. -/
abbrev keepsEquivalentsAtSwitchOff : Rule (Step switchOffComes) where
  sources := [⟨"24.501", "5.3.14"⟩, ⟨"24.501", "5.3.14A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsEquivalentsAtSwitchOffCases
  demands x := x.done = false
  respected := { facts := [], deed := deletes equivalentPlmns, done := false }
  broken := { facts := [], deed := deletes equivalentPlmns, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsEquivalentsAtSwitchOff.watch : Watch keepsEquivalentsAtSwitchOff where read := fun es => onlyAbout (keepsEquivalentsAtSwitchOffCases.flatMap (·.2.2)) (ueSteps switchOffComes .whole es)

def dropsEquivalentListCases : List StepCase :=
  [([], [], [deletes equivalentPlmns]),
   ([supportsEquivalentSnpns], [], [deletes equivalentSnpns])]

/-- The UE deletes the stored list of equivalent PLMNs, and those of equivalent SNPNs, when the USIM is removed or when, registered for emergency services, it enters 5GMM-DEREGISTERED. -/
abbrev dropsEquivalentList : Rule (Step usimRemovedOrEmergencyDeregistered) where
  sources := [⟨"24.501", "5.3.14"⟩, ⟨"24.501", "5.3.14A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsEquivalentListCases
  demands x := x.done = true
  respected := { facts := [], deed := deletes equivalentPlmns, done := true }
  broken := { facts := [], deed := deletes equivalentPlmns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsEquivalentList.watch : Watch dropsEquivalentList where read := fun es => onlyAbout (dropsEquivalentListCases.flatMap (·.2.2)) (ueSteps usimRemovedOrEmergencyDeregistered .whole es)

def dropsSnpnListOnEntryUpdateCases : List StepCase :=
  [([supportsEquivalentSnpns], [], [deletes equivalentSnpns])]

/-- The UE deletes the list of equivalent SNPNs of an entry of the list of subscriber data when this entry is updated. -/
abbrev dropsSnpnListOnEntryUpdate : Rule (Step entryUpdated) where
  sources := [⟨"24.501", "5.3.14A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsSnpnListOnEntryUpdateCases
  demands x := x.done = true
  respected := { facts := [(supportsEquivalentSnpns, true)], deed := deletes equivalentSnpns, done := true }
  broken := { facts := [(supportsEquivalentSnpns, true)], deed := deletes equivalentSnpns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsSnpnListOnEntryUpdate.watch : Watch dropsSnpnListOnEntryUpdate where read := fun es => onlyAbout (dropsSnpnListOnEntryUpdateCases.flatMap (·.2.2)) (ueSteps entryUpdated .whole es)

def atMost16EquivalentsCases : List StepCase :=
  [([], [], [storesMoreThan16])]

/-- Each stored list of equivalent PLMNs or SNPNs has at most 16 entries. -/
abbrev atMost16Equivalents : Rule (Step storesEquivalentEntries) where
  sources := [⟨"24.501", "5.3.14"⟩, ⟨"24.501", "5.3.14A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase atMost16EquivalentsCases
  demands x := x.done = false
  respected := { facts := [], deed := storesMoreThan16, done := false }
  broken := { facts := [], deed := storesMoreThan16, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atMost16Equivalents.watch : Watch atMost16Equivalents where read := fun es => onlyAbout (atMost16EquivalentsCases.flatMap (·.2.2)) (ueSteps storesEquivalentEntries .whole es)

def maySupportEquivalentSnpnsCases : List StepCase :=
  [([], [], [mayHaveEquivalentSnpns])]

/-- The UE may support equivalent SNPNs. -/
abbrev maySupportEquivalentSnpns : Rule (Step capabilityMoment) where
  sources := [⟨"24.501", "5.3.14A"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase maySupportEquivalentSnpnsCases
  demands x := x.done = true
  respected := { facts := [], deed := mayHaveEquivalentSnpns, done := true }
  broken := { facts := [], deed := mayHaveEquivalentSnpns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "a capability shows only through later behaviour"
def maySupportEquivalentSnpns.watch : Watch maySupportEquivalentSnpns where read := fun es => onlyAbout (maySupportEquivalentSnpnsCases.flatMap (·.2.2)) (ueSteps capabilityMoment .whole es)

def storesEquivalentSnpnListCases : List StepCase :=
  [([supportsEquivalentSnpns], [], [storesEquivalentSnpns]),
   ([supportsEquivalentSnpns, differentSnpnsPerAccess], [], [storesNon3gppSnpnEquivalents])]

/-- A UE supporting equivalent SNPNs stores, in the ME, a list of equivalent SNPNs per entry of the list of subscriber data, or per PLMN subscription when it supports access with credentials from a credentials holder; registered to different SNPNs over 3GPP and non-3GPP accesses, another list for non-3GPP access, managed apart. -/
abbrev storesEquivalentSnpnList : Rule (Step keepsEquivalentList) where
  sources := [⟨"24.501", "5.3.14A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesEquivalentSnpnListCases
  demands x := x.done = true
  respected := { facts := [(supportsEquivalentSnpns, true)], deed := storesEquivalentSnpns, done := true }
  broken := { facts := [(supportsEquivalentSnpns, true)], deed := storesEquivalentSnpns, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
  unobservable := "how lists are kept shows only through later choices"
def storesEquivalentSnpnList.watch : Watch storesEquivalentSnpnList where read := fun es => onlyAbout (storesEquivalentSnpnListCases.flatMap (·.2.2)) (ueSteps keepsEquivalentList .whole es)

def snpnListAtRegistrationEndCases : List StepCase :=
  [([supportsEquivalentSnpns, snpnMode], [], [updatesSnpnList, snpnListIsProvidedPlusSnpn])]

/-- At the end of each registration procedure, the list of equivalent SNPNs of the selected entry or PLMN subscription is created, replaced or deleted; the list stored is the one provided plus the SNPN identity of the registered SNPN that provided it. -/
abbrev snpnListAtRegistrationEnd : Rule (Step registrationEnds) where
  sources := [⟨"24.501", "5.3.14A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase snpnListAtRegistrationEndCases
  demands x := x.done = true
  respected := { facts := [(supportsEquivalentSnpns, true), (snpnMode, true)], deed := updatesSnpnList, done := true }
  broken := { facts := [(supportsEquivalentSnpns, true), (snpnMode, true)], deed := updatesSnpnList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnListAtRegistrationEnd.watch : Watch snpnListAtRegistrationEnd where read := fun es => onlyAbout (snpnListAtRegistrationEndCases.flatMap (·.2.2)) (ueSteps registrationEnds .whole es)

def mayRetransmitAfterFailureCases : List StepCase :=
  [([], [], [retransmitsUplink])]

/-- When the procedure leaves to the UE the re-run of the ongoing procedure after an uplink transmission failure, the UE may retransmit the message that failed with a new sequence number and message authentication code, instead of restarting the whole procedure. -/
abbrev mayRetransmitAfterFailure : Rule (Step rerunsAfterFailure) where
  sources := [⟨"24.501", "5.3.15"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayRetransmitAfterFailureCases
  demands x := x.done = true
  respected := { facts := [], deed := retransmitsUplink, done := true }
  broken := { facts := [], deed := retransmitsUplink, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRetransmitAfterFailure.watch : Watch mayRetransmitAfterFailure where read := fun es => onlyAbout (mayRetransmitAfterFailureCases.flatMap (·.2.2)) (ueSteps rerunsAfterFailure .whole es)

def deletesGutiWhenLostCases : List StepCase :=
  [([], [], [deletes guti5g])]

/-- In 5GMM-REGISTERED, when the UE detects that its 5G-GUTI is deleted, it deletes any stored 5G-GUTI. -/
abbrev deletesGutiWhenLost : Rule (Step gutiDeleted) where
  sources := [⟨"24.501", "5.3.15A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deletesGutiWhenLostCases
  demands x := x.done = true
  respected := { facts := [], deed := deletes guti5g, done := true }
  broken := { facts := [], deed := deletes guti5g, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletesGutiWhenLost.watch : Watch deletesGutiWhenLost where read := fun es => onlyAbout (deletesGutiWhenLostCases.flatMap (·.2.2)) (ueSteps gutiDeleted .whole es)

def shouldResetAfterGutiLossCases : List StepCase :=
  [([lastRegistrationN1], [], [setsNotUpdated, deletes lastTai, deletes taiList, deletes ngKsi, enters deregistered])]

/-- When its last successful registration was in N1 mode, the UE should take 5U2 NOT UPDATED as 5GS update status, drop any last visited registered TAI, its TAI list and ngKSI, and go to 5GMM-DEREGISTERED. -/
abbrev shouldResetAfterGutiLoss : Rule (Step gutiDeleted) where
  sources := [⟨"24.501", "5.3.15A"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldResetAfterGutiLossCases
  demands x := x.done = true
  respected := { facts := [(lastRegistrationN1, true)], deed := setsNotUpdated, done := true }
  broken := { facts := [(lastRegistrationN1, true)], deed := setsNotUpdated, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldResetAfterGutiLoss.watch : Watch shouldResetAfterGutiLoss where read := fun es => onlyAbout (shouldResetAfterGutiLossCases.flatMap (·.2.2)) (ueSteps gutiDeleted .whole es)

def storesStatusAfterGutiLossCases : List StepCase :=
  [([lastRegistrationN1, statusSetNotUpdated], [], [storesStatusAs51322])]

/-- Setting this status, it stores it as 5.1.3.2.2 says. -/
abbrev storesStatusAfterGutiLoss : Rule (Step gutiDeleted) where
  sources := [⟨"24.501", "5.3.15A"⟩, ⟨"24.501", "5.1.3.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesStatusAfterGutiLossCases
  demands x := x.done = true
  respected := { facts := [(lastRegistrationN1, true), (statusSetNotUpdated, true)], deed := storesStatusAs51322, done := true }
  broken := { facts := [(lastRegistrationN1, true), (statusSetNotUpdated, true)], deed := storesStatusAs51322, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesStatusAfterGutiLoss.watch : Watch storesStatusAfterGutiLoss where read := fun es => onlyAbout (storesStatusAfterGutiLossCases.flatMap (·.2.2)) (ueSteps gutiDeleted .whole es)

end FiveG.Nas
