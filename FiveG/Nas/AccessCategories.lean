import FiveG.Nas.CommonReading

/-! Unified access control: the access category of an attempt, operator-defined access categories, and the categories of 4.5.5 while a service is ongoing (24.501 4.5.2, 4.5.2A, 4.5.3, 4.5.5). -/
namespace FiveG.Nas

/-! ## Access categories -/

def categoryByTableCases : List StepCase :=
  [([forMtAccess], [mappedBy455], [selectsCategory 0]),
   ([emergencyAttempt], [forMtAccess, mappedBy455], [selectsCategory 2]),
   ([operatorMatch], [forMtAccess, emergencyAttempt, mappedBy455, specificFromIdle], [selectsOperatorCategory]),
   ([exceptionAttempt], [forMtAccess, emergencyAttempt, operatorMatch, mappedBy455], [selectsCategory 10]),
   ([exceptionAttempt, operatorMatch, specificFromIdle], [forMtAccess, emergencyAttempt, mappedBy455], [selectsCategory 10]),
   ([delayTolerant], [forMtAccess, emergencyAttempt, operatorMatch, exceptionAttempt, mappedBy455], [selectsCategory 1]),
   ([delayTolerant, operatorMatch, specificFromIdle], [forMtAccess, emergencyAttempt, exceptionAttempt, mappedBy455], [selectsCategory 1]),
   ([voiceAttempt], [forMtAccess, emergencyAttempt, operatorMatch, exceptionAttempt, delayTolerant, mappedBy455], [selectsCategory 4]),
   ([voiceAttempt, operatorMatch, specificFromIdle], [forMtAccess, emergencyAttempt, exceptionAttempt, delayTolerant, mappedBy455], [selectsCategory 4]),
   ([videoAttempt], [forMtAccess, emergencyAttempt, operatorMatch, exceptionAttempt, delayTolerant, voiceAttempt, mappedBy455], [selectsCategory 5]),
   ([videoAttempt, operatorMatch, specificFromIdle], [forMtAccess, emergencyAttempt, exceptionAttempt, delayTolerant, voiceAttempt, mappedBy455], [selectsCategory 5]),
   ([smsAttempt], [forMtAccess, emergencyAttempt, operatorMatch, exceptionAttempt, delayTolerant, voiceAttempt, videoAttempt, mappedBy455], [selectsCategory 6]),
   ([smsAttempt, operatorMatch, specificFromIdle], [forMtAccess, emergencyAttempt, exceptionAttempt, delayTolerant, voiceAttempt, videoAttempt, mappedBy455], [selectsCategory 6]),
   ([imsRegAttempt], [forMtAccess, emergencyAttempt, operatorMatch, exceptionAttempt, delayTolerant, voiceAttempt, videoAttempt, smsAttempt, mappedBy455], [selectsCategory 9]),
   ([imsRegAttempt, operatorMatch, specificFromIdle], [forMtAccess, emergencyAttempt, exceptionAttempt, delayTolerant, voiceAttempt, videoAttempt, smsAttempt, mappedBy455], [selectsCategory 9]),
   ([moSignallingAttempt], [forMtAccess, emergencyAttempt, operatorMatch, exceptionAttempt, delayTolerant, voiceAttempt, videoAttempt, smsAttempt, imsRegAttempt, mappedBy455], [selectsCategory 3]),
   ([moSignallingAttempt, operatorMatch, specificFromIdle], [forMtAccess, emergencyAttempt, exceptionAttempt, delayTolerant, voiceAttempt, videoAttempt, smsAttempt, imsRegAttempt, mappedBy455], [selectsCategory 3]),
   ([moDataAttempt], [forMtAccess, emergencyAttempt, operatorMatch, exceptionAttempt, delayTolerant, voiceAttempt, videoAttempt, smsAttempt, imsRegAttempt, moSignallingAttempt, mappedBy455], [selectsCategory 7]),
   ([moDataAttempt, operatorMatch, specificFromIdle], [forMtAccess, emergencyAttempt, exceptionAttempt, delayTolerant, voiceAttempt, videoAttempt, smsAttempt, imsRegAttempt, moSignallingAttempt, mappedBy455], [selectsCategory 7])]
/-- The access category is that of the first rule of table 4.5.2.2 (4.5.2A.2 in SNPN access operation mode) that the attempt matches: 0 for MT access, 2 for emergency, the operator-defined category of the matching definition with the lowest precedence value, 10 for MO exception data, 1 for delay tolerant service, 4 for MMTel voice, 5 for video, 6 for SMS, 9 for MO IMS registration related signalling, 3 for MO signalling, 7 for MO data. Operator-defined definitions are skipped when the UE leaves 5GMM-IDLE mode for a 5GMM specific procedure; 4.5.5 gives its own category to some attempts while a service is ongoing. -/
abbrev categoryByTable : Rule (Step needsAccess) where
  sources := [⟨"24.501", "4.5.2"⟩, ⟨"24.501", "4.5.2A"⟩, ⟨"24.501", "4.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase categoryByTableCases
  demands x := x.done = true
  respected := { facts := [(forMtAccess, true), (mappedBy455, false)], deed := selectsCategory 0, done := true }
  broken := { facts := [(forMtAccess, true), (mappedBy455, false)], deed := selectsCategory 0, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def categoryByTable.watch : Watch categoryByTable where read := ueSteps needsAccess

def standardizedForSpecificCases : List StepCase :=
  [([specificFromIdle], [], [selectsOperatorCategory])]
/-- When the UE leaves 5GMM-IDLE mode for a 5GMM specific procedure that its NAS starts, the attempt takes a standardized access category, below 32: operator-defined definitions are not checked. -/
abbrev standardizedForSpecific : Rule (Step needsAccess) where
  sources := [⟨"24.501", "4.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase standardizedForSpecificCases
  demands x := x.done = false
  respected := { facts := [(specificFromIdle, true)], deed := selectsOperatorCategory, done := false }
  broken := { facts := [(specificFromIdle, true)], deed := selectsOperatorCategory, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def standardizedForSpecific.watch : Watch standardizedForSpecific where read := ueSteps needsAccess

def secondCategoryCases : List StepCase :=
  [([delayTolerant, voiceAttempt], [forMtAccess, emergencyAttempt, exceptionAttempt, mappedBy455, operatorMatch], [selectsSecondCategory 4]),
   ([delayTolerant, voiceAttempt, operatorMatch, specificFromIdle], [forMtAccess, emergencyAttempt, exceptionAttempt, mappedBy455], [selectsSecondCategory 4]),
   ([delayTolerant, videoAttempt], [forMtAccess, emergencyAttempt, exceptionAttempt, mappedBy455, operatorMatch, voiceAttempt], [selectsSecondCategory 5]),
   ([delayTolerant, videoAttempt, operatorMatch, specificFromIdle], [forMtAccess, emergencyAttempt, exceptionAttempt, mappedBy455, voiceAttempt], [selectsSecondCategory 5]),
   ([delayTolerant, smsAttempt], [forMtAccess, emergencyAttempt, exceptionAttempt, mappedBy455, operatorMatch, voiceAttempt, videoAttempt], [selectsSecondCategory 6]),
   ([delayTolerant, smsAttempt, operatorMatch, specificFromIdle], [forMtAccess, emergencyAttempt, exceptionAttempt, mappedBy455, voiceAttempt, videoAttempt], [selectsSecondCategory 6]),
   ([delayTolerant, moSignallingAttempt], [forMtAccess, emergencyAttempt, exceptionAttempt, mappedBy455, operatorMatch, voiceAttempt, videoAttempt, smsAttempt], [selectsSecondCategory 3]),
   ([delayTolerant, moSignallingAttempt, operatorMatch, specificFromIdle], [forMtAccess, emergencyAttempt, exceptionAttempt, mappedBy455, voiceAttempt, videoAttempt, smsAttempt], [selectsSecondCategory 3]),
   ([delayTolerant, moDataAttempt], [forMtAccess, emergencyAttempt, exceptionAttempt, mappedBy455, operatorMatch, voiceAttempt, videoAttempt, smsAttempt, moSignallingAttempt], [selectsSecondCategory 7]),
   ([delayTolerant, moDataAttempt, operatorMatch, specificFromIdle], [forMtAccess, emergencyAttempt, exceptionAttempt, mappedBy455, voiceAttempt, videoAttempt, smsAttempt, moSignallingAttempt], [selectsSecondCategory 7])]
/-- With access category 1, the UE also determines a second category from 3 to 7, that of the first matching rule among 5 to 10 of the table (7.1 gives 9, out of the range), to use only for the RRC establishment cause. -/
abbrev secondCategory : Rule (Step needsAccess) where
  sources := [⟨"24.501", "4.5.2"⟩, ⟨"24.501", "4.5.2A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase secondCategoryCases
  demands x := x.done = true
  respected := { facts := [(delayTolerant, true), (voiceAttempt, true), (forMtAccess, false), (emergencyAttempt, false), (exceptionAttempt, false), (mappedBy455, false), (operatorMatch, false)], deed := selectsSecondCategory 4, done := true }
  broken := { facts := [(delayTolerant, true), (voiceAttempt, true), (forMtAccess, false), (emergencyAttempt, false), (exceptionAttempt, false), (mappedBy455, false), (operatorMatch, false)], deed := selectsSecondCategory 4, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondCategory.watch : Watch secondCategory where read := ueSteps needsAccess

def lowPriorityIgnoredCases : List StepCase :=
  [([lowPriorityInS1], [snpnMode], [ignoresLowPriority])]
/-- A UE that supports S1 mode and N1 mode, configured for NAS signalling low priority in S1 mode, ignores this configuration in N1 mode. -/
abbrev lowPriorityIgnored : Rule (Step needsAccess) where
  sources := [⟨"24.501", "4.5.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase lowPriorityIgnoredCases
  demands x := x.done = true
  respected := { facts := [(lowPriorityInS1, true), (snpnMode, false)], deed := ignoresLowPriority, done := true }
  broken := { facts := [(lowPriorityInS1, true), (snpnMode, false)], deed := ignoresLowPriority, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowPriorityIgnored.watch : Watch lowPriorityIgnored where read := ueSteps needsAccess

/-! ## Categories while a service is ongoing -/

def mapsDuringServiceCases : List StepCase :=
  [([emergencyServiceOn, mmOrEmergencyPacket], [], [selectsCategory 2]),
   ([voiceOngoing, imsSessionAttempt], [], [selectsCategory 4]),
   ([voiceOngoing, recoveryFromIdle], [], [selectsCategory 4]),
   ([videoOngoing, imsSessionAttempt], [voiceOngoing], [selectsCategory 5]),
   ([videoOngoing, recoveryFromIdle], [voiceOngoing], [selectsCategory 5]),
   ([smsIpOngoing, imsSessionAttempt], [videoOngoing, voiceOngoing], [selectsCategory 6]),
   ([smsIpOngoing, smsIpDnnAttempt], [videoOngoing, voiceOngoing], [selectsCategory 6]),
   ([smsIpOngoing, recoveryFromIdle], [videoOngoing, voiceOngoing], [selectsCategory 6]),
   ([smsNasOngoing, recoveryFromIdle], [smsIpOngoing, videoOngoing, voiceOngoing], [selectsCategory 6]),
   ([imsRegOngoing, imsSessionAttempt], [smsIpOngoing, videoOngoing, voiceOngoing], [selectsCategory 9]),
   ([imsRegOngoing, smsIpDnnAttempt], [smsIpOngoing, videoOngoing, voiceOngoing], [selectsCategory 9]),
   ([imsRegOngoing, recoveryFromIdle], [suspended, smsNasOngoing, smsIpOngoing, videoOngoing, voiceOngoing], [selectsCategory 9]),
   ([moLrOngoing, recoveryFromIdle], [smsNasOngoing, smsIpOngoing, imsRegOngoing, videoOngoing, voiceOngoing], [selectsCategory 3]),
   ([policyOngoing, recoveryFromIdle], [suspended, moLrOngoing, smsNasOngoing, smsIpOngoing, videoOngoing, voiceOngoing], [selectsCategory 3]),
   ([ciotOngoing, fallbackService], [suspended, moLrOngoing, smsNasOngoing, smsIpOngoing, videoOngoing, voiceOngoing], [selectsCategory 7])]
/-- While a service is ongoing, some attempts take its category: during an emergency service, those of a registration, de-registration or service request or of a packet of the emergency session, 2; during MMTEL voice, a service request or packet for the IMS PDU session, or a recovery or fallback service request or registration in 5GMM-IDLE mode, 4; during video without voice, the same, 5; during SMSoIP without voice nor video, the same and those of the distinct SMSoIP DNN, 6; during SMS over NAS without these, the recovery ones, 6; during MO IMS registration signalling without SMSoIP, voice nor video, those for the IMS and SMSoIP DNN sessions, and without SMS over NAS the recovery ones out of 5GMM-IDLE mode without suspend indication, 9; during 5GC-MO-LR without SMS, IMS registration, voice nor video, the recovery ones, 3; during policy provisioning without 5GC-MO-LR, SMS, voice nor video, the recovery ones out of 5GMM-IDLE mode without suspend indication, 3; during CIoT user data transfer over the control plane without these, a service request after a fallback indication in 5GMM-IDLE mode without suspend indication, 7. -/
abbrev mapsDuringService : Rule (Step needsAccess) where
  sources := [⟨"24.501", "4.5.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mapsDuringServiceCases
  demands x := x.done = true
  respected := { facts := [(emergencyServiceOn, true), (mmOrEmergencyPacket, true)], deed := selectsCategory 2, done := true }
  broken := { facts := [(emergencyServiceOn, true), (mmOrEmergencyPacket, true)], deed := selectsCategory 2, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mapsDuringService.watch : Watch mapsDuringService where read := ueSteps needsAccess

/-! ## Operator-defined definitions -/

def keepsDefinitionsWhenOffCases : List StepCase :=
  [([], [], [keeps accessCategories])]
/-- Switched off, the UE keeps its operator-defined access category definitions for use after switch on. -/
abbrev keepsDefinitionsWhenOff : Rule (Step isOff) where
  sources := [⟨"24.501", "4.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsDefinitionsWhenOffCases
  demands x := x.done = true
  respected := { facts := [], deed := keeps accessCategories, done := true }
  broken := { facts := [], deed := keeps accessCategories, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsDefinitionsWhenOff.watch : Watch keepsDefinitionsWhenOff where read := ueSteps isOff

def stopsOldDefinitionsCases : List StepCase :=
  [([], [], [stopsUsing accessCategories])]
/-- Selecting a PLMN or SNPN not equivalent to the one selected before, the UE stops using the operator-defined definitions stored for the former. -/
abbrev stopsOldDefinitions : Rule (Step selectsOtherPlmn) where
  sources := [⟨"24.501", "4.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase stopsOldDefinitionsCases
  demands x := x.done = true
  respected := { facts := [], deed := stopsUsing accessCategories, done := true }
  broken := { facts := [], deed := stopsUsing accessCategories, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsOldDefinitions.watch : Watch stopsOldDefinitions where read := ueSteps selectsOtherPlmn

/-- It should keep them stored. -/
abbrev shouldKeepOldDefinitions : Rule (Step selectsOtherPlmn) where
  sources := [⟨"24.501", "4.5.3"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase keepsDefinitionsWhenOffCases
  demands x := x.done = true
  respected := { facts := [], deed := keeps accessCategories, done := true }
  broken := { facts := [], deed := keeps accessCategories, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldKeepOldDefinitions.watch : Watch shouldKeepOldDefinitions where read := ueSteps selectsOtherPlmn

end FiveG.Nas
