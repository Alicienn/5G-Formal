import FiveG.Nas.CommonReading

/-! The handling of 5G NAS security contexts in the UE and in the AMF (24.501 4.4.2.1): what deleting an ngKSI means, which contexts are kept, deleted or made current, and when the UE marks or stores the context on the USIM or in the non-volatile memory. -/
namespace FiveG.Nas

/-! ## What deleting an ngKSI means; dual-registration mode -/

def deletesKsiFullyCases : List StepCase :=
  [([], [], [setsNoKey, invalidates ksiKeys])]
/-- To delete an ngKSI, the UE gives it the value meaning that no key is there, and holds the keys tied to it, and so their context, as invalid. -/
abbrev deletesKsiFully : Rule (Step ksiToDelete) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deletesKsiFullyCases
  demands x := x.done = true
  respected := { facts := [], deed := setsNoKey, done := true }
  broken := { facts := [], deed := setsNoKey, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletesKsiFully.watch : Watch deletesKsiFully where read := ueSteps ksiToDelete

def deletesKsiForInvalidKausfCases : List StepCase :=
  [([kausfInvalid], [], [deletes ngKsi])]
/-- In an initial registration procedure, a UE whose KAUSF is invalid deletes the ngKSI. -/
abbrev deletesKsiForInvalidKausf : Rule (Step startsInitialRegistration) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deletesKsiForInvalidKausfCases
  demands x := x.done = true
  respected := { facts := [(kausfInvalid, true)], deed := deletes ngKsi, done := true }
  broken := { facts := [(kausfInvalid, true)], deed := deletes ngKsi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletesKsiForInvalidKausf.watch : Watch deletesKsiForInvalidKausf where read := ueSteps startsInitialRegistration

def attachUsesEpsContextCases : List StepCase :=
  [([dualRegistration], [], [takesIntoUse epsContext, followsHandling "24.301", keeps fiveGContext])]
/-- In dual-registration mode, the UE that performs an EPS attach takes an EPS security context into use and handles it as 24.301 says, keeping its 5G NAS security context apart. -/
abbrev attachUsesEpsContext : Rule (Step performsEpsAttach) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase attachUsesEpsContextCases
  demands x := x.done = true
  respected := { facts := [(dualRegistration, true)], deed := takesIntoUse epsContext, done := true }
  broken := { facts := [(dualRegistration, true)], deed := takesIntoUse epsContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attachUsesEpsContext.watch : Watch attachUsesEpsContext where read := ueSteps performsEpsAttach

def registrationUses5gContextCases : List StepCase :=
  [([dualRegistration], [], [takesIntoUse fiveGContext, keeps epsContext])]
/-- In dual-registration mode, the UE that performs an initial registration takes a 5G NAS security context into use, keeping its EPS security context apart. -/
abbrev registrationUses5gContext : Rule (Step startsInitialRegistration) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase registrationUses5gContextCases
  demands x := x.done = true
  respected := { facts := [(dualRegistration, true)], deed := takesIntoUse fiveGContext, done := true }
  broken := { facts := [(dualRegistration, true)], deed := takesIntoUse fiveGContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationUses5gContext.watch : Watch registrationUses5gContext where read := ueSteps startsInitialRegistration

/-! ## How many contexts are kept -/

def authenticationDropsNonCurrentCases : List StepCase :=
  [([holdsNonCurrent], [], [deletes nonCurrentContext])]
/-- A successful 5G authentication or re-authentication that creates a new partial native context makes the UE and the AMF delete the non-current context that they hold. -/
abbrev authenticationDropsNonCurrent : Rule (Step partialCreated) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase authenticationDropsNonCurrentCases
  demands x := x.done = true
  respected := { facts := [(holdsNonCurrent, true)], deed := deletes nonCurrentContext, done := true }
  broken := { facts := [(holdsNonCurrent, true)], deed := deletes nonCurrentContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authenticationDropsNonCurrent.watch : Watch authenticationDropsNonCurrent where read := fun es => ueSteps partialCreated .whole es ++ networkSteps partialCreated .whole es

def partialReplacesCurrentCases : List StepCase :=
  [([newIsPartial], [multipleRecords], [deletes previousCurrent])]
/-- When a security mode control takes a partial native context into use, a UE that does not support multiple records of NAS security context storage for multiple registration deletes the previously current context. -/
abbrev partialReplacesCurrent : Rule (Step takenIntoUseBySmc) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase partialReplacesCurrentCases
  demands x := x.done = true
  respected := { facts := [(newIsPartial, true), (multipleRecords, false)], deed := deletes previousCurrent, done := true }
  broken := { facts := [(newIsPartial, true), (multipleRecords, false)], deed := deletes previousCurrent, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialReplacesCurrent.watch : Watch partialReplacesCurrent where read := ueSteps takenIntoUseBySmc

def amfDropsPreviousCurrentCases : List StepCase :=
  [([newIsPartial], [], [deletes previousCurrent])]
/-- When a security mode control takes a partial native context into use, the AMF deletes the previously current context. -/
abbrev amfDropsPreviousCurrent : Rule (Step takenIntoUseBySmc) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfDropsPreviousCurrentCases
  demands x := x.done = true
  respected := { facts := [(newIsPartial, true)], deed := deletes previousCurrent, done := true }
  broken := { facts := [(newIsPartial, true)], deed := deletes previousCurrent, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfDropsPreviousCurrent.watch : Watch amfDropsPreviousCurrent where read := networkSteps takenIntoUseBySmc

def recordsTakeNewContextCases : List StepCase :=
  [([newIsPartial, multipleRecords, samePlmnAndAccess], [], [replacesFirstRecord]),
   ([newIsPartial, multipleRecords], [samePlmnAndAccess, tiedToOtherGuti], [replacesFirstRecord]),
   ([newIsPartial, multipleRecords, tiedToOtherGuti], [samePlmnAndAccess], [shiftsRecords])]
/-- A UE with multiple records that takes a partial native context into use through a security mode control replaces with it the previously current context in the first 5G security context of the access, when the new one is activated for the same PLMN and access, or for another PLMN over that access while the previously current one is not tied to the 5G-GUTI of the other access; when it is tied to it, the UE moves the previously current one to the second 5G security context and puts the new one in the first. -/
abbrev recordsTakeNewContext : Rule (Step takenIntoUseBySmc) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase recordsTakeNewContextCases
  demands x := x.done = true
  respected := { facts := [(newIsPartial, true), (multipleRecords, true), (samePlmnAndAccess, true)], deed := replacesFirstRecord, done := true }
  broken := { facts := [(newIsPartial, true), (multipleRecords, true), (samePlmnAndAccess, true)], deed := replacesFirstRecord, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recordsTakeNewContext.watch : Watch recordsTakeNewContext where read := ueSteps takenIntoUseBySmc

def nullContextReplacesCurrentCases : List StepCase :=
  [([inEmergencyRegistration], [], [deletes previousCurrent]),
   ([inUpdateWithEmergency], [], [deletes previousCurrent])]
/-- When the UE and the AMF create a context with the null algorithms in an initial registration for emergency services, or in a mobility and periodic registration update of a UE with an emergency PDU session, they delete the previous current context. -/
abbrev nullContextReplacesCurrent : Rule (Step nullContextCreated) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nullContextReplacesCurrentCases
  demands x := x.done = true
  respected := { facts := [(inEmergencyRegistration, true)], deed := deletes previousCurrent, done := true }
  broken := { facts := [(inEmergencyRegistration, true)], deed := deletes previousCurrent, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullContextReplacesCurrent.watch : Watch nullContextReplacesCurrent where read := fun es => ueSteps nullContextCreated .whole es ++ networkSteps nullContextCreated .whole es

def nullContextNotStoredCases : List StepCase :=
  [([currentIsNullEmergency], [], [updatesUsim, storesValid, storesBothValid])]
/-- The UE does not put on the USIM or in the non-volatile memory a current context that the null algorithms created for emergency services. -/
abbrev nullContextNotStored : Rule (Step entersDeregistered) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩, ⟨"24.501", "4.4.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nullContextNotStoredCases
  demands x := x.done = false
  respected := { facts := [(currentIsNullEmergency, true)], deed := updatesUsim, done := false }
  broken := { facts := [(currentIsNullEmergency, true)], deed := updatesUsim, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullContextNotStored.watch : Watch nullContextNotStored where read := ueSteps entersDeregistered

def nullContextEndsWithEmergencyCases : List StepCase :=
  [([currentIsNullEmergency], [], [deletes currentContext])]
/-- Once deregistered from emergency services, the UE deletes the current context that the null algorithms created for them. -/
abbrev nullContextEndsWithEmergency : Rule (Step leavesEmergencyServices) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nullContextEndsWithEmergencyCases
  demands x := x.done = true
  respected := { facts := [(currentIsNullEmergency, true)], deed := deletes currentContext, done := true }
  broken := { facts := [(currentIsNullEmergency, true)], deed := deletes currentContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nullContextEndsWithEmergency.watch : Watch nullContextEndsWithEmergency where read := ueSteps leavesEmergencyServices

def mappedKeepsNativeCases : List StepCase :=
  [([hadCurrentNative], [], [makesNonCurrent previousNative]),
   ([hadCurrentNative, holdsPartial], [], [deletes partialContext])]
/-- When a new mapped context, or one with the null algorithms, is taken into use at an inter-system change from S1 mode to N1 mode, the UE and the AMF keep the previously current native context: it becomes non-current, and any partial native context is deleted. -/
abbrev mappedKeepsNative : Rule (Step takenIntoUseFromS1) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase mappedKeepsNativeCases
  demands x := x.done = true
  respected := { facts := [(hadCurrentNative, true)], deed := makesNonCurrent previousNative, done := true }
  broken := { facts := [(hadCurrentNative, true)], deed := makesNonCurrent previousNative, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappedKeepsNative.watch : Watch mappedKeepsNative where read := fun es => ueSteps takenIntoUseFromS1 .whole es ++ networkSteps takenIntoUseFromS1 .whole es

def mappedSparesNativeCases : List StepCase :=
  [([hadCurrentNative], [], [deletes previousNative]),
   ([holdsPartial], [hadCurrentNative], [deletes partialContext])]
/-- In the same change, the previously current native context is not deleted; nor is a partial native context when there was no previously current native one. -/
abbrev mappedSparesNative : Rule (Step takenIntoUseFromS1) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase mappedSparesNativeCases
  demands x := x.done = false
  respected := { facts := [(hadCurrentNative, true)], deed := deletes previousNative, done := false }
  broken := { facts := [(hadCurrentNative, true)], deed := deletes previousNative, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappedSparesNative.watch : Watch mappedSparesNative where read := fun es => ueSteps takenIntoUseFromS1 .whole es ++ networkSteps takenIntoUseFromS1 .whole es

def newMappedReplacesMappedCases : List StepCase :=
  [([holdsCurrentMapped], [], [deletes currentMapped])]
/-- Deriving a new mapped context at an inter-system change from S1 mode to N1 mode, the UE and the AMF delete the current mapped context that exists. -/
abbrev newMappedReplacesMapped : Rule (Step derivesMapped) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase newMappedReplacesMappedCases
  demands x := x.done = true
  respected := { facts := [(holdsCurrentMapped, true)], deed := deletes currentMapped, done := true }
  broken := { facts := [(holdsCurrentMapped, true)], deed := deletes currentMapped, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newMappedReplacesMapped.watch : Watch newMappedReplacesMapped where read := fun es => ueSteps derivesMapped .whole es ++ networkSteps derivesMapped .whole es

def nativeReplacesMappedCases : List StepCase :=
  [([newIsFullNonCurrent, holdsCurrentMapped], [], [deletes currentMapped])]
/-- When a security mode control takes a non-current full native context into use, the UE and the AMF delete the previously current mapped context. -/
abbrev nativeReplacesMapped : Rule (Step takenIntoUseBySmc) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase nativeReplacesMappedCases
  demands x := x.done = true
  respected := { facts := [(newIsFullNonCurrent, true), (holdsCurrentMapped, true)], deed := deletes currentMapped, done := true }
  broken := { facts := [(newIsFullNonCurrent, true), (holdsCurrentMapped, true)], deed := deletes currentMapped, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nativeReplacesMapped.watch : Watch nativeReplacesMapped where read := fun es => ueSteps takenIntoUseBySmc .whole es ++ networkSteps takenIntoUseBySmc .whole es

def deregistrationRestoresNativeCases : List StepCase :=
  [([holdsCurrentMapped, holdsFullNonCurrent], [], [makesCurrent fullNonCurrent]),
   ([], [], [deletes anyMapped, deletes partialContext])]
/-- Moving from 5GMM-REGISTERED to 5GMM-DEREGISTERED with a current mapped context and a non-current full native one, the UE and the AMF make the native one current; in this move they delete any mapped or partial native context. -/
abbrev deregistrationRestoresNative : Rule (Step registeredToDeregistered) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase deregistrationRestoresNativeCases
  demands x := x.done = true
  respected := { facts := [(holdsCurrentMapped, true), (holdsFullNonCurrent, true)], deed := makesCurrent fullNonCurrent, done := true }
  broken := { facts := [(holdsCurrentMapped, true), (holdsFullNonCurrent, true)], deed := makesCurrent fullNonCurrent, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregistrationRestoresNative.watch : Watch deregistrationRestoresNative where read := fun es => ueSteps registeredToDeregistered .whole es ++ networkSteps registeredToDeregistered .whole es

/-! ## Inter-system change with N26 -/

def idleS1DropsMappedCases : List StepCase :=
  [([singleRegistration, networkSupportsN26, holdsMapped], [], [deletes mappedContext]),
   ([singleRegistration, networkSupportsN26, holdsMapped, holdsFullNonCurrent], [], [makesCurrent fullNonCurrent])]
/-- A UE in single-registration mode in a network with N26 that changed from N1 mode to S1 mode in 5GMM-IDLE mode with a mapped context deletes it once the tracking area update or attach procedure succeeds; then a non-current full native context becomes the current one. -/
abbrev idleS1DropsMapped : Rule (Step idleChangeToS1Done) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase idleS1DropsMappedCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (networkSupportsN26, true), (holdsMapped, true)], deed := deletes mappedContext, done := true }
  broken := { facts := [(singleRegistration, true), (networkSupportsN26, true), (holdsMapped, true)], deed := deletes mappedContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleS1DropsMapped.watch : Watch idleS1DropsMapped where read := ueSteps idleChangeToS1Done

/-- The same UE that made the change in 5GMM-CONNECTED mode deletes the mapped context once the change is completed; then a non-current full native context becomes the current one. -/
abbrev connectedS1DropsMapped : Rule (Step connectedChangeToS1Done) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase idleS1DropsMappedCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (networkSupportsN26, true), (holdsMapped, true)], deed := deletes mappedContext, done := true }
  broken := { facts := [(singleRegistration, true), (networkSupportsN26, true), (holdsMapped, true)], deed := deletes mappedContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectedS1DropsMapped.watch : Watch connectedS1DropsMapped where read := ueSteps connectedChangeToS1Done

def idleN1RestoresNativeCases : List StepCase :=
  [([singleRegistration, networkSupportsN26, holdsFullNonCurrent], [], [makesCurrent fullNonCurrent]),
   ([singleRegistration, networkSupportsN26, holdsMapped], [], [deletes mappedContext])]
/-- A UE in single-registration mode in a network with N26 that changes from S1 mode to N1 mode in 5GMM-IDLE mode makes its non-current full native context the current native one, and deletes its mapped context. -/
abbrev idleN1RestoresNative : Rule (Step idleChangeFromS1) where
  sources := [⟨"24.501", "4.4.2.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase idleN1RestoresNativeCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (networkSupportsN26, true), (holdsFullNonCurrent, true)], deed := makesCurrent fullNonCurrent, done := true }
  broken := { facts := [(singleRegistration, true), (networkSupportsN26, true), (holdsFullNonCurrent, true)], deed := makesCurrent fullNonCurrent, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idleN1RestoresNative.watch : Watch idleN1RestoresNative where read := ueSteps idleChangeFromS1

/-! ## The context on the USIM or in the non-volatile memory -/

def marksStoredInvalidCases : List StepCase :=
  [([singleAccessOnly], [], [invalidates storedContext]),
   ([bothAccessCapable, samePlmnOverBoth, deregisteredOverBoth], [], [invalidates storedRecords])]
/-- On initiating an initial registration, or leaving 5GMM-DEREGISTERED for any state but 5GMM-NULL, a UE that registers over a single access only marks the stored context invalid; a UE that registers over both, last registered on the same PLMN over both and in 5GMM-DEREGISTERED over both, marks invalid the contexts of record 1 of both accesses, whichever access the change is over. -/
abbrev marksStoredInvalid : Rule (Step leavesDeregistered) where
  sources := [⟨"24.501", "4.4.2.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase marksStoredInvalidCases
  demands x := x.done = true
  respected := { facts := [(singleAccessOnly, true)], deed := invalidates storedContext, done := true }
  broken := { facts := [(singleAccessOnly, true)], deed := invalidates storedContext, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marksStoredInvalid.watch : Watch marksStoredInvalid where read := ueSteps leavesDeregistered

def storesWhenDeregisteredCases : List StepCase :=
  [([singleAccessOnly], [currentIsNullEmergency], [storesValid]),
   ([bothAccessCapable, samePlmnOverBoth, changeOverBoth], [currentIsNullEmergency], [storesBothValid])]
/-- On entering 5GMM-DEREGISTERED from any state but 5GMM-NULL, or aborting an initial registration before leaving it, a UE that registers over a single access only stores its current native context marked valid; a UE registered on the same PLMN over both accesses stores those of both, as annex C says, when the change is over both accesses. -/
abbrev storesWhenDeregistered : Rule (Step entersDeregistered) where
  sources := [⟨"24.501", "4.4.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesWhenDeregisteredCases
  demands x := x.done = true
  respected := { facts := [(singleAccessOnly, true), (currentIsNullEmergency, false)], deed := storesValid, done := true }
  broken := { facts := [(singleAccessOnly, true), (currentIsNullEmergency, false)], deed := storesValid, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesWhenDeregistered.watch : Watch storesWhenDeregistered where read := ueSteps entersDeregistered

def storesOnlyWhenDeregisteredCases : List StepCase :=
  [([singleAccessOnly], [], [storesValid]),
   ([bothAccessCapable, samePlmnOverBoth], [], [storesBothValid])]
/-- Leaving 5GMM-DEREGISTERED or initiating an initial registration is no occasion for the UE to store its current native context. -/
abbrev storesOnlyWhenDeregistered : Rule (Step leavesDeregistered) where
  sources := [⟨"24.501", "4.4.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesOnlyWhenDeregisteredCases
  demands x := x.done = false
  respected := { facts := [(singleAccessOnly, true)], deed := storesValid, done := false }
  broken := { facts := [(singleAccessOnly, true)], deed := storesValid, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesOnlyWhenDeregistered.watch : Watch storesOnlyWhenDeregistered where read := ueSteps leavesDeregistered

def storesBothOnlyTogetherCases : List StepCase :=
  [([bothAccessCapable, samePlmnOverBoth], [changeOverBoth], [storesBothValid])]
/-- A UE registered on the same PLMN over both accesses does not store the contexts when it changes over one access only. -/
abbrev storesBothOnlyTogether : Rule (Step entersDeregistered) where
  sources := [⟨"24.501", "4.4.2.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesBothOnlyTogetherCases
  demands x := x.done = false
  respected := { facts := [(bothAccessCapable, true), (samePlmnOverBoth, true), (changeOverBoth, false)], deed := storesBothValid, done := false }
  broken := { facts := [(bothAccessCapable, true), (samePlmnOverBoth, true), (changeOverBoth, false)], deed := storesBothValid, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesBothOnlyTogether.watch : Watch storesBothOnlyTogether where read := ueSteps entersDeregistered

end FiveG.Nas
