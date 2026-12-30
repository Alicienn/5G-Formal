import FiveG.Nas.CommonReading

/-! 5G NAS and EPS security contexts that come with a change of system or of AMF in 5GMM-CONNECTED mode (24.501 4.4.2.2 to 4.4.2.4): S1 mode to N1 mode, N1 mode to N1 mode handover, N1 mode to S1 mode, and what follows for the non-3GPP access. -/
namespace FiveG.Nas

/-! ## From S1 mode to N1 mode in 5GMM-CONNECTED mode -/

def amfMapsFromEpsCases : List StepCase :=
  [([singleRegistration, networkSupportsN26], [emergencyPdn], [performs mappedConstruction, performs algorithmSelection, performs nasKeyDerivation, setsKsiFromEksi, containerHas theMac, containerHas selectedAlgorithms, containerHas theNcc, containerHas generatedKsi]),
   ([singleRegistration, networkSupportsN26], [noEpsContext], [performs mappedConstruction, performs algorithmSelection, performs nasKeyDerivation, setsKsiFromEksi, containerHas theMac, containerHas selectedAlgorithms, containerHas theNcc, containerHas generatedKsi])]
/-- For a UE in single-registration mode in a network with N26, the AMF builds the mapped context from the EPS security context of the source MME as 33.501 says, selects the 5G NAS algorithms, derives KNASenc and KNASint, defines the ngKSI from the eKSI with the type mapped, and puts in the S1 mode to N1 mode NAS transparent container the MAC, the selected algorithms, the NCC and that ngKSI; this unless the UE has a PDN connection for emergency bearer services and no current EPS security context. -/
abbrev amfMapsFromEps : Rule (Step preparesFromS1) where
  sources := [⟨"24.501", "4.4.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfMapsFromEpsCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (networkSupportsN26, true), (emergencyPdn, false)], deed := performs mappedConstruction, done := true }
  broken := { facts := [(singleRegistration, true), (networkSupportsN26, true), (emergencyPdn, false)], deed := performs mappedConstruction, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMapsFromEps.watch : Watch amfMapsFromEps where read := networkSteps preparesFromS1

def amfNullForEmergencyCases : List StepCase :=
  [([singleRegistration, networkSupportsN26, emergencyPdn, noEpsContext], [], [containerHas nullAlgorithms, performs localMappedKey, containerHas ksiZeroMapped])]
/-- For such a UE that has a PDN connection for emergency bearer services and no current EPS security context, the AMF gives 5G-IA0 and 5G-EA0 as selected algorithms in the container, creates a K'AMF locally, and gives in the container the ngKSI value 000 with the type mapped. -/
abbrev amfNullForEmergency : Rule (Step preparesFromS1) where
  sources := [⟨"24.501", "4.4.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfNullForEmergencyCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (networkSupportsN26, true), (emergencyPdn, true), (noEpsContext, true)], deed := containerHas nullAlgorithms, done := true }
  broken := { facts := [(singleRegistration, true), (networkSupportsN26, true), (emergencyPdn, true), (noEpsContext, true)], deed := containerHas nullAlgorithms, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfNullForEmergency.watch : Watch amfNullForEmergency where read := networkSteps preparesFromS1

def ueMapsFromEpsCases : List StepCase :=
  [([singleRegistration, networkSupportsN26], [emergencyPdn], [performs mappedGeneration, performs keysFromContainer, tiesReceivedKsi, performs macCheck]),
   ([singleRegistration, networkSupportsN26], [nullInContainer], [performs mappedGeneration, performs keysFromContainer, tiesReceivedKsi, performs macCheck])]
/-- A UE in single-registration mode in a network with N26 that is told to change to N1 mode in 5GMM-CONNECTED mode derives the mapped K'AMF from KASME, derives the 5G NAS keys with the algorithms of the container, ties the context to the ngKSI received and verifies the NAS MAC; this unless it has a PDN connection for emergency bearer services and the container gives 5G-IA0 and 5G-EA0. -/
abbrev ueMapsFromEps : Rule (Step toldToLeaveS1) where
  sources := [⟨"24.501", "4.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueMapsFromEpsCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (networkSupportsN26, true), (emergencyPdn, false)], deed := performs mappedGeneration, done := true }
  broken := { facts := [(singleRegistration, true), (networkSupportsN26, true), (emergencyPdn, false)], deed := performs mappedGeneration, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMapsFromEps.watch : Watch ueMapsFromEps where read := ueSteps toldToLeaveS1

def ueRejectsBadMappingCases : List StepCase :=
  [([singleRegistration, networkSupportsN26, macNotVerified], [], [discardsContainer, reportsInvalidContainer])]
/-- If the NAS MAC of the S1 mode to N1 mode NAS transparent container is not verified, the UE discards what it holds and tells the lower layers that it is invalid. -/
abbrev ueRejectsBadMapping : Rule (Step toldToLeaveS1) where
  sources := [⟨"24.501", "4.4.2.2"⟩, ⟨"24.501", "4.4.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueRejectsBadMappingCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (networkSupportsN26, true), (macNotVerified, true)], deed := discardsContainer, done := true }
  broken := { facts := [(singleRegistration, true), (networkSupportsN26, true), (macNotVerified, true)], deed := discardsContainer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRejectsBadMapping.watch : Watch ueRejectsBadMapping where read := ueSteps toldToLeaveS1

def ueNullForEmergencyCases : List StepCase :=
  [([singleRegistration, networkSupportsN26, emergencyPdn, nullInContainer], [], [performs localMappedKey, tiesReceivedKsi])]
/-- Told so with a PDN connection for emergency bearer services and 5G-IA0 and 5G-EA0 in the container, the UE creates a K'AMF locally and gives the context the KSI value received. -/
abbrev ueNullForEmergency : Rule (Step toldToLeaveS1) where
  sources := [⟨"24.501", "4.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueNullForEmergencyCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (networkSupportsN26, true), (emergencyPdn, true), (nullInContainer, true)], deed := performs localMappedKey, done := true }
  broken := { facts := [(singleRegistration, true), (networkSupportsN26, true), (emergencyPdn, true), (nullInContainer, true)], deed := performs localMappedKey, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueNullForEmergency.watch : Watch ueNullForEmergency where read := ueSteps toldToLeaveS1

def failedChangeDropsMappedCases : List StepCase :=
  [([singleRegistration, networkSupportsN26], [], [deletes newMapped])]
/-- When the inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode does not complete, the AMF and a UE in single-registration mode in a network with N26 delete the new mapped context. -/
abbrev failedChangeDropsMapped : Rule (Step changeFromS1Failed) where
  sources := [⟨"24.501", "4.4.2.2"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase failedChangeDropsMappedCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (networkSupportsN26, true)], deed := deletes newMapped, done := true }
  broken := { facts := [(singleRegistration, true), (networkSupportsN26, true)], deed := deletes newMapped, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedChangeDropsMapped.watch : Watch failedChangeDropsMapped where read := fun es => ueSteps changeFromS1Failed .whole es ++ networkSteps changeFromS1Failed .whole es

/-! ## N1 mode to N1 mode handover -/

def targetMayDeriveCases : List StepCase :=
  [([], [], [performs newContextDerivation])]
/-- The target AMF of an N1 mode to N1 mode handover may derive a new 5G NAS security context, as 33.501 says. -/
abbrev targetMayDerive : Rule (Step handoverAtTarget) where
  sources := [⟨"24.501", "4.4.2.3"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase targetMayDeriveCases
  demands x := x.done = true
  respected := { facts := [], deed := performs newContextDerivation, done := true }
  broken := { facts := [], deed := performs newContextDerivation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetMayDerive.watch : Watch targetMayDerive where read := networkSteps handoverAtTarget

def targetFillsContainerCases : List StepCase :=
  [([derivesNewContext, fromNewKamf], [], [containerHas lowCountBits, containerHas newKamfAsked, containerHas currentKsi, containerHas theMac, containerHas selectedAlgorithms, increments downlinkCount]),
   ([derivesNewContext], [fromNewKamf], [containerHas lowCountBits, containerHas noNewKamf, containerHas currentKsi, containerHas theMac, containerHas selectedAlgorithms, increments downlinkCount])]
/-- The target AMF that derives a new context puts in the Intra N1 mode NAS transparent container the 8 least significant bits of the downlink NAS COUNT, whether a new KAMF is to be derived, the ngKSI of the one in use with the UE, the MAC and the selected algorithms; and then it adds one to the downlink NAS COUNT. -/
abbrev targetFillsContainer : Rule (Step handoverAtTarget) where
  sources := [⟨"24.501", "4.4.2.3"⟩, ⟨"24.501", "4.4.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase targetFillsContainerCases
  demands x := x.done = true
  respected := { facts := [(derivesNewContext, true), (fromNewKamf, true)], deed := containerHas lowCountBits, done := true }
  broken := { facts := [(derivesNewContext, true), (fromNewKamf, true)], deed := containerHas lowCountBits, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetFillsContainer.watch : Watch targetFillsContainer where read := networkSteps handoverAtTarget

def newKamfZeroesCountsCases : List StepCase :=
  [([derivesNewContext, fromNewKamf], [], [zeroesBothCounts])]
/-- With a new KAMF, the target AMF sets both NAS COUNTs of the new context to zero before that increment. -/
abbrev newKamfZeroesCounts : Rule (Step handoverAtTarget) where
  sources := [⟨"24.501", "4.4.2.3"⟩, ⟨"24.501", "4.4.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase newKamfZeroesCountsCases
  demands x := x.done = true
  respected := { facts := [(derivesNewContext, true), (fromNewKamf, true)], deed := zeroesBothCounts, done := true }
  broken := { facts := [(derivesNewContext, true), (fromNewKamf, true)], deed := zeroesBothCounts, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newKamfZeroesCounts.watch : Watch newKamfZeroesCounts where read := networkSteps handoverAtTarget

def ueDerivesAtHandoverCases : List StepCase :=
  [([], [countNotValid, macNotVerified], [performs newContextDerivation]),
   ([newKamfIndicated], [countNotValid, macNotVerified], [zeroesBothCounts])]
/-- Told to hand over to NG-RAN with an Intra N1 mode NAS transparent container that is valid, the UE derives a new 5G NAS security context as 33.501 says; when the container asks for a new KAMF, it then sets both NAS COUNTs to zero. -/
abbrev ueDerivesAtHandover : Rule (Step toldToHandOver) where
  sources := [⟨"24.501", "4.4.2.3"⟩, ⟨"24.501", "4.4.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueDerivesAtHandoverCases
  demands x := x.done = true
  respected := { facts := [(countNotValid, false), (macNotVerified, false)], deed := performs newContextDerivation, done := true }
  broken := { facts := [(countNotValid, false), (macNotVerified, false)], deed := performs newContextDerivation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueDerivesAtHandover.watch : Watch ueDerivesAtHandover where read := ueSteps toldToHandOver

def ueRejectsBadHandoverCases : List StepCase :=
  [([countNotValid], [], [discardsContainer, keepsUsing currentContext, reportsInvalidContainer]),
   ([macNotVerified], [], [discardsContainer, keepsUsing currentContext, reportsInvalidContainer])]
/-- If the Intra N1 mode NAS transparent container has no valid NAS COUNT, or its NAS MAC is not verified, the UE discards what it holds, goes on with the current context and tells the lower layers that it is invalid. -/
abbrev ueRejectsBadHandover : Rule (Step toldToHandOver) where
  sources := [⟨"24.501", "4.4.2.3"⟩, ⟨"24.501", "4.4.3.2"⟩, ⟨"24.501", "4.4.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueRejectsBadHandoverCases
  demands x := x.done = true
  respected := { facts := [(countNotValid, true)], deed := discardsContainer, done := true }
  broken := { facts := [(countNotValid, true)], deed := discardsContainer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRejectsBadHandover.watch : Watch ueRejectsBadHandover where read := ueSteps toldToHandOver

/-! ## The non-3GPP access after a change -/

def activatesForNon3gppCases : List StepCase :=
  [([samePlmnOnBoth, byS1Change], [connected .non], [activatesElsewhere]),
   ([samePlmnOnBoth, byHandover], [connected .non], [activatesElsewhere]),
   ([samePlmnOnBoth, byS1Change, nativeOnNon3gpp], [connected .non], [makesNonCurrent nativeOfNon3gpp])]
/-- When a new context for 3GPP access came with a successful S1 mode to N1 mode change in 5GMM-CONNECTED mode or N1 mode to N1 mode handover, a UE registered with the same PLMN over both accesses and in 5GMM-IDLE mode over non-3GPP access, and the AMF, activate it for the non-3GPP access once the REGISTRATION ACCEPT is sent or received; after the change from S1 mode, the native context that the non-3GPP access used becomes a non-current one. -/
abbrev activatesForNon3gpp : Rule (Step acceptAfterNewContext) where
  sources := [⟨"24.501", "4.4.2.2"⟩, ⟨"24.501", "4.4.2.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase activatesForNon3gppCases
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, true), (byS1Change, true), (connected .non, false)], deed := activatesElsewhere, done := true }
  broken := { facts := [(samePlmnOnBoth, true), (byS1Change, true), (connected .non, false)], deed := activatesElsewhere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activatesForNon3gpp.watch : Watch activatesForNon3gpp where read := fun es => ueSteps acceptAfterNewContext .whole es ++ networkSteps acceptAfterNewContext .whole es

def mayReactivateNativeCases : List StepCase :=
  [([samePlmnOnBoth, byS1Change, nativeOnNon3gpp], [connected .non], [performs reactivationBySmc])]
/-- That non-current native context may be activated again later by a security mode control procedure. -/
abbrev mayReactivateNative : Rule (Step acceptAfterNewContext) where
  sources := [⟨"24.501", "4.4.2.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayReactivateNativeCases
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, true), (byS1Change, true), (nativeOnNon3gpp, true), (connected .non, false)], deed := performs reactivationBySmc, done := true }
  broken := { facts := [(samePlmnOnBoth, true), (byS1Change, true), (nativeOnNon3gpp, true), (connected .non, false)], deed := performs reactivationBySmc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReactivateNative.watch : Watch mayReactivateNative where read := networkSteps acceptAfterNewContext

def zeroesNon3gppCountsCases : List StepCase :=
  [([samePlmnOnBoth, byHandover, newKamfIndicated], [connected .non], [zeroesElsewhere])]
/-- After a handover that came with a new KAMF, the AMF and the UE in 5GMM-IDLE mode over non-3GPP access set both NAS COUNTs of the non-3GPP access to zero; without a new KAMF they leave them as they are. -/
abbrev zeroesNon3gppCounts : Rule (Step acceptAfterNewContext) where
  sources := [⟨"24.501", "4.4.2.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase zeroesNon3gppCountsCases
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, true), (byHandover, true), (newKamfIndicated, true), (connected .non, false)], deed := zeroesElsewhere, done := true }
  broken := { facts := [(samePlmnOnBoth, true), (byHandover, true), (newKamfIndicated, true), (connected .non, false)], deed := zeroesElsewhere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zeroesNon3gppCounts.watch : Watch zeroesNon3gppCounts where read := fun es => ueSteps acceptAfterNewContext .whole es ++ networkSteps acceptAfterNewContext .whole es

def keepsNon3gppCountsCases : List StepCase :=
  [([samePlmnOnBoth, byHandover], [connected .non, newKamfIndicated], [zeroesElsewhere])]
/-- Without a new KAMF, the NAS COUNTs of the non-3GPP access do not change. -/
abbrev keepsNon3gppCounts : Rule (Step acceptAfterNewContext) where
  sources := [⟨"24.501", "4.4.2.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase keepsNon3gppCountsCases
  demands x := x.done = false
  respected := { facts := [(samePlmnOnBoth, true), (byHandover, true), (connected .non, false), (newKamfIndicated, false)], deed := zeroesElsewhere, done := false }
  broken := { facts := [(samePlmnOnBoth, true), (byHandover, true), (connected .non, false), (newKamfIndicated, false)], deed := zeroesElsewhere, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsNon3gppCounts.watch : Watch keepsNon3gppCounts where read := fun es => ueSteps acceptAfterNewContext .whole es ++ networkSteps acceptAfterNewContext .whole es

def commandsOtherAccessCases : List StepCase :=
  [([samePlmnOnBoth, byS1Change, nativeOnNon3gpp, connected .non], [], [sendsSmcOver .gpp]),
   ([samePlmnOnBoth, byS1Change, mappedOnNon3gpp, connected .non], [], [sendsSmcOverOne]),
   ([samePlmnOnBoth, byHandover, connected .non], [], [sendsSmcOver .non, saysNoKamfDerivation])]
/-- When the UE registered with the same PLMN over both accesses is in 5GMM-CONNECTED mode over non-3GPP access, the AMF sends a SECURITY MODE COMMAND with the same ngKSI: over 3GPP access to activate the native context of the non-3GPP access, after an S1 mode change; over one access for the mapped context of the other, when the non-3GPP access uses a mapped one; over non-3GPP access for the new context, after a handover, with the horizontal derivation parameter saying that no KAMF derivation is required. -/
abbrev commandsOtherAccess : Rule (Step newContextFor3gpp) where
  sources := [⟨"24.501", "4.4.2.2"⟩, ⟨"24.501", "4.4.2.3"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase commandsOtherAccessCases
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, true), (byS1Change, true), (nativeOnNon3gpp, true), (connected .non, true)], deed := sendsSmcOver .gpp, done := true }
  broken := { facts := [(samePlmnOnBoth, true), (byS1Change, true), (nativeOnNon3gpp, true), (connected .non, true)], deed := sendsSmcOver .gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def commandsOtherAccess.watch : Watch commandsOtherAccess where read := networkSteps newContextFor3gpp

def zeroesConnectedNon3gppCases : List StepCase :=
  [([samePlmnOnBoth, byHandover, connected .non, newKamfIndicated], [], [zeroesElsewhere])]
/-- In that case after a handover with a new KAMF, the AMF and the UE set both NAS COUNTs of the non-3GPP access to zero; without, they leave them. -/
abbrev zeroesConnectedNon3gpp : Rule (Step newContextFor3gpp) where
  sources := [⟨"24.501", "4.4.2.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase zeroesConnectedNon3gppCases
  demands x := x.done = true
  respected := { facts := [(samePlmnOnBoth, true), (byHandover, true), (connected .non, true), (newKamfIndicated, true)], deed := zeroesElsewhere, done := true }
  broken := { facts := [(samePlmnOnBoth, true), (byHandover, true), (connected .non, true), (newKamfIndicated, true)], deed := zeroesElsewhere, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def zeroesConnectedNon3gpp.watch : Watch zeroesConnectedNon3gpp where read := fun es => ueSteps newContextFor3gpp .whole es ++ networkSteps newContextFor3gpp .whole es

def keepsConnectedNon3gppCountsCases : List StepCase :=
  [([samePlmnOnBoth, byHandover, connected .non], [newKamfIndicated], [zeroesElsewhere])]
/-- Without a new KAMF, the NAS COUNTs of the non-3GPP access in 5GMM-CONNECTED mode do not change. -/
abbrev keepsConnectedNon3gppCounts : Rule (Step newContextFor3gpp) where
  sources := [⟨"24.501", "4.4.2.3"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase keepsConnectedNon3gppCountsCases
  demands x := x.done = false
  respected := { facts := [(samePlmnOnBoth, true), (byHandover, true), (connected .non, true), (newKamfIndicated, false)], deed := zeroesElsewhere, done := false }
  broken := { facts := [(samePlmnOnBoth, true), (byHandover, true), (connected .non, true), (newKamfIndicated, false)], deed := zeroesElsewhere, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsConnectedNon3gppCounts.watch : Watch keepsConnectedNon3gppCounts where read := fun es => ueSteps newContextFor3gpp .whole es ++ networkSteps newContextFor3gpp .whole es

/-! ## From N1 mode to S1 mode in 5GMM-CONNECTED mode -/

def amfMapsToEpsCases : List StepCase :=
  [([singleRegistration, networkSupportsN26], [], [performs mappedEpsPreparation, performs kasmeDerivation, containerHas sequenceNumber, increments downlinkCount, performs epsSelection, copiesCounts, setsEksiFromKsi])]
/-- For a UE in single-registration mode in a network with N26, the AMF prepares a mapped EPS security context for the target MME as 33.501 says: it derives K'ASME from KAMF and the downlink NAS COUNT, puts the NAS sequence number in the N1 mode to S1 mode NAS transparent container, then adds one to its downlink NAS COUNT; it selects the algorithms for the target MME, gives K'ASME the NAS COUNTs of the current context, and defines its eKSI from the ngKSI with the type mapped. -/
abbrev amfMapsToEps : Rule (Step preparesToS1) where
  sources := [⟨"24.501", "4.4.2.4"⟩, ⟨"24.501", "4.4.3.1"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfMapsToEpsCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (networkSupportsN26, true)], deed := performs mappedEpsPreparation, done := true }
  broken := { facts := [(singleRegistration, true), (networkSupportsN26, true)], deed := performs mappedEpsPreparation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMapsToEps.watch : Watch amfMapsToEps where read := networkSteps preparesToS1

def ueMapsToEpsCases : List StepCase :=
  [([singleRegistration, networkSupportsN26], [countNotValid], [performs kasmeFromSequence, copiesCounts, setsEksiFromKsi, performs epsKeyDerivation])]
/-- Told to change from N1 mode to S1 mode in 5GMM-CONNECTED mode, a UE in single-registration mode in a network with N26 derives K'ASME from KAMF with the downlink NAS COUNT that the received sequence number gives, gives it the NAS COUNTs of the current context and the eKSI from the ngKSI with the type mapped, and derives the NAS keys of 33.401 with the EPS algorithms stored in its context; this when the container has a valid NAS COUNT. -/
abbrev ueMapsToEps : Rule (Step toldToGoToS1) where
  sources := [⟨"24.501", "4.4.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueMapsToEpsCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (networkSupportsN26, true), (countNotValid, false)], deed := performs kasmeFromSequence, done := true }
  broken := { facts := [(singleRegistration, true), (networkSupportsN26, true), (countNotValid, false)], deed := performs kasmeFromSequence, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMapsToEps.watch : Watch ueMapsToEps where read := ueSteps toldToGoToS1

def ueRejectsBadEpsCountCases : List StepCase :=
  [([singleRegistration, networkSupportsN26, countNotValid], [], [discardsContainer, reportsInvalidContainer])]
/-- If the N1 mode to S1 mode NAS transparent container has no valid NAS COUNT, the UE discards what it holds and tells the lower layers that it is invalid. -/
abbrev ueRejectsBadEpsCount : Rule (Step toldToGoToS1) where
  sources := [⟨"24.501", "4.4.2.4"⟩, ⟨"24.501", "4.4.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueRejectsBadEpsCountCases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (networkSupportsN26, true), (countNotValid, true)], deed := discardsContainer, done := true }
  broken := { facts := [(singleRegistration, true), (networkSupportsN26, true), (countNotValid, true)], deed := discardsContainer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueRejectsBadEpsCount.watch : Watch ueRejectsBadEpsCount where read := ueSteps toldToGoToS1

def failedChangeDropsEpsCases : List StepCase :=
  [([], [], [deletes newMappedEps])]
/-- When the inter-system change from N1 mode to S1 mode in 5GMM-CONNECTED mode does not complete, the AMF and the UE delete the new mapped EPS security context. -/
abbrev failedChangeDropsEps : Rule (Step changeToS1Failed) where
  sources := [⟨"24.501", "4.4.2.4"⟩]
  strength := .must
  actors := ["UE", "AMF"]
  applies x := x.inCase failedChangeDropsEpsCases
  demands x := x.done = true
  respected := { facts := [], deed := deletes newMappedEps, done := true }
  broken := { facts := [], deed := deletes newMappedEps, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedChangeDropsEps.watch : Watch failedChangeDropsEps where read := fun es => ueSteps changeToS1Failed .whole es ++ networkSteps changeToS1Failed .whole es

end FiveG.Nas
