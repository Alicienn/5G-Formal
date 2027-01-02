import FiveG.Nas.State.States

/-! What the UE stores of 5GMM, and where (24.501 annex C). Facts are written before the cause for which they matter; a cause or a deed of this file changes no fact and ends no state by itself. -/
namespace FiveG.Nas

/-! ## Outside SNPN access operation mode (C.1) -/

def storesMm := genCause "the UE, not in SNPN access operation mode, has a 5GMM parameter of annex C to store"
def usesStoredMm := genCause "the UE, not in SNPN access operation mode, is about to use 5GMM parameters stored in the non-volatile memory of the ME"
def powersUpWithUsim := genCause "the UE is powered up or a USIM is inserted"
def contextRecorded := genCause "the UE, not in SNPN access operation mode, stores a 5G NAS security context on the USIM"
def emergencyStorageEnds := genCause "the UE that keeps its 5GMM parameters temporarily in the ME leaves the situation that made it do so"
def radioIdComes := genCause "the UE receives a network-assigned UE radio capability ID"
def usimParameters : List String := ["5G-GUTI", "last visited registered TAI", "5GS update status", "parameters of a full native 5G NAS security context", "KAUSF and KSEAF", "SOR counter", "UE parameter update counter"]
def meParameters : List String := ["configured NSSAI", "NSSRG information", "S-NSSAI time validity information", "S-NSSAI location validity information", "on-demand NSSAI", "NSSAI inclusion modes", "MPS indicator", "MCS indicator", "operator-defined access category definitions", "network-assigned UE radio capability IDs", "signalled URSP with the UPSI of each rule", "SOR-CMCI", "whether disaster roaming is enabled", "whether disaster roaming in EPS is enabled", "applicability of the disaster condition lists of a VPLMN", "VPS URSP configuration", "whether interworking without N26 interface is supported", "signalled ProSeP with the UPSI of each part", "signalled V2XP with the UPSI of each part", "signalled A2XP with the UPSI of each part", "signalled RSLPP with its UPSI"]
def disasterParameters : List String := ["lists of PLMNs to be used in disaster condition", "disaster roaming wait range", "disaster return wait range"]
def cagParameters : List String := ["CAG information list"]
def shouldParameters : List String := ["allowed NSSAI", "partially allowed NSSAI"]
def mayParameters : List String := ["N3AN node configuration information of the ANDSP of the HPLMN with its UPSI"]
def supiParameters : List String := ["5G-GUTI", "last visited registered TAI", "5GS update status", "parameters of a full native 5G NAS security context", "KAUSF and KSEAF", "SOR counter", "UE parameter update counter", "configured NSSAI", "NSSAI inclusion modes", "MPS indicator", "MCS indicator", "operator-defined access category definitions", "network-assigned UE radio capability IDs", "allowed NSSAI", "CAG information list", "lists of PLMNs to be used in disaster condition", "disaster roaming wait range", "disaster return wait range", "whether disaster roaming is enabled", "whether disaster roaming in EPS is enabled", "applicability of the disaster condition lists of a VPLMN", "whether interworking without N26 interface is supported", "N3AN node configuration information of the ANDSP of the HPLMN with its UPSI"]
def providerParameters : List String := ["MPS indicator", "MCS indicator", "operator-defined access category definitions", "network-assigned UE radio capability IDs", "lists of PLMNs to be used in disaster condition", "whether interworking without N26 interface is supported", "NSSAI inclusion modes"]
def equivalentParameters : List String := ["MPS indicator", "MCS indicator", "operator-defined access category definitions", "whether interworking without N26 interface is supported"]
def ownPlmnParameters : List String := ["network-assigned UE radio capability IDs"]
def usimFileThere := fact "with the file or file extension of the parameter present on the USIM"
def emergencyOrECall := fact "registered for emergency services or configured for eCall only mode"
def supportsMintKinds := fact "supporting MINT, MINT-EPS or both"
def supiMatches := fact "with a USIM whose SUPI is the one stored with the parameters"
def kausfOnUsim := fact "with KAUSF stored on the USIM"
def countersOnUsim := fact "with the SOR counter and the UE parameter update counter on the USIM"
def severalRecords := fact "supporting several records of NAS security context for multiple registration"
def firstContext := fact "storing the first 5G NAS security context of an access"
def secondContext := fact "storing the second 5G NAS security context of an access"
def servedByVplmn := fact "served by a VPLMN"
def keepsAllowed := fact "one that stores the allowed NSSAI"
def inProviderNetwork := fact "in the network that gave the parameter"
def inProviderEquivalent := fact "in a network equivalent to the one that gave the parameter"
def sameCombination := fact "with an ID stored for the same network and the same UE radio configuration"
def otherVersion := fact "given a Version ID that is not the one of the IDs stored for the serving network"
def vplmnListsApply := fact "told that the disaster condition lists of a VPLMN apply"
def emergencyEnds := fact "no more registered for emergency services"
def eCallStorageEnds := fact "configured for eCall only mode and entering eCALL-INACTIVE, switched off, or without its USIM"
def storesOnUsim (parameter : String) : Act := { verb := "stores on the USIM", name := parameter }
def storesInMe (parameter : String) : Act := { verb := "stores in the non-volatile memory of the ME, with the SUPI of the USIM", name := parameter }
def storesForNow (parameter : String) : Act := { verb := "stores temporarily and locally in the ME", name := parameter }
def dropsParameter (parameter : String) : Act := { verb := "deletes the stored parameter", name := parameter }
def usesParameter (parameter : String) : Act := { verb := "uses the stored parameter", name := parameter }
def tiesToProvider (parameter : String) : Act := { verb := "stores with the identity of the network that gave it", name := parameter }
def dropsKausf := genDeed "deletes the KAUSF and the associated 5G security context of the USIM"
def usesRecord1 := genDeed "stores it in record 1 of the security context file of that access"
def usesRecord2 := genDeed "stores it in record 2 of the security context file of that access"
def storesHomeSlices := genDeed "stores the configured S-NSSAIs of the HPLMN"
def storesVisitedSlices := genDeed "stores the configured NSSAI of the current PLMN and the needed mapped S-NSSAIs"
def storesAllowedHome := genDeed "stores the allowed S-NSSAIs of the HPLMN"
def storesAllowedVisited := genDeed "stores the allowed NSSAI of the serving PLMN and the needed mapping to S-NSSAIs of the HPLMN"
def tiesModesToAccess := genDeed "ties each stored NSSAI inclusion mode to its access type"
def holds16RadioIds := genDeed "can store at least the last 16 network-assigned UE radio capability IDs received"
def tiesRadioConfiguration := genDeed "stores the ID with its network identity and the UE radio configuration that it stands for"
def replacesRadioId := genDeed "deletes the ID stored before for this network and UE radio configuration"
def keepsTwoRadioIds := genDeed "keeps two IDs for one network and one UE radio configuration"
def dropsRadioIds := genDeed "deletes the IDs stored for the serving network"
def storesHomeDisaster := genDeed "stores the disaster condition list given by the HPLMN or EHPLMN"
def storesVisitedDisaster := genDeed "stores the disaster condition list given by the VPLMN"
/-! ## In SNPN access operation mode (C.2) -/

def storesSnpnMm := genCause "the UE in SNPN access operation mode, not for onboarding services, has a 5GMM parameter of annex C to store"
def storesOnboardingMm := genCause "the UE in SNPN access operation mode, registering or registered for onboarding services, has a 5GMM parameter of annex C to store"
def usesSnpnMm := genCause "the UE in SNPN access operation mode is about to use stored 5GMM parameters"
def snpnRadioIdComes := genCause "the UE in SNPN access operation mode receives a network-assigned UE radio capability ID"
def snpnParameters : List String := ["5G-GUTI", "NID of the registered SNPN", "last visited registered TAI", "5GS update status", "parameters of a full native 5G NAS security context", "KAUSF and KSEAF", "UE parameter update counter", "configured NSSAI", "NSSRG information", "S-NSSAI time validity information", "S-NSSAI location validity information", "on-demand NSSAI", "NSSAI inclusion modes", "MPS indicator", "MCS indicator", "operator-defined access category definitions", "network-assigned UE radio capability IDs", "signalled URSP of each SNPN with the UPSI of each rule", "pre-configured URSP rules with their SNPN or HPLMN", "permanently forbidden SNPNs", "permanently forbidden SNPNs for localized services", "temporarily forbidden SNPNs", "temporarily forbidden SNPNs for localized services", "SOR counter", "SOR-CMCI", "signalled ProSeP with the UPSI of each part"]
def snpnOptional : List String := ["handling indication for the URSP of non-subscribed SNPNs", "SNPN selection parameters of the PLMN subscription", "N3AN node configuration information of the ANDSP of the subscribed SNPN with its UPSI"]
def snpnShould : List String := ["allowed NSSAI"]
def onboardingParameters : List String := ["5G-GUTI", "last visited registered TAI", "5GS update status", "parameters of a full native 5G NAS security context", "KAUSF and KSEAF", "UE parameter update counter", "network-assigned UE radio capability IDs", "permanently forbidden SNPNs for onboarding services", "temporarily forbidden SNPNs for onboarding services"]
def snpnProvider : List String := ["MPS indicator", "MCS indicator", "operator-defined access category definitions", "network-assigned UE radio capability IDs", "NSSAI inclusion modes"]
def snpnEquivalent : List String := ["MPS indicator", "MCS indicator", "operator-defined access category definitions"]
def entryHasIdentifier := fact "with a subscriber identifier in the entry of the list of subscriber data"
def byPlmnSubscription := fact "supporting access to an SNPN with the credentials of a credentials holder, its parameters being those of its PLMN subscription"
def bySnpnEntry := fact "its parameters being those of a subscribed SNPN of the list of subscriber data"
def entryIdentifierMatches := fact "with a selected entry whose subscriber identifier is the one stored with the parameters"
def usimIdentifierMatches := fact "with a valid USIM whose subscriber identifier is the one stored, and no identifier in the selected entry"
def storesForSnpn (parameter : String) : Act := { verb := "stores in the non-volatile memory of the ME, per subscribed SNPN or PLMN subscription", name := parameter }
def storesForOnboarding (parameter : String) : Act := { verb := "stores for the onboarding services in SNPN", name := parameter }
def tiesToEntry := genDeed "stores them per subscribed SNPN with the subscriber identifier of the entry of its list of subscriber data, the selected entry when it supports a credentials holder or equivalent SNPNs"
def tiesToUsim := genDeed "stores them per subscribed SNPN with the SUPI of the USIM"
def tiesToPlmnSubscription := genDeed "stores them per PLMN subscription with the SUPI of its USIM"

def usimKeepsMmCases : List StepCase :=
  [([usimFileThere], [emergencyOrECall], (usimParameters.map storesOnUsim)),
   ([], [usimFileThere, emergencyOrECall], (usimParameters.map storesInMe))]

/-- The UE stores on the USIM the parameters for which it has a file, and otherwise in the non-volatile memory of the ME with the SUPI, unless it is registered for emergency services or configured for eCall only mode. -/
abbrev usimKeepsMm : Rule (Step storesMm) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase usimKeepsMmCases
  demands x := x.done = true
  respected := { facts := [(usimFileThere, true), (emergencyOrECall, false)], deed := storesOnUsim "5G-GUTI", done := true }
  broken := { facts := [(usimFileThere, true), (emergencyOrECall, false)], deed := storesOnUsim "5G-GUTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimKeepsMm.watch : Watch usimKeepsMm where read := fun es => onlyAbout (usimKeepsMmCases.flatMap (·.2.2)) (ueSteps storesMm .whole es)

def meKeepsMmCases : List StepCase :=
  [([], [emergencyOrECall], (meParameters.map storesInMe)),
   ([supportsCag], [emergencyOrECall], (cagParameters.map storesInMe)),
   ([supportsMintKinds], [emergencyOrECall], ([storesHomeDisaster] ++ disasterParameters.map storesInMe)),
   ([], [emergencyOrECall], ([storesHomeSlices, tiesModesToAccess] ++ providerParameters.map tiesToProvider)),
   ([servedByVplmn], [emergencyOrECall], [storesVisitedSlices]),
   ([keepsAllowed], [emergencyOrECall], [storesAllowedHome]),
   ([keepsAllowed, servedByVplmn], [emergencyOrECall], [storesAllowedVisited])]

/-- The UE stores in the non-volatile memory of the ME with the SUPI the parameters of this list, those of the CAG if it supports CAG, and those of disaster roaming if it supports MINT or MINT-EPS, unless it is registered for emergency services or configured for eCall only mode. It stores the configured S-NSSAIs of the HPLMN and, in a VPLMN, those of the current PLMN with their mapping; the allowed ones likewise, if it stores the allowed NSSAI; at least the disaster condition list of the HPLMN or EHPLMN; and the identity of the network that gave a parameter. -/
abbrev meKeepsMm : Rule (Step storesMm) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase meKeepsMmCases
  demands x := x.done = true
  respected := { facts := [(emergencyOrECall, false)], deed := storesInMe "configured NSSAI", done := true }
  broken := { facts := [(emergencyOrECall, false)], deed := storesInMe "configured NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def meKeepsMm.watch : Watch meKeepsMm where read := fun es => onlyAbout (meKeepsMmCases.flatMap (·.2.2)) (ueSteps storesMm .whole es)

def meShouldKeepMmCases : List StepCase :=
  [([], [emergencyOrECall], (shouldParameters.map storesInMe)),
   ([vplmnListsApply], [emergencyOrECall], [storesVisitedDisaster])]

/-- The UE should store in the non-volatile memory of the ME the allowed and the partially allowed NSSAI, and the disaster condition list of a VPLMN when it is told that such lists apply. -/
abbrev meShouldKeepMm : Rule (Step storesMm) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase meShouldKeepMmCases
  demands x := x.done = true
  respected := { facts := [(emergencyOrECall, false)], deed := storesInMe "allowed NSSAI", done := true }
  broken := { facts := [(emergencyOrECall, false)], deed := storesInMe "allowed NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def meShouldKeepMm.watch : Watch meShouldKeepMm where read := fun es => onlyAbout (meShouldKeepMmCases.flatMap (·.2.2)) (ueSteps storesMm .whole es)

def meMayKeepMmCases : List StepCase :=
  [([], [emergencyOrECall], (mayParameters.map storesInMe))]

/-- The UE may store in the non-volatile memory of the ME the N3AN node configuration information of the ANDSP of its HPLMN. -/
abbrev meMayKeepMm : Rule (Step storesMm) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase meMayKeepMmCases
  demands x := x.done = true
  respected := { facts := [(emergencyOrECall, false)], deed := storesInMe "N3AN node configuration information of the ANDSP of the HPLMN with its UPSI", done := true }
  broken := { facts := [(emergencyOrECall, false)], deed := storesInMe "N3AN node configuration information of the ANDSP of the HPLMN with its UPSI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def meMayKeepMm.watch : Watch meMayKeepMm where read := fun es => onlyAbout (meMayKeepMmCases.flatMap (·.2.2)) (ueSteps storesMm .whole es)

def emergencyKeepsNothingCases : List StepCase :=
  [([emergencyOrECall], [], (usimParameters.map storesOnUsim ++ usimParameters.map storesInMe ++ meParameters.map storesInMe ++ cagParameters.map storesInMe ++ disasterParameters.map storesInMe ++ shouldParameters.map storesInMe ++ mayParameters.map storesInMe))]

/-- A UE registered for emergency services or configured for eCall only mode stores none of these parameters on the USIM or in the non-volatile memory. -/
abbrev emergencyKeepsNothing : Rule (Step storesMm) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emergencyKeepsNothingCases
  demands x := x.done = false
  respected := { facts := [(emergencyOrECall, true)], deed := storesOnUsim "5G-GUTI", done := false }
  broken := { facts := [(emergencyOrECall, true)], deed := storesOnUsim "5G-GUTI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyKeepsNothing.watch : Watch emergencyKeepsNothing where read := fun es => onlyAbout (emergencyKeepsNothingCases.flatMap (·.2.2)) (ueSteps storesMm .whole es)

def emergencyKeepsForNowCases : List StepCase :=
  [([emergencyOrECall], [], (usimParameters.map storesForNow ++ meParameters.map storesForNow))]

/-- A UE registered for emergency services or configured for eCall only mode stores these parameters temporarily and locally in the ME. -/
abbrev emergencyKeepsForNow : Rule (Step storesMm) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emergencyKeepsForNowCases
  demands x := x.done = true
  respected := { facts := [(emergencyOrECall, true)], deed := storesForNow "5G-GUTI", done := true }
  broken := { facts := [(emergencyOrECall, true)], deed := storesForNow "5G-GUTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyKeepsForNow.watch : Watch emergencyKeepsForNow where read := fun es => onlyAbout (emergencyKeepsForNowCases.flatMap (·.2.2)) (ueSteps storesMm .whole es)

def temporaryDroppedCases : List StepCase :=
  [([emergencyEnds], [], (usimParameters.map dropsParameter ++ meParameters.map dropsParameter)),
   ([eCallStorageEnds], [], (usimParameters.map dropsParameter ++ meParameters.map dropsParameter))]

/-- The UE deletes the parameters that it stored temporarily when it is deregistered from emergency services, or, configured for eCall only mode, when it enters eCALL-INACTIVE, is switched off or loses its USIM. -/
abbrev temporaryDropped : Rule (Step emergencyStorageEnds) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase temporaryDroppedCases
  demands x := x.done = true
  respected := { facts := [(emergencyEnds, true)], deed := dropsParameter "5G-GUTI", done := true }
  broken := { facts := [(emergencyEnds, true)], deed := dropsParameter "5G-GUTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def temporaryDropped.watch : Watch temporaryDropped where read := fun es => onlyAbout (temporaryDroppedCases.flatMap (·.2.2)) (ueSteps emergencyStorageEnds .whole es)

def otherSupiDropsCases : List StepCase :=
  [([], [supiMatches], (supiParameters.map dropsParameter))]

/-- When the SUPI of the USIM is not the one stored in the non-volatile memory the UE deletes the parameters that are bound to it. -/
abbrev otherSupiDrops : Rule (Step usesStoredMm) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase otherSupiDropsCases
  demands x := x.done = true
  respected := { facts := [(supiMatches, false)], deed := dropsParameter "5G-GUTI", done := true }
  broken := { facts := [(supiMatches, false)], deed := dropsParameter "5G-GUTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherSupiDrops.watch : Watch otherSupiDrops where read := fun es => onlyAbout (otherSupiDropsCases.flatMap (·.2.2)) (ueSteps usesStoredMm .whole es)

def otherSupiUsesNotCases : List StepCase :=
  [([], [supiMatches], (supiParameters.map usesParameter)),
   ([], [inProviderNetwork, inProviderEquivalent], (equivalentParameters.map usesParameter)),
   ([], [inProviderNetwork], (ownPlmnParameters.map usesParameter))]

/-- The UE uses these parameters only when the SUPI of the USIM is the one stored with them; an indicator, a category definition or the interworking indication only in the network that gave it or an equivalent one; a network-assigned UE radio capability ID only in the PLMN that gave it. -/
abbrev otherSupiUsesNot : Rule (Step usesStoredMm) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase otherSupiUsesNotCases
  demands x := x.done = false
  respected := { facts := [(supiMatches, false)], deed := usesParameter "5G-GUTI", done := false }
  broken := { facts := [(supiMatches, false)], deed := usesParameter "5G-GUTI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherSupiUsesNot.watch : Watch otherSupiUsesNot where read := fun es => onlyAbout (otherSupiUsesNotCases.flatMap (·.2.2)) (ueSteps usesStoredMm .whole es)

def kausfMayGoCases : List StepCase :=
  [([kausfOnUsim], [countersOnUsim], [dropsKausf, setsNoKey])]

/-- When the USIM has a KAUSF but not the two counters the UE may delete the KAUSF with its security context and set the ngKSI to no key available. -/
abbrev kausfMayGo : Rule (Step powersUpWithUsim) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase kausfMayGoCases
  demands x := x.done = true
  respected := { facts := [(kausfOnUsim, true), (countersOnUsim, false)], deed := dropsKausf, done := true }
  broken := { facts := [(kausfOnUsim, true), (countersOnUsim, false)], deed := dropsKausf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def kausfMayGo.watch : Watch kausfMayGo where read := fun es => onlyAbout (kausfMayGoCases.flatMap (·.2.2)) (ueSteps powersUpWithUsim .whole es)

def contextRecordsCases : List StepCase :=
  [([severalRecords, firstContext], [secondContext], [usesRecord1]),
   ([severalRecords, secondContext], [firstContext], [usesRecord2])]

/-- A UE that supports several records of security context stores the first context of an access in record 1 of the file for that access, and the second in record 2. -/
abbrev contextRecords : Rule (Step contextRecorded) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase contextRecordsCases
  demands x := x.done = true
  respected := { facts := [(severalRecords, true), (firstContext, true), (secondContext, false)], deed := usesRecord1, done := true }
  broken := { facts := [(severalRecords, true), (firstContext, true), (secondContext, false)], deed := usesRecord1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextRecords.watch : Watch contextRecords where read := fun es => onlyAbout (contextRecordsCases.flatMap (·.2.2)) (ueSteps contextRecorded .whole es)

def radioIdsKeptCases : List StepCase :=
  [([], [], [holds16RadioIds, tiesRadioConfiguration]),
   ([sameCombination], [], [replacesRadioId])]

/-- The UE can store the last 16 network-assigned UE radio capability IDs or more, stores each with its PLMN and UE radio configuration, and deletes the former one of the same PLMN and configuration. -/
abbrev radioIdsKept : Rule (Step radioIdComes) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase radioIdsKeptCases
  demands x := x.done = true
  respected := { facts := [], deed := holds16RadioIds, done := true }
  broken := { facts := [], deed := holds16RadioIds, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def radioIdsKept.watch : Watch radioIdsKept where read := fun es => onlyAbout (radioIdsKeptCases.flatMap (·.2.2)) (ueSteps radioIdComes .whole es)

def radioIdsOnceCases : List StepCase :=
  [([], [], [keepsTwoRadioIds])]

/-- The UE does not keep two network-assigned UE radio capability IDs for one PLMN and one UE radio configuration. -/
abbrev radioIdsOnce : Rule (Step radioIdComes) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase radioIdsOnceCases
  demands x := x.done = false
  respected := { facts := [], deed := keepsTwoRadioIds, done := false }
  broken := { facts := [], deed := keepsTwoRadioIds, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def radioIdsOnce.watch : Watch radioIdsOnce where read := fun es => onlyAbout (radioIdsOnceCases.flatMap (·.2.2)) (ueSteps radioIdComes .whole es)

def radioIdsMayGoCases : List StepCase :=
  [([otherVersion], [], [dropsRadioIds])]

/-- The UE may delete the IDs stored for the serving PLMN when the one that comes has another Version ID. -/
abbrev radioIdsMayGo : Rule (Step radioIdComes) where
  sources := [⟨"24.501", "C.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase radioIdsMayGoCases
  demands x := x.done = true
  respected := { facts := [(otherVersion, true)], deed := dropsRadioIds, done := true }
  broken := { facts := [(otherVersion, true)], deed := dropsRadioIds, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def radioIdsMayGo.watch : Watch radioIdsMayGo where read := fun es => onlyAbout (radioIdsMayGoCases.flatMap (·.2.2)) (ueSteps radioIdComes .whole es)

def snpnKeepsMmCases : List StepCase :=
  [([], [], ([tiesModesToAccess] ++ snpnParameters.map storesForSnpn ++ snpnProvider.map tiesToProvider)),
   ([bySnpnEntry, entryHasIdentifier], [], [tiesToEntry]),
   ([bySnpnEntry, usimValid], [entryHasIdentifier], [tiesToUsim]),
   ([byPlmnSubscription], [bySnpnEntry], [tiesToPlmnSubscription])]

/-- In SNPN access operation mode, not for onboarding services, the UE stores in the non-volatile memory of the ME the parameters of this list: per subscribed SNPN, with the subscriber identifier of the entry, or with the SUPI of a valid USIM when the entry has none; or, with a credentials holder, per PLMN subscription with the SUPI of its USIM. It stores the identity of the SNPN that gave a parameter, and the access type of an NSSAI inclusion mode. -/
abbrev snpnKeepsMm : Rule (Step storesSnpnMm) where
  sources := [⟨"24.501", "C.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase snpnKeepsMmCases
  demands x := x.done = true
  respected := { facts := [], deed := storesForSnpn "5G-GUTI", done := true }
  broken := { facts := [], deed := storesForSnpn "5G-GUTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnKeepsMm.watch : Watch snpnKeepsMm where read := fun es => onlyAbout (snpnKeepsMmCases.flatMap (·.2.2)) (ueSteps storesSnpnMm .whole es)

def snpnShouldKeepMmCases : List StepCase :=
  [([], [], (snpnShould.map storesForSnpn))]

/-- In SNPN access operation mode the UE should store the allowed NSSAI in the non-volatile memory of the ME, in the same way. -/
abbrev snpnShouldKeepMm : Rule (Step storesSnpnMm) where
  sources := [⟨"24.501", "C.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase snpnShouldKeepMmCases
  demands x := x.done = true
  respected := { facts := [], deed := storesForSnpn "allowed NSSAI", done := true }
  broken := { facts := [], deed := storesForSnpn "allowed NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnShouldKeepMm.watch : Watch snpnShouldKeepMm where read := fun es => onlyAbout (snpnShouldKeepMmCases.flatMap (·.2.2)) (ueSteps storesSnpnMm .whole es)

def snpnMayKeepMmCases : List StepCase :=
  [([], [], (snpnOptional.map storesForSnpn))]

/-- In SNPN access operation mode the UE may store the handling indication for the URSP of non-subscribed SNPNs, the SNPN selection parameters of its PLMN subscription, and the N3AN node configuration information of the ANDSP of the subscribed SNPN. -/
abbrev snpnMayKeepMm : Rule (Step storesSnpnMm) where
  sources := [⟨"24.501", "C.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase snpnMayKeepMmCases
  demands x := x.done = true
  respected := { facts := [], deed := storesForSnpn "handling indication for the URSP of non-subscribed SNPNs", done := true }
  broken := { facts := [], deed := storesForSnpn "handling indication for the URSP of non-subscribed SNPNs", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnMayKeepMm.watch : Watch snpnMayKeepMm where read := fun es => onlyAbout (snpnMayKeepMmCases.flatMap (·.2.2)) (ueSteps storesSnpnMm .whole es)

def onboardingKeepsMmCases : List StepCase :=
  [([], [], (onboardingParameters.map storesForOnboarding))]

/-- A UE that registers or is registered for onboarding services in SNPN stores the parameters of this list. -/
abbrev onboardingKeepsMm : Rule (Step storesOnboardingMm) where
  sources := [⟨"24.501", "C.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase onboardingKeepsMmCases
  demands x := x.done = true
  respected := { facts := [], deed := storesForOnboarding "5G-GUTI", done := true }
  broken := { facts := [], deed := storesForOnboarding "5G-GUTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onboardingKeepsMm.watch : Watch onboardingKeepsMm where read := fun es => onlyAbout (onboardingKeepsMmCases.flatMap (·.2.2)) (ueSteps storesOnboardingMm .whole es)

def snpnOtherSupiDropsCases : List StepCase :=
  [([byPlmnSubscription], [bySnpnEntry, supiMatches], (snpnParameters.map dropsParameter))]

/-- When the parameters are those of a PLMN subscription and the SUPI of its USIM is not the one stored, the UE deletes them. -/
abbrev snpnOtherSupiDrops : Rule (Step usesSnpnMm) where
  sources := [⟨"24.501", "C.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase snpnOtherSupiDropsCases
  demands x := x.done = true
  respected := { facts := [(byPlmnSubscription, true), (bySnpnEntry, false), (supiMatches, false)], deed := dropsParameter "5G-GUTI", done := true }
  broken := { facts := [(byPlmnSubscription, true), (bySnpnEntry, false), (supiMatches, false)], deed := dropsParameter "5G-GUTI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnOtherSupiDrops.watch : Watch snpnOtherSupiDrops where read := fun es => onlyAbout (snpnOtherSupiDropsCases.flatMap (·.2.2)) (ueSteps usesSnpnMm .whole es)

def snpnOtherUsesNotCases : List StepCase :=
  [([byPlmnSubscription], [bySnpnEntry, supiMatches], (snpnParameters.map usesParameter)),
   ([bySnpnEntry], [entryIdentifierMatches, usimIdentifierMatches], (snpnParameters.map usesParameter)),
   ([], [inProviderNetwork, inProviderEquivalent], (snpnEquivalent.map usesParameter)),
   ([], [inProviderNetwork], (ownPlmnParameters.map usesParameter))]

/-- The UE uses the parameters of a PLMN subscription only when the SUPI of its USIM is the one stored, and those of a subscribed SNPN only when the stored subscriber identifier is that of the selected entry or, with no identifier there, that of a valid USIM. It uses an indicator or a category definition only in the SNPN that gave it or an equivalent one, and a network-assigned UE radio capability ID only in the SNPN that gave it. -/
abbrev snpnOtherUsesNot : Rule (Step usesSnpnMm) where
  sources := [⟨"24.501", "C.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase snpnOtherUsesNotCases
  demands x := x.done = false
  respected := { facts := [(byPlmnSubscription, true), (bySnpnEntry, false), (supiMatches, false)], deed := usesParameter "5G-GUTI", done := false }
  broken := { facts := [(byPlmnSubscription, true), (bySnpnEntry, false), (supiMatches, false)], deed := usesParameter "5G-GUTI", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnOtherUsesNot.watch : Watch snpnOtherUsesNot where read := fun es => onlyAbout (snpnOtherUsesNotCases.flatMap (·.2.2)) (ueSteps usesSnpnMm .whole es)

/-- In SNPN access operation mode the UE can store the last 16 network-assigned UE radio capability IDs or more, stores each with its SNPN and UE radio configuration, and deletes the former one of the same SNPN and configuration. -/
abbrev snpnRadioIdsKept : Rule (Step snpnRadioIdComes) where
  sources := [⟨"24.501", "C.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase radioIdsKeptCases
  demands x := x.done = true
  respected := { facts := [], deed := holds16RadioIds, done := true }
  broken := { facts := [], deed := holds16RadioIds, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnRadioIdsKept.watch : Watch snpnRadioIdsKept where read := fun es => onlyAbout (radioIdsKeptCases.flatMap (·.2.2)) (ueSteps snpnRadioIdComes .whole es)

/-- In SNPN access operation mode the UE does not keep two network-assigned UE radio capability IDs for one SNPN and one UE radio configuration. -/
abbrev snpnRadioIdsOnce : Rule (Step snpnRadioIdComes) where
  sources := [⟨"24.501", "C.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase radioIdsOnceCases
  demands x := x.done = false
  respected := { facts := [], deed := keepsTwoRadioIds, done := false }
  broken := { facts := [], deed := keepsTwoRadioIds, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnRadioIdsOnce.watch : Watch snpnRadioIdsOnce where read := fun es => onlyAbout (radioIdsOnceCases.flatMap (·.2.2)) (ueSteps snpnRadioIdComes .whole es)

/-- In SNPN access operation mode the UE may delete the IDs stored for the serving SNPN when the one that comes has another Version ID. -/
abbrev snpnRadioIdsMayGo : Rule (Step snpnRadioIdComes) where
  sources := [⟨"24.501", "C.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase radioIdsMayGoCases
  demands x := x.done = true
  respected := { facts := [(otherVersion, true)], deed := dropsRadioIds, done := true }
  broken := { facts := [(otherVersion, true)], deed := dropsRadioIds, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnRadioIdsMayGo.watch : Watch snpnRadioIdsMayGo where read := fun es => onlyAbout (radioIdsMayGoCases.flatMap (·.2.2)) (ueSteps snpnRadioIdComes .whole es)

end FiveG.Nas
