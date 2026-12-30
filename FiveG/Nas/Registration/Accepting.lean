import FiveG.Nas.Registration.Vocabulary

/-! How the network accepts an initial registration: area, lists, LADN, assistance, timers and features (24.501 5.5.1.2.4) -/
namespace FiveG.Nas

def noChecksInEmergencyCases : List StepCase :=
  [([emergencyTypeAsked], [localRulesRestrict], [checksMobilityRestrictions])]

/-- For an emergency registration, unless local regulations restrict this, the AMF checks neither mobility and access, regional or subscription restrictions nor CAG restrictions. -/
abbrev noChecksInEmergency : Rule (Step processesInitialRequest) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noChecksInEmergencyCases
  demands x := x.done = false
  respected := { facts := [(emergencyTypeAsked, true), (localRulesRestrict, false)], deed := checksMobilityRestrictions, done := false }
  broken := { facts := [(emergencyTypeAsked, true), (localRulesRestrict, false)], deed := checksMobilityRestrictions, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noChecksInEmergency.watch : Watch noChecksInEmergency where read := fun es => onlyAbout (noChecksInEmergencyCases.flatMap (·.2.2)) (networkSteps processesInitialRequest .whole es)

def sendsAcceptWhenAcceptedCases : List StepCase :=
  [([], [], [sendsInitialAccept])]

/-- If the network accepts the initial registration, the AMF sends a REGISTRATION ACCEPT. -/
abbrev sendsAcceptWhenAccepted : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase sendsAcceptWhenAcceptedCases
  demands x := x.done = true
  respected := { facts := [], deed := sendsInitialAccept, done := true }
  broken := { facts := [], deed := sendsInitialAccept, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsAcceptWhenAccepted.watch : Watch sendsAcceptWhenAccepted where read := fun es => onlyAbout (sendsAcceptWhenAcceptedCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def storesUeCapabilitiesCases : List StepCase :=
  [([], [], [storesCapabilityOctets])]

/-- The AMF stores all the octets of the 5GMM capability, S1 UE network capability and UE security capability that the REGISTRATION REQUEST has, up to the maximum length defined for each. -/
abbrev storesUeCapabilities : Rule (Step acceptsInitial) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase storesUeCapabilitiesCases
  demands x := x.done = true
  respected := { facts := [], deed := storesCapabilityOctets, done := true }
  broken := { facts := [], deed := storesCapabilityOctets, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesUeCapabilities.watch : Watch storesUeCapabilities where read := fun es => onlyAbout (storesUeCapabilitiesCases.flatMap (·.2.2)) (networkSteps acceptsInitial .whole es)

def assignsTaiListCases : List StepCase :=
  [([], [wholePlmnArea, forUpdate], [givesTaiList])]

/-- The AMF assigns a TAI list as registration area and puts it in the REGISTRATION ACCEPT, unless it indicates that the whole PLMN is the registration area. -/
abbrev assignsTaiList : Rule (Step acceptsInitialArea) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase assignsTaiListCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (wholePlmnArea, false)], deed := givesTaiList, done := true }
  broken := { facts := [(forUpdate, false), (wholePlmnArea, false)], deed := givesTaiList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assignsTaiList.watch : Watch assignsTaiList where read := fun es => onlyAbout (assignsTaiListCases.flatMap (·.2.2)) (networkSteps acceptsInitialArea .whole es)

def limitsTaiListCases : List StepCase :=
  [([wholePlmnArea], [], [givesTaiList]),
   ([], [], [mixesNbTais]),
   ([cameOverNon3gpp], [forUpdate], [givesSeveralTais])]

/-- The AMF assigns no TAI list if it indicates the whole PLMN as registration area; no list that mixes tracking areas in NB-N1 mode with others; and only a single TAI when the request came over non-3GPP access. -/
abbrev limitsTaiList : Rule (Step acceptsInitialArea) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase limitsTaiListCases
  demands x := x.done = false
  respected := { facts := [(wholePlmnArea, true)], deed := givesTaiList, done := false }
  broken := { facts := [(wholePlmnArea, true)], deed := givesTaiList, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def limitsTaiList.watch : Watch limitsTaiList where read := fun es => onlyAbout (limitsTaiListCases.flatMap (·.2.2)) (networkSteps acceptsInitialArea .whole es)

def mayGiveAreaListsCases : List StepCase :=
  [([], [], [givesServiceArea]),
   ([], [amfOfSnpn], [givesEquivalentPlmns]),
   ([amfOfSnpn, uePutEsi], [onboardingAsked, forUpdate], [givesEquivalentSnpns]),
   ([forUpdate, amfOfSnpn, uePutEsi], [registeredForOnboarding], [givesEquivalentSnpns])]

/-- The AMF may include service area restrictions; the AMF of a PLMN, a list of equivalent PLMNs; the AMF of an SNPN, a list of equivalent SNPNs if the UE set the ESI bit and the registration is not for onboarding services. -/
abbrev mayGiveAreaLists : Rule (Step acceptsInitialArea) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveAreaListsCases
  demands x := x.done = true
  respected := { facts := [], deed := givesServiceArea, done := true }
  broken := { facts := [], deed := givesServiceArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveAreaLists.watch : Watch mayGiveAreaLists where read := fun es => onlyAbout (mayGiveAreaListsCases.flatMap (·.2.2)) (networkSteps acceptsInitialArea .whole es)

def noWrongEquivalentsCases : List StepCase :=
  [([], [amfOfSnpn], [givesEquivalentSnpns]),
   ([amfOfSnpn], [], [givesEquivalentPlmns]),
   ([amfOfSnpn], [uePutEsi], [givesEquivalentSnpns]),
   ([onboardingAsked], [forUpdate], [givesEquivalentSnpns]),
   ([forUpdate, registeredForOnboarding], [], [givesEquivalentSnpns])]

/-- The AMF of a PLMN gives no list of equivalent SNPNs, and that of an SNPN no list of equivalent PLMNs. The AMF of an SNPN gives no list of equivalent SNPNs to a UE that did not set the ESI bit or that registers for onboarding services in SNPN. -/
abbrev noWrongEquivalents : Rule (Step acceptsInitialArea) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noWrongEquivalentsCases
  demands x := x.done = false
  respected := { facts := [(amfOfSnpn, false)], deed := givesEquivalentSnpns, done := false }
  broken := { facts := [(amfOfSnpn, false)], deed := givesEquivalentSnpns, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noWrongEquivalents.watch : Watch noWrongEquivalents where read := fun es => onlyAbout (noWrongEquivalentsCases.flatMap (·.2.2)) (networkSteps acceptsInitialArea .whole es)

def renewsGutiCases : List StepCase :=
  [([], [gutiAlreadyRenewed, forUpdate], [givesNewGuti])]

/-- The 5G-GUTI is reallocated within the initial registration: unless a configuration update gave a new one meanwhile, the AMF puts the new 5G-GUTI in the REGISTRATION ACCEPT with the TAI list. -/
abbrev renewsGuti : Rule (Step acceptsInitialArea) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase renewsGutiCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (gutiAlreadyRenewed, false)], deed := givesNewGuti, done := true }
  broken := { facts := [(forUpdate, false), (gutiAlreadyRenewed, false)], deed := givesNewGuti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def renewsGuti.watch : Watch renewsGuti where read := fun es => onlyAbout (renewsGutiCases.flatMap (·.2.2)) (networkSteps acceptsInitialArea .whole es)

def givesCagListWhenNeededCases : List StepCase :=
  [([cagUpdateNeeded], [], [givesCagListInAccept])]

/-- If the CAG information list of a UE that set the CAG bit needs an update, the AMF includes it, in either of the two IEs for it. -/
abbrev givesCagListWhenNeeded : Rule (Step acceptsInitialArea) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesCagListWhenNeededCases
  demands x := x.done = true
  respected := { facts := [(cagUpdateNeeded, true)], deed := givesCagListInAccept, done := true }
  broken := { facts := [(cagUpdateNeeded, true)], deed := givesCagListInAccept, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesCagListWhenNeeded.watch : Watch givesCagListWhenNeeded where read := fun es => onlyAbout (givesCagListWhenNeededCases.flatMap (·.2.2)) (networkSteps acceptsInitialArea .whole es)

def noExtendedCagWithoutSupportCases : List StepCase :=
  [([], [ueTakesExtendedCag], [givesCagInExtended])]

/-- The CAG information list does not go in the Extended CAG information list IE if the UE does not support the extended list. -/
abbrev noExtendedCagWithoutSupport : Rule (Step acceptsInitialArea) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noExtendedCagWithoutSupportCases
  demands x := x.done = false
  respected := { facts := [(ueTakesExtendedCag, false)], deed := givesCagInExtended, done := false }
  broken := { facts := [(ueTakesExtendedCag, false)], deed := givesCagInExtended, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noExtendedCagWithoutSupport.watch : Watch noExtendedCagWithoutSupport where read := fun es => onlyAbout (noExtendedCagWithoutSupportCases.flatMap (·.2.2)) (networkSteps acceptsInitialArea .whole es)

def determinesLadnDnnsCases : List StepCase :=
  [([ladnIndicationCame, ladnNamesCame, ladnSubscribed], [], [ladnAsRequested]),
   ([ladnIndicationCame, wildcardSubscribed], [ladnNamesCame], [ladnAsConfigured]),
   ([ladnIndicationCame], [ladnNamesCame, wildcardSubscribed], [ladnAsSubscribed]),
   ([ladnIndicationCame, ladnNamesCame, noAskedNameSubscribed], [wildcardSubscribed], [ladnAsSubscribed]),
   ([], [ladnIndicationCame], [ladnAsSubscribed])]

/-- The LADN DNNs of the UE are always among those whose LADN service area meets the current registration area. If the UE names some and its subscription has them or the wildcard DNN, they are those named; if it names none and is subscribed to the wildcard DNN, those configured in the AMF; if it names none without the wildcard, if it names only DNNs out of its subscription, or if the request has no LADN indication IE, those of its subscribed DNN list. -/
abbrev determinesLadnDnns : Rule (Step determinesLadn) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase determinesLadnDnnsCases
  demands x := x.done = true
  respected := { facts := [(ladnIndicationCame, true), (ladnNamesCame, true), (ladnSubscribed, true)], deed := ladnAsRequested, done := true }
  broken := { facts := [(ladnIndicationCame, true), (ladnNamesCame, true), (ladnSubscribed, true)], deed := ladnAsRequested, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def determinesLadnDnns.watch : Watch determinesLadnDnns where read := fun es => onlyAbout (determinesLadnDnnsCases.flatMap (·.2.2)) (networkSteps determinesLadn .whole es)

def wildcardIsNoLadnCases : List StepCase :=
  [([], [ladnIndicationCame], [ladnTakesWildcard])]

/-- Without the LADN indication IE, the wildcard DNN of the subscribed DNN list is not taken as an LADN DNN. -/
abbrev wildcardIsNoLadn : Rule (Step determinesLadn) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase wildcardIsNoLadnCases
  demands x := x.done = false
  respected := { facts := [(ladnIndicationCame, false)], deed := ladnTakesWildcard, done := false }
  broken := { facts := [(ladnIndicationCame, false)], deed := ladnTakesWildcard, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wildcardIsNoLadn.watch : Watch wildcardIsNoLadn where read := fun es => onlyAbout (wildcardIsNoLadnCases.flatMap (·.2.2)) (networkSteps determinesLadn .whole es)

def givesLadnInformationCases : List StepCase :=
  [([hasLadnInfo], [forUpdate], [givesLadnInfo]),
   ([uePutLadnDs, hasExtendedLadnInfo], [forUpdate], [givesExtendedLadnInfo])]

/-- The AMF gives the LADN information in the LADN information IE, and the extended LADN information, if it has it for a UE that set the LADN-DS bit, in the Extended LADN information IE. -/
abbrev givesLadnInformation : Rule (Step givesLadnInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesLadnInformationCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (hasLadnInfo, true)], deed := givesLadnInfo, done := true }
  broken := { facts := [(forUpdate, false), (hasLadnInfo, true)], deed := givesLadnInfo, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesLadnInformation.watch : Watch givesLadnInformation where read := fun es => onlyAbout (givesLadnInformationCases.flatMap (·.2.2)) (networkSteps givesLadnInAccept .whole es)

def mayTurnExtendedLadnCases : List StepCase :=
  [([ladnForOneSlice, hasExtendedLadnInfo], [uePutLadnDs, hasLadnInfo], [ladnOutOfExtended])]

/-- For a UE that does not support LADN per DNN and S-NSSAI and is subscribed to the LADN DNN for a single S-NSSAI, an AMF that has extended LADN information but no LADN information may give the service area of the first as LADN information. -/
abbrev mayTurnExtendedLadn : Rule (Step givesLadnInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayTurnExtendedLadnCases
  demands x := x.done = true
  respected := { facts := [(ladnForOneSlice, true), (hasExtendedLadnInfo, true), (uePutLadnDs, false), (hasLadnInfo, false)], deed := ladnOutOfExtended, done := true }
  broken := { facts := [(ladnForOneSlice, true), (hasExtendedLadnInfo, true), (uePutLadnDs, false), (hasLadnInfo, false)], deed := ladnOutOfExtended, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayTurnExtendedLadn.watch : Watch mayTurnExtendedLadn where read := fun es => onlyAbout (mayTurnExtendedLadnCases.flatMap (·.2.2)) (networkSteps givesLadnInAccept .whole es)

def noLadnWithoutInformationCases : List StepCase :=
  [([], [uePutLadnDs, hasLadnInfo, hasExtendedLadnInfo], [givesAnyLadnInfo])]

/-- The AMF gives no LADN information to a UE that does not support LADN per DNN and S-NSSAI if it has neither LADN information nor extended LADN information. -/
abbrev noLadnWithoutInformation : Rule (Step givesLadnInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noLadnWithoutInformationCases
  demands x := x.done = false
  respected := { facts := [(uePutLadnDs, false), (hasLadnInfo, false), (hasExtendedLadnInfo, false)], deed := givesAnyLadnInfo, done := false }
  broken := { facts := [(uePutLadnDs, false), (hasLadnInfo, false), (hasExtendedLadnInfo, false)], deed := givesAnyLadnInfo, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noLadnWithoutInformation.watch : Watch noLadnWithoutInformation where read := fun es => onlyAbout (noLadnWithoutInformationCases.flatMap (·.2.2)) (networkSteps givesLadnInAccept .whole es)

def givesWusAssistanceCases : List StepCase :=
  [([takesWus], [], [determinesWus]),
   ([takesWus], [emergencyTypeAsked, forUpdate], [givesWusInAccept]),
   ([forUpdate, takesWus], [hasEmergencySession], [givesWusInAccept])]

/-- Accepting WUS assistance for a UE that supports it, the AMF determines and stores the negotiated paging probability, and gives it in the REGISTRATION ACCEPT unless the registration is for emergency services. -/
abbrev givesWusAssistance : Rule (Step givesAssistanceInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesWusAssistanceCases
  demands x := x.done = true
  respected := { facts := [(takesWus, true)], deed := determinesWus, done := true }
  broken := { facts := [(takesWus, true)], deed := determinesWus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesWusAssistance.watch : Watch givesWusAssistance where read := fun es => onlyAbout (givesWusAssistanceCases.flatMap (·.2.2)) (networkSteps givesAssistanceInAccept .whole es)

def givesPeipsAssistanceCases : List StepCase :=
  [([takesPeips], [], [determinesPeips, givesPeipsInRegistration])]

/-- Accepting PEIPS assistance for a UE that set the NR-PSSI bit, the AMF determines the Paging subgroup ID, stores the assistance information with it, and gives it in the REGISTRATION ACCEPT or in a CONFIGURATION UPDATE COMMAND of the registration. -/
abbrev givesPeipsAssistance : Rule (Step givesAssistanceInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesPeipsAssistanceCases
  demands x := x.done = true
  respected := { facts := [(takesPeips, true)], deed := determinesPeips, done := true }
  broken := { facts := [(takesPeips, true)], deed := determinesPeips, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesPeipsAssistance.watch : Watch givesPeipsAssistance where read := fun es => onlyAbout (givesPeipsAssistanceCases.flatMap (·.2.2)) (networkSteps givesAssistanceInAccept .whole es)

def givesLpWuspsAssistanceCases : List StepCase :=
  [([takesLpWusps], [], [determinesLpWusps, givesLpWuspsInAccept])]

/-- Accepting LP-WUSPS assistance for a UE that set the bit for it, the AMF determines the paging subgroup ID for it, stores the assistance information with it and gives it in the REGISTRATION ACCEPT. -/
abbrev givesLpWuspsAssistance : Rule (Step givesAssistanceInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesLpWuspsAssistanceCases
  demands x := x.done = true
  respected := { facts := [(takesLpWusps, true)], deed := determinesLpWusps, done := true }
  broken := { facts := [(takesLpWusps, true)], deed := determinesLpWusps, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesLpWuspsAssistance.watch : Watch givesLpWuspsAssistance where read := fun es => onlyAbout (givesLpWuspsAssistanceCases.flatMap (·.2.2)) (networkSteps givesAssistanceInAccept .whole es)

def mayWeighProbabilityCases : List StepCase :=
  [([takesWus, probabilityCame], [], [weighsProbability]),
   ([takesPeips, probabilityCame], [], [weighsProbability]),
   ([takesLpWusps, probabilityCame], [], [weighsProbability])]

/-- For each of the three, the AMF may consider the paging probability that the UE gave. -/
abbrev mayWeighProbability : Rule (Step givesAssistanceInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayWeighProbabilityCases
  demands x := x.done = true
  respected := { facts := [(takesWus, true), (probabilityCame, true)], deed := weighsProbability, done := true }
  broken := { facts := [(takesWus, true), (probabilityCame, true)], deed := weighsProbability, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayWeighProbability.watch : Watch mayWeighProbability where read := fun es => onlyAbout (mayWeighProbabilityCases.flatMap (·.2.2)) (networkSteps givesAssistanceInAccept .whole es)

def givesLpWusStatusCases : List StepCase :=
  [([mayDisableLpWus, wantsLpWusOff], [], [saysLpWusOff]),
   ([mayDisableLpWus, storedLpWusOff], [wantsLpWusOff], [saysLpWusOn])]

/-- For a UE that set the LWD bit, an AMF that supports LP-WUS disabling says in the LP-WUS status IE that LP-WUS is disabled when it determines to disable it, and that it is enabled when it determines not to while the 5GMM context says disabled. -/
abbrev givesLpWusStatus : Rule (Step givesAssistanceInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesLpWusStatusCases
  demands x := x.done = true
  respected := { facts := [(mayDisableLpWus, true), (wantsLpWusOff, true)], deed := saysLpWusOff, done := true }
  broken := { facts := [(mayDisableLpWus, true), (wantsLpWusOff, true)], deed := saysLpWusOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesLpWusStatus.watch : Watch givesLpWusStatus where read := fun es => onlyAbout (givesLpWusStatusCases.flatMap (·.2.2)) (networkSteps givesAssistanceInAccept .whole es)

def givesUnavailabilityInAcceptCases : List StepCase :=
  [([takesUnavailability], [], [setsCapability "UN-PER"]),
   ([takesUnavailability, foundUnavailabilityDuration], [forUpdate], [givesUnavailabilityDuration]),
   ([takesUnavailability, foundUnavailabilityStart], [forUpdate], [givesUnavailabilityStart])]

/-- Accepting the unavailability period for a UE that set the UN-PER bit, the AMF sets this bit too; it stores and gives in the Unavailability configuration IE the duration and the start that it could determine from satellite coverage information, the duration for a UE registered over satellite NG-RAN access. -/
abbrev givesUnavailabilityInAccept : Rule (Step givesAssistanceInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesUnavailabilityInAcceptCases
  demands x := x.done = true
  respected := { facts := [(takesUnavailability, true)], deed := setsCapability "UN-PER", done := true }
  broken := { facts := [(takesUnavailability, true)], deed := setsCapability "UN-PER", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesUnavailabilityInAccept.watch : Watch givesUnavailabilityInAccept where read := fun es => onlyAbout (givesUnavailabilityInAcceptCases.flatMap (·.2.2)) (networkSteps givesAssistanceInAccept .whole es)

def mayFitUpdateTimerCases : List StepCase :=
  [([takesUnavailability], [], [fitsUpdateTimer])]

/-- The AMF may derive the periodic registration update timer from the duration or the start of the unavailability period that it determined, from the discontinuous coverage maximum time offset, or from several of them. -/
abbrev mayFitUpdateTimer : Rule (Step givesAssistanceInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayFitUpdateTimerCases
  demands x := x.done = true
  respected := { facts := [(takesUnavailability, true)], deed := fitsUpdateTimer, done := true }
  broken := { facts := [(takesUnavailability, true)], deed := fitsUpdateTimer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayFitUpdateTimer.watch : Watch mayFitUpdateTimer where read := fun es => onlyAbout (mayFitUpdateTimerCases.flatMap (·.2.2)) (networkSteps givesAssistanceInAccept .whole es)

def givesMicoWhenAskedCases : List StepCase :=
  [([micoCame, takesMico], [], [givesMico]),
   ([activeTimeCame, takesMico, acceptsActiveTime], [], [givesActiveTime]),
   ([takesMico, t3512Came], [], [heedsAskedT3512])]

/-- The AMF gives the MICO indication when the UE sent it and the AMF supports and accepts MICO mode, and then an active time value if the UE asked for one and the AMF accepts it. It takes account of the T3512 value requested. -/
abbrev givesMicoWhenAsked : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesMicoWhenAskedCases
  demands x := x.done = true
  respected := { facts := [(micoCame, true), (takesMico, true)], deed := givesMico, done := true }
  broken := { facts := [(micoCame, true), (takesMico, true)], deed := givesMico, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesMicoWhenAsked.watch : Watch givesMicoWhenAsked where read := fun es => onlyAbout (givesMicoWhenAskedCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def noMicoOtherwiseCases : List StepCase :=
  [([], [micoCame], [givesMico]),
   ([], [takesMico], [givesMico])]

/-- The AMF gives no MICO indication to a UE that did not send one, or if it does not support or accept MICO mode. -/
abbrev noMicoOtherwise : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noMicoOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(micoCame, false)], deed := givesMico, done := false }
  broken := { facts := [(micoCame, false)], deed := givesMico, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMicoOtherwise.watch : Watch noMicoOtherwise where read := fun es => onlyAbout (noMicoOtherwiseCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def mayDetailMicoCases : List StepCase :=
  [([micoCame, takesMico], [], [saysWholePlmnArea]),
   ([micoCame, takesMico, strictTimerCame], [], [saysStrictTimer]),
   ([forUpdate, micoCame, takesMico, strictTimerCame], [cameOverNon3gpp], [givesT3512])]

/-- In the MICO indication, the AMF may say that the whole PLMN is the registration area and, if the UE said that it supports it, that the strictly periodic registration timer is supported. -/
abbrev mayDetailMico : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayDetailMicoCases
  demands x := x.done = true
  respected := { facts := [(micoCame, true), (takesMico, true)], deed := saysWholePlmnArea, done := true }
  broken := { facts := [(micoCame, true), (takesMico, true)], deed := saysWholePlmnArea, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDetailMico.watch : Watch mayDetailMico where read := fun es => onlyAbout (mayDetailMicoCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def timerOfTheAccessCases : List StepCase :=
  [([], [cameOverNon3gpp, forUpdate], [givesT3512])]

/-- The REGISTRATION ACCEPT of an initial registration has the T3512 value for a request sent over 3GPP access. The non-3GPP de-registration timer value is only allowed for a request over non-3GPP access, not required (8.2.7.17). -/
abbrev timerOfTheAccess : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "8.2.7.16"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase timerOfTheAccessCases
  demands x := x.done = true
  respected := { facts := [(cameOverNon3gpp, false), (forUpdate, false)], deed := givesT3512, done := true }
  broken := { facts := [(cameOverNon3gpp, false), (forUpdate, false)], deed := givesT3512, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timerOfTheAccess.watch : Watch timerOfTheAccess where read := fun es => onlyAbout (timerOfTheAccessCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def noTimerOfOtherAccessCases : List StepCase :=
  [([cameOverNon3gpp], [], [givesT3512]),
   ([], [cameOverNon3gpp], [givesNon3gppTimer])]

/-- The REGISTRATION ACCEPT has the timer of the access of the request only: no T3512 value for a request over non-3GPP access, no non-3GPP de-registration timer value for one over 3GPP access. -/
abbrev noTimerOfOtherAccess : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noTimerOfOtherAccessCases
  demands x := x.done = false
  respected := { facts := [(cameOverNon3gpp, true)], deed := givesT3512, done := false }
  broken := { facts := [(cameOverNon3gpp, true)], deed := givesT3512, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTimerOfOtherAccess.watch : Watch noTimerOfOtherAccess where read := fun es => onlyAbout (noTimerOfOtherAccessCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def mayGiveGapTimeCases : List StepCase :=
  [([sgcCame, hasGapTime], [], [givesGapTime])]

/-- The AMF may give the service gap time as T3447 value if the UE indicated support of service gap control and the 5GMM context has such a value. -/
abbrev mayGiveGapTime : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveGapTimeCases
  demands x := x.done = true
  respected := { facts := [(sgcCame, true), (hasGapTime, true)], deed := givesGapTime, done := true }
  broken := { facts := [(sgcCame, true), (hasGapTime, true)], deed := givesGapTime, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveGapTime.watch : Watch mayGiveGapTime where read := fun es => onlyAbout (mayGiveGapTimeCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def noGapTimeOtherwiseCases : List StepCase :=
  [([], [sgcCame], [givesGapTime]),
   ([], [hasGapTime], [givesGapTime])]

/-- The AMF gives no T3447 value to a UE that did not indicate support of service gap control, or without a service gap time value in the 5GMM context. -/
abbrev noGapTimeOtherwise : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noGapTimeOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(sgcCame, false)], deed := givesGapTime, done := false }
  broken := { facts := [(sgcCame, false)], deed := givesGapTime, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noGapTimeOtherwise.watch : Watch noGapTimeOtherwise where read := fun es => onlyAbout (noGapTimeOtherwiseCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def ignoresFollowOnInGapCases : List StepCase :=
  [([runsT3447Here, followOnCame], [servesHighPriorityUe, emergencyTypeAsked, forUpdate], [ignoresFollowOn])]

/-- While T3447 runs in the AMF, it ignores Follow-on request pending, unless the UE is configured for high priority access in the selected PLMN or the registration is an emergency one. -/
abbrev ignoresFollowOnInGap : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase ignoresFollowOnInGapCases
  demands x := x.done = true
  respected := { facts := [(forUpdate, false), (runsT3447Here, true), (followOnCame, true), (servesHighPriorityUe, false), (emergencyTypeAsked, false)], deed := ignoresFollowOn, done := true }
  broken := { facts := [(forUpdate, false), (runsT3447Here, true), (followOnCame, true), (servesHighPriorityUe, false), (emergencyTypeAsked, false)], deed := ignoresFollowOn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoresFollowOnInGap.watch : Watch ignoresFollowOnInGap where read := fun es => onlyAbout (ignoresFollowOnInGapCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def heedsFollowOnInGapCases : List StepCase :=
  [([runsT3447Here, followOnCame, servesHighPriorityUe], [forUpdate], [ignoresFollowOn]),
   ([runsT3447Here, followOnCame, emergencyTypeAsked], [forUpdate], [ignoresFollowOn])]

/-- While T3447 runs, the AMF does not ignore Follow-on request pending from a UE configured for high priority access in the selected PLMN, nor in an emergency registration. -/
abbrev heedsFollowOnInGap : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase heedsFollowOnInGapCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, false), (runsT3447Here, true), (followOnCame, true), (servesHighPriorityUe, true)], deed := ignoresFollowOn, done := false }
  broken := { facts := [(forUpdate, false), (runsT3447Here, true), (followOnCame, true), (servesHighPriorityUe, true)], deed := ignoresFollowOn, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heedsFollowOnInGap.watch : Watch heedsFollowOnInGap where read := fun es => onlyAbout (heedsFollowOnInGapCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def givesCiotInAcceptCases : List StepCase :=
  [([takesControlPlaneCiot], [], [setsCapability "Control plane CIoT 5GS optimization"]),
   ([congestedControlPlane], [], [givesT3448WhenCongested]),
   ([truncatesTmsi], [], [givesTruncation])]

/-- The AMF sets the Control plane CIoT 5GS optimization bit when it accepts this optimization that the UE requested and supports; gives the T3448 value when it activates the congestion control for user data via the control plane; and, if so configured, gives the truncated 5G-S-TMSI configuration to a UE in NB-N1 mode that uses the optimization. -/
abbrev givesCiotInAccept : Rule (Step givesTimersInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesCiotInAcceptCases
  demands x := x.done = true
  respected := { facts := [(takesControlPlaneCiot, true)], deed := setsCapability "Control plane CIoT 5GS optimization", done := true }
  broken := { facts := [(takesControlPlaneCiot, true)], deed := setsCapability "Control plane CIoT 5GS optimization", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesCiotInAccept.watch : Watch givesCiotInAccept where read := fun es => onlyAbout (givesCiotInAcceptCases.flatMap (·.2.2)) (networkSteps givesTimersInAccept .whole es)

def mayGiveCapabilityIdCases : List StepCase :=
  [([uePutRacs], [], [givesCapabilityId, givesCapabilityIdDeletion])]

/-- To a UE that is not in NB-N1 mode and set the RACS bit, the AMF may give a UE radio capability ID or a deletion indication for it. -/
abbrev mayGiveCapabilityId : Rule (Step givesFeaturesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveCapabilityIdCases
  demands x := x.done = true
  respected := { facts := [(uePutRacs, true)], deed := givesCapabilityId, done := true }
  broken := { facts := [(uePutRacs, true)], deed := givesCapabilityId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveCapabilityId.watch : Watch mayGiveCapabilityId where read := fun es => onlyAbout (mayGiveCapabilityIdCases.flatMap (·.2.2)) (networkSteps givesFeaturesInAccept .whole es)

def oneCapabilityIeCases : List StepCase :=
  [([uePutRacs], [], [givesBothCapabilityIes])]

/-- The AMF gives a UE radio capability ID or a deletion indication for it, not both. -/
abbrev oneCapabilityIe : Rule (Step givesFeaturesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase oneCapabilityIeCases
  demands x := x.done = false
  respected := { facts := [(uePutRacs, true)], deed := givesBothCapabilityIes, done := false }
  broken := { facts := [(uePutRacs, true)], deed := givesBothCapabilityIes, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneCapabilityIe.watch : Watch oneCapabilityIe where read := fun es => onlyAbout (oneCapabilityIeCases.flatMap (·.2.2)) (networkSteps givesFeaturesInAccept .whole es)

def mayGiveDisasterListsCases : List StepCase :=
  [([ueSupportsMintAny], [], [givesDisasterPlmnList, givesDisasterRoamingRange, givesDisasterReturnRange])]

/-- To a UE that supports MINT, MINT-EPS or both, the AMF may give the list of PLMNs to be used in disaster condition, the disaster roaming wait range and the disaster return wait range. -/
abbrev mayGiveDisasterLists : Rule (Step givesFeaturesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayGiveDisasterListsCases
  demands x := x.done = true
  respected := { facts := [(ueSupportsMintAny, true)], deed := givesDisasterPlmnList, done := true }
  broken := { facts := [(ueSupportsMintAny, true)], deed := givesDisasterPlmnList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveDisasterLists.watch : Watch mayGiveDisasterLists where read := fun es => onlyAbout (mayGiveDisasterListsCases.flatMap (·.2.2)) (networkSteps givesFeaturesInAccept .whole es)

def noDisasterListsWithoutMintCases : List StepCase :=
  [([], [ueSupportsMintAny], [givesDisasterPlmnList, givesDisasterRoamingRange, givesDisasterReturnRange])]

/-- To a UE that supports neither MINT nor MINT-EPS, the AMF gives none of the list of PLMNs to be used in disaster condition, the disaster roaming wait range and the disaster return wait range. -/
abbrev noDisasterListsWithoutMint : Rule (Step givesFeaturesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noDisasterListsWithoutMintCases
  demands x := x.done = false
  respected := { facts := [(ueSupportsMintAny, false)], deed := givesDisasterPlmnList, done := false }
  broken := { facts := [(ueSupportsMintAny, false)], deed := givesDisasterPlmnList, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noDisasterListsWithoutMint.watch : Watch noDisasterListsWithoutMint where read := fun es => onlyAbout (noDisasterListsWithoutMintCases.flatMap (·.2.2)) (networkSteps givesFeaturesInAccept .whole es)

def givesSatelliteForbiddenTaisCases : List StepCase :=
  [([someTaisForbidden], [], [givesListsOfForbiddenTais])]

/-- If some but not all of the TAIs that the satellite NG-RAN gave are forbidden for roaming or for regional provision of service, the AMF includes them in the IE of the kind concerned, or in both. -/
abbrev givesSatelliteForbiddenTais : Rule (Step givesFeaturesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesSatelliteForbiddenTaisCases
  demands x := x.done = true
  respected := { facts := [(someTaisForbidden, true)], deed := givesListsOfForbiddenTais, done := true }
  broken := { facts := [(someTaisForbidden, true)], deed := givesListsOfForbiddenTais, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesSatelliteForbiddenTais.watch : Watch givesSatelliteForbiddenTais where read := fun es => onlyAbout (givesSatelliteForbiddenTaisCases.flatMap (·.2.2)) (networkSteps givesFeaturesInAccept .whole es)

def mayAskReconnectionCases : List StepCase :=
  [([uePutRanTiming], [], [asksReconnection])]

/-- The AMF may request a reconnection after a change of RAN timing synchronization status from a UE that set the RANtiming bit. -/
abbrev mayAskReconnection : Rule (Step givesFeaturesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayAskReconnectionCases
  demands x := x.done = true
  respected := { facts := [(uePutRanTiming, true)], deed := asksReconnection, done := true }
  broken := { facts := [(uePutRanTiming, true)], deed := asksReconnection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskReconnection.watch : Watch mayAskReconnection where read := fun es => onlyAbout (mayAskReconnectionCases.flatMap (·.2.2)) (networkSteps givesFeaturesInAccept .whole es)

def answersMobileIabCases : List StepCase :=
  [([mobileIabCame, mbsrUeAuthorized], [], [saysMbsrAuthorized]),
   ([mobileIabCame, mbsrPlainAllowed], [], [saysMbsrPlain])]

/-- After a mobile IAB-indication over N2, the AMF says in the Feature authorization indication IE whether the UE is authorized to operate as MBSR or is only allowed to operate as a UE. -/
abbrev answersMobileIab : Rule (Step givesFeaturesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase answersMobileIabCases
  demands x := x.done = true
  respected := { facts := [(mobileIabCame, true), (mbsrUeAuthorized, true)], deed := saysMbsrAuthorized, done := true }
  broken := { facts := [(mobileIabCame, true), (mbsrUeAuthorized, true)], deed := saysMbsrAuthorized, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersMobileIab.watch : Watch answersMobileIab where read := fun es => onlyAbout (answersMobileIabCases.flatMap (·.2.2)) (networkSteps givesFeaturesInAccept .whole es)

def givesPositioningBitsCases : List StepCase :=
  [([takesUpp], [], [setsCapability "LCS-UPP"]),
   ([takesSupl], [], [setsCapability "SUPL"]),
   ([takesManyUpp], [], [setsCapability "MLCSUP", setsCapability "LCS-UPP"])]

/-- In the 5GS network feature support IE, the AMF sets the bits of the positioning solutions that the UE supports and that it supports and accepts: LCS-UPP, SUPL, and, for several LCS secured user plane connections, MLCSUP with LCS-UPP. -/
abbrev givesPositioningBits : Rule (Step givesFeaturesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase givesPositioningBitsCases
  demands x := x.done = true
  respected := { facts := [(takesUpp, true)], deed := setsCapability "LCS-UPP", done := true }
  broken := { facts := [(takesUpp, true)], deed := setsCapability "LCS-UPP", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesPositioningBits.watch : Watch givesPositioningBits where read := fun es => onlyAbout (givesPositioningBitsCases.flatMap (·.2.2)) (networkSteps givesFeaturesInAccept .whole es)

def givesFacilityBitCases : List StepCase :=
  [([takesFacility], [], [setsCapability "EF5L"])]

/-- The network sets the EF5L bit when the UE set it and the network supports and accepts the ExtendedFacility IE for 5G LCS. -/
abbrev givesFacilityBit : Rule (Step givesFeaturesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase givesFacilityBitCases
  demands x := x.done = true
  respected := { facts := [(takesFacility, true)], deed := setsCapability "EF5L", done := true }
  broken := { facts := [(takesFacility, true)], deed := setsCapability "EF5L", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesFacilityBit.watch : Watch givesFacilityBit where read := fun es => onlyAbout (givesFacilityBitCases.flatMap (·.2.2)) (networkSteps givesFeaturesInAccept .whole es)

def startsUuaaInRegistrationCases : List StepCase :=
  [([uavIdCame, uuaaDue], [uuaaAlreadyGood, cameOverNon3gpp], [startsUuaa, saysUuaaPending])]

/-- For a UE that gave its CAA-level UAV ID over 3GPP access, with a valid aerial subscription, if operator policy wants UUAA during the registration and the context has no valid successful result, the AMF initiates UUAA-MM with the UAS-NF, says in the REGISTRATION ACCEPT that it is pending and stores that. -/
abbrev startsUuaaInRegistration : Rule (Step handlesUasInInitial) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase startsUuaaInRegistrationCases
  demands x := x.done = true
  respected := { facts := [(uavIdCame, true), (uuaaDue, true), (uuaaAlreadyGood, false), (cameOverNon3gpp, false)], deed := startsUuaa, done := true }
  broken := { facts := [(uavIdCame, true), (uuaaDue, true), (uuaaAlreadyGood, false), (cameOverNon3gpp, false)], deed := startsUuaa, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def startsUuaaInRegistration.watch : Watch startsUuaaInRegistration where read := fun es => onlyAbout (startsUuaaInRegistrationCases.flatMap (·.2.2)) (networkSteps handlesUasInInitial .whole es)

def noUuaaMmOverNon3gppCases : List StepCase :=
  [([cameOverNon3gpp], [forUpdate], [startsUuaa])]

/-- The AMF does not initiate UUAA-MM for a request received over non-3GPP access. -/
abbrev noUuaaMmOverNon3gpp : Rule (Step handlesUasInInitial) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noUuaaMmOverNon3gppCases
  demands x := x.done = false
  respected := { facts := [(forUpdate, false), (cameOverNon3gpp, true)], deed := startsUuaa, done := false }
  broken := { facts := [(forUpdate, false), (cameOverNon3gpp, true)], deed := startsUuaa, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUuaaMmOverNon3gpp.watch : Watch noUuaaMmOverNon3gpp where read := fun es => onlyAbout (noUuaaMmOverNon3gppCases.flatMap (·.2.2)) (networkSteps handlesUasInInitial .whole es)

def saysUuaaResultCases : List StepCase :=
  [([uavIdCame, uuaaDue, uuaaAlreadyGood], [], [saysUuaaGood])]

/-- With a valid successful UUAA result in the context, the AMF answers instead that the service level authentication and authorization was successful. -/
abbrev saysUuaaResult : Rule (Step handlesUasInInitial) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase saysUuaaResultCases
  demands x := x.done = true
  respected := { facts := [(uavIdCame, true), (uuaaDue, true), (uuaaAlreadyGood, true)], deed := saysUuaaGood, done := true }
  broken := { facts := [(uavIdCame, true), (uuaaDue, true), (uuaaAlreadyGood, true)], deed := saysUuaaGood, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def saysUuaaResult.watch : Watch saysUuaaResult where read := fun es => onlyAbout (saysUuaaResultCases.flatMap (·.2.2)) (networkSteps handlesUasInInitial .whole es)

def acceptsWithoutUasCases : List StepCase :=
  [([uuaaNeededNoId], [], [sendsInitialAccept, marksNoUas])]

/-- If UUAA-MM is needed but the UE gave no CAA-level UAV ID, and the AMF decides to register it for other services than UAS, the AMF accepts the registration and marks in the context that the UE is not allowed to request UAS services. -/
abbrev acceptsWithoutUas : Rule (Step handlesUasInInitial) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩, ⟨"24.501", "5.5.1.3.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase acceptsWithoutUasCases
  demands x := x.done = true
  respected := { facts := [(uuaaNeededNoId, true)], deed := sendsInitialAccept, done := true }
  broken := { facts := [(uuaaNeededNoId, true)], deed := sendsInitialAccept, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptsWithoutUas.watch : Watch acceptsWithoutUas where read := fun es => onlyAbout (acceptsWithoutUasCases.flatMap (·.2.2)) (networkSteps handlesUasInInitial .whole es)

def noFeatureUnaskedCases : List StepCase :=
  [([], [uePutRacs, forUpdate], [givesCapabilityId, givesCapabilityIdDeletion]),
   ([], [uePutRanTiming, forUpdate], [asksReconnection])]

/-- At an initial registration, the AMF gives neither a UE radio capability ID nor a deletion indication for it unless the UE, not in NB-N1 mode, set the RACS bit, and does not request a reconnection on a change of RAN timing synchronization status unless the UE set the RANtiming bit. -/
abbrev noFeatureUnasked : Rule (Step givesFeaturesInAccept) where
  sources := [⟨"24.501", "5.5.1.2.4"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase noFeatureUnaskedCases
  demands x := x.done = false
  respected := { facts := [(uePutRacs, false), (forUpdate, false)], deed := givesCapabilityId, done := false }
  broken := { facts := [(uePutRacs, false), (forUpdate, false)], deed := givesCapabilityId, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noFeatureUnasked.watch : Watch noFeatureUnasked where read := fun es => onlyAbout (noFeatureUnaskedCases.flatMap (·.2.2)) (networkSteps givesFeaturesInAccept .whole es)

end FiveG.Nas
