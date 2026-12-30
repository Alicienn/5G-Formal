import FiveG.NetworkSelection.Events

/-! Steering of roaming over the control plane in 5GS: what the home network, the visited network and the phone support, relay and store (23.122 C.0, C.1, and the storage of C.4.1). The flows are in `SteeringNetwork.lean` and `SteeringPhone.lean`, the timers Tsor-cm in `SteeringTimers.lean`. -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-- The home network may configure the phone, in the USIM or, for a non-subscribed SNPN, in its SNPN configuration parameters, to expect steering of roaming information due to initial registration in a visited network. -/
abbrev homeMayExpectSteering : Rule (IdleDeed [configuresExpectation]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩]
  strength := .may
  actors := ["HPLMN", "subscribed SNPN"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := configuresExpectation }
  broken := { deed := configuresExpectation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeMayExpectSteering.watch : Watch homeMayExpectSteering where read := occasions [configuresExpectation]

/-- At the same time as it configures this, the home network marks the expectation in the subscription information in the UDM. -/
abbrev expectationIsMarked : Rule (IdleDeed [marksExpectation]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩]
  strength := .must
  actors := ["HPLMN", "subscribed SNPN"]
  applies x := x.is homeExpectsSteering
  demands x := x.done = true
  respected := { deed := marksExpectation, known := [homeExpectsSteering] }
  broken := { deed := marksExpectation, done := false, known := [homeExpectsSteering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expectationIsMarked.watch : Watch expectationIsMarked where read := occasions [marksExpectation]

/-- A home network that supports the control plane solution for steering of roaming, and wants to use it, provides the steering information with the mechanism of annex C. In an SNPN, it is not used for a credentials holder with AAA server. -/
abbrev homeSteersThisWay : Rule (IdleDeed [steersThisWay]) where
  sources := [⟨"23.122", "C.0"⟩, ⟨"23.122", "C.1.2"⟩]
  strength := .must
  actors := ["HPLMN", "subscribed SNPN"]
  applies x := x.is homeWantsSteering
  demands x := x.done = !x.is holderWithAaaServer
  respected := { deed := steersThisWay, known := [homeWantsSteering] }
  broken := { deed := steersThisWay, done := false, known := [homeWantsSteering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeSteersThisWay.watch : Watch homeSteersThisWay where read := occasions [steersThisWay]

/-- The home network can update this item by steering in the network where the phone is. In an SNPN, the SOR-SNPN-SI and the SOR-SNPN-SI-LS depend on what the phone supports. -/
def canBeSteered (known : List Act) (item : String) : Bool :=
  if known.contains onNonSubscribedSnpn || known.contains inSubscribedSnpn then
    [preferredList, securedPacket, sorCmci].contains item || (item == sorSnpnSi && known.contains supportsCredentialsHolder) || (item == sorSnpnSiLs && known.contains supportsLocalizedServices)
  else [preferredList, securedPacket, sorCmci, sorSnpnSi, sorSnpnSiLs, sorSense].contains item
def steeredItems : List String := [preferredList, securedPacket, sorCmci, sorSnpnSi, sorSnpnSiLs, sorSense]

/-- By steering over the control plane, the home network may update in the phone the list of preferred PLMN/access technology combinations, in plain text or in a secured packet, the SOR-CMCI, the SOR-SNPN-SI and the SOR-SNPN-SI-LS; in a PLMN also the SOR-SENSE. In an SNPN, the SOR-SNPN-SI is for a phone that supports access with credentials from a credentials holder, and the SOR-SNPN-SI-LS for one that supports access for localized services. -/
abbrev homeMayUpdate : Rule (IdleDeed (steeredItems.map updatesBySteering)) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩]
  strength := .may
  actors := ["HPLMN", "subscribed SNPN"]
  applies x := canBeSteered x.known x.deed.name = true
  demands x := x.done = true
  respected := { deed := updatesBySteering preferredList }
  broken := { deed := updatesBySteering preferredList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeMayUpdate.watch : Watch homeMayUpdate where read := occasions (steeredItems.map updatesBySteering)

/-- If the selected PLMN is the HPLMN, the steering information is not provided during the registration, only after it. -/
abbrev homeSteersAfterRegistrationOnly : Rule (IdleDeed [steersInRegistration]) where
  sources := [⟨"23.122", "C.1.1"⟩]
  strength := .must
  actors := ["HPLMN", "UDM"]
  applies x := x.is onHplmn
  demands x := x.done = false
  respected := { deed := steersInRegistration, done := false, known := [onHplmn] }
  broken := { deed := steersInRegistration, known := [onHplmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeSteersAfterRegistrationOnly.watch : Watch homeSteersAfterRegistrationOnly where read := occasions [steersInRegistration]

/-- The visited network transparently forwards to the phone the steering information of the home network, and to the home network the acknowledgement of the phone. -/
abbrev steeringRelayed : Rule (IdleDeed [relaysSteering, relaysAcknowledgement]) where
  sources := [⟨"23.122", "C.0"⟩, ⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩]
  strength := .must
  actors := ["VPLMN", "non-subscribed SNPN"]
  applies x := (x.is onVplmn ∨ x.is onNonSubscribedSnpn) ∧ ((x.deed = relaysSteering ∧ x.is steeringFromHome) ∨ (x.deed = relaysAcknowledgement ∧ x.is acknowledgementFromPhone))
  demands x := x.done = true
  respected := { deed := relaysSteering, known := [onVplmn, steeringFromHome] }
  broken := { deed := relaysSteering, done := false, known := [onVplmn, steeringFromHome] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringRelayed.watch : Watch steeringRelayed where read := occasions [relaysSteering, relaysAcknowledgement]

/-- The home network may support and use the SOR-CMCI, configure it in the phone, and send it over N1 NAS signalling. -/
abbrev homeMayUseCmci : Rule (IdleDeed [homeCmciSupport, configuresCmci, sendsCmci]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩, ⟨"23.122", "C.4.1"⟩]
  strength := .may
  actors := ["HPLMN", "subscribed SNPN"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := homeCmciSupport }
  broken := { deed := homeCmciSupport, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeMayUseCmci.watch : Watch homeMayUseCmci where read := occasions [homeCmciSupport, configuresCmci, sendsCmci]

/-- The HPLMN may update the SOR-CMCI in the USIM so that it contains no rule, or make the file unavailable. -/
abbrev usimCmciMayBeWithdrawn : Rule (IdleDeed [emptiesUsimCmci, hidesUsimCmci]) where
  sources := [⟨"23.122", "C.4.1"⟩]
  strength := .may
  actors := ["HPLMN"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := emptiesUsimCmci }
  broken := { deed := emptiesUsimCmci, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usimCmciMayBeWithdrawn.watch : Watch usimCmciMayBeWithdrawn where read := occasions [emptiesUsimCmci, hidesUsimCmci]

/-- The UDM may support obtaining steering information that is or becomes available in the UDR, obtaining it from the SOR-AF, or both. -/
abbrev udmMayObtain : Rule (IdleDeed [udmFromUdr, udmFromSorAf]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩]
  strength := .may
  actors := ["UDM"]
  applies _ := True
  demands x := x.done = true
  respected := { deed := udmFromUdr }
  broken := { deed := udmFromUdr, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayObtain.watch : Watch udmMayObtain where read := occasions [udmFromUdr, udmFromSorAf]

/-- The UDM holds a policy for the SOR-AF invocation only if it supports obtaining steering information from the SOR-AF. -/
abbrev sorAfPolicyNeedsSupport : Rule (IdleDeed [holdsSorAfPolicy]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.done = true
  demands x := x.is udmSupportsSorAf
  respected := { deed := holdsSorAfPolicy, known := [udmSupportsSorAf] }
  broken := { deed := holdsSorAfPolicy }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sorAfPolicyNeedsSupport.watch : Watch sorAfPolicyNeedsSupport where read := occasions [holdsSorAfPolicy]

/-- The UDM discards the steering information that it has obtained, from the SOR-AF or the UDR, when it cannot successfully forward it to the AMF: for example, the answer of the SOR-AF came after the operator specific timer, or no AMF is registered for the phone. -/
abbrev unforwardedDiscarded : Rule (IdleDeed [discardsSteering]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.is steeringNotForwarded
  demands x := x.done = true
  respected := { deed := discardsSteering, known := [steeringNotForwarded] }
  broken := { deed := discardsSteering, done := false, known := [steeringNotForwarded] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unforwardedDiscarded.watch : Watch unforwardedDiscarded where read := occasions [discardsSteering]

/-- The AMF informs the UDM when the phone indicates the ME support of SOR-SNPN-SI in the 5GMM capability in initial or emergency registration, and when this support changes in mobility registration updating. It also does so when a phone that supports equivalent SNPNs, and whose ME does not support SOR-SNPN-SI, is in an SNPN equivalent to the subscribed one. -/
abbrev amfInformsUdm : Rule (IdleDeed [informsUdm snpnSiSupport, informsUdm equivalentCase]) where
  sources := [⟨"23.122", "C.1.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := (x.deed = informsUdm snpnSiSupport ∧ ((x.is (supportInCapability sorSnpnSi) ∧ (x.is asInitial ∨ x.is asEmergency)) ∨ (x.is asMobility ∧ x.is supportChanged))) ∨ (x.deed = informsUdm equivalentCase ∧ equivalentWithoutSupport x.known = true)
  demands x := x.done = true
  respected := { deed := informsUdm snpnSiSupport, known := [supportInCapability sorSnpnSi, asInitial] }
  broken := { deed := informsUdm snpnSiSupport, done := false, known := [supportInCapability sorSnpnSi, asInitial] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfInformsUdm.watch : Watch amfInformsUdm where read := occasions [informsUdm snpnSiSupport, informsUdm equivalentCase]

/-- When the phone registers on the subscribed SNPN, the UDM stores the indicator of the ME support of SOR-SNPN-SI if the phone has indicated this support in the REGISTRATION REQUEST, and otherwise deletes the stored one. -/
abbrev snpnSiSupportAtSubscribed : Rule (IdleDeed [storesSupport sorSnpnSi, deletesSupport sorSnpnSi]) where
  sources := [⟨"23.122", "C.1.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.is inSubscribedSnpn ∧ (x.is asInitial ∨ x.is asEmergency ∨ x.is asMobility) ∧ (x.deed = storesSupport sorSnpnSi ∨ x.is (supportStored sorSnpnSi))
  demands x := x.done = ((x.deed == storesSupport sorSnpnSi) == x.is (supportInCapability sorSnpnSi))
  respected := { deed := storesSupport sorSnpnSi, known := [inSubscribedSnpn, asInitial, supportInCapability sorSnpnSi] }
  broken := { deed := storesSupport sorSnpnSi, known := [inSubscribedSnpn, asInitial] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnSiSupportAtSubscribed.watch : Watch snpnSiSupportAtSubscribed where read := occasions [storesSupport sorSnpnSi, deletesSupport sorSnpnSi]

/-- If the phone has registered on the subscribed SNPN without indicating this support, the UDM does not provide the SOR-SNPN-SI after the registration. -/
abbrev snpnSiNotGiven : Rule (IdleDeed [givesSnpnSi]) where
  sources := [⟨"23.122", "C.1.2"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.is inSubscribedSnpn ∧ ¬ x.is (supportStored sorSnpnSi)
  demands x := x.done = false
  respected := { deed := givesSnpnSi, done := false, known := [inSubscribedSnpn] }
  broken := { deed := givesSnpnSi, known := [inSubscribedSnpn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnSiNotGiven.watch : Watch snpnSiNotGiven where read := occasions [givesSnpnSi]

/-- If it has indicated the support, the UDM may provide the SOR-SNPN-SI after the registration, as the policy of the home network says. -/
abbrev snpnSiMayBeGiven : Rule (IdleDeed [givesSnpnSi]) where
  sources := [⟨"23.122", "C.1.2"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := x.is inSubscribedSnpn ∧ x.is (supportStored sorSnpnSi)
  demands x := x.done = true
  respected := { deed := givesSnpnSi, known := [inSubscribedSnpn, supportStored sorSnpnSi] }
  broken := { deed := givesSnpnSi, done := false, known := [inSubscribedSnpn, supportStored sorSnpnSi] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnSiMayBeGiven.watch : Watch snpnSiMayBeGiven where read := occasions [givesSnpnSi]

def steeringNetworksSubjectScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.deed, configuresExpectation)] ++
  story 3 "ue 2" [(.fact, isUe), (.fact, homeExpectsSteering), (.deed, marksExpectation)] ++
  story 6 "ue 3" [(.fact, isUe), (.fact, homeWantsSteering), (.deed, steersThisWay)] ++
  story 9 "ue 4" [(.fact, isUe), (.deed, updatesBySteering preferredList)] ++
  story 11 "ue 5" [(.fact, isUe), (.fact, onHplmn), (.omission, steersInRegistration)] ++
  story 14 "ue 6" [(.fact, isUe), (.fact, onVplmn), (.fact, steeringFromHome), (.deed, relaysSteering)] ++
  story 18 "ue 7" [(.fact, isUe), (.deed, homeCmciSupport)] ++
  story 20 "ue 8" [(.fact, isUe), (.deed, emptiesUsimCmci)] ++
  story 22 "ue 9" [(.fact, isUe), (.deed, udmFromUdr)] ++
  story 24 "ue 10" [(.fact, isUe), (.fact, udmSupportsSorAf), (.deed, holdsSorAfPolicy)] ++
  story 27 "ue 11" [(.fact, isUe), (.fact, steeringNotForwarded), (.deed, discardsSteering)] ++
  story 30 "ue 12" [(.fact, isUe), (.fact, supportInCapability sorSnpnSi), (.fact, asInitial), (.deed, informsUdm snpnSiSupport)] ++
  story 34 "ue 13" [(.fact, isUe), (.fact, inSubscribedSnpn), (.fact, asInitial), (.fact, supportInCapability sorSnpnSi), (.deed, storesSupport sorSnpnSi)] ++
  story 39 "ue 14" [(.fact, isUe), (.fact, inSubscribedSnpn), (.omission, givesSnpnSi)] ++
  story 42 "ue 15" [(.fact, isUe), (.fact, inSubscribedSnpn), (.fact, supportStored sorSnpnSi), (.deed, givesSnpnSi)]

def steeringNetworksSubject : Subject where
  title := "23.122: steering of roaming over the control plane, what the networks do"
  members := [⟨homeMayExpectSteering.watch⟩, ⟨expectationIsMarked.watch⟩, ⟨homeSteersThisWay.watch⟩, ⟨homeMayUpdate.watch⟩,
    ⟨homeSteersAfterRegistrationOnly.watch⟩, ⟨steeringRelayed.watch⟩, ⟨homeMayUseCmci.watch⟩, ⟨usimCmciMayBeWithdrawn.watch⟩,
    ⟨udmMayObtain.watch⟩, ⟨sorAfPolicyNeedsSupport.watch⟩, ⟨unforwardedDiscarded.watch⟩, ⟨amfInformsUdm.watch⟩,
    ⟨snpnSiSupportAtSubscribed.watch⟩, ⟨snpnSiNotGiven.watch⟩, ⟨snpnSiMayBeGiven.watch⟩]
  scenario := steeringNetworksSubjectScenario
  together := Or.inr (by decide +kernel)

/-- A phone that supports N1 mode supports the control plane solution for steering of roaming in 5GS. The phone supports the SOR-CMCI. -/
abbrev steeringSupported : Rule (IdleDeed [controlPlaneSteering, cmciSupport]) where
  sources := [⟨"23.122", "C.0"⟩, ⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.deed = cmciSupport ∨ x.is supportsN1Mode
  demands x := x.done = true
  respected := { deed := controlPlaneSteering, known := [supportsN1Mode] }
  broken := { deed := controlPlaneSteering, done := false, known := [supportsN1Mode] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringSupported.watch : Watch steeringSupported where read := occasions [controlPlaneSteering, cmciSupport]

/-- The phone is able to detect that the visited network altered the steering information, and that it removed it during the initial registration. -/
abbrev tamperingDetected : Rule (IdleDeed [detectsAlteration, detectsRemoval]) where
  sources := [⟨"23.122", "C.0"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is onVplmn ∨ x.is onNonSubscribedSnpn) ∧ ((x.deed = detectsAlteration ∧ x.is steeringAltered) ∨ (x.deed = detectsRemoval ∧ x.is steeringRemoved))
  demands x := x.done = true
  respected := { deed := detectsAlteration, known := [onVplmn, steeringAltered] }
  broken := { deed := detectsAlteration, done := false, known := [onVplmn, steeringAltered] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tamperingDetected.watch : Watch tamperingDetected where read := occasions [detectsAlteration, detectsRemoval]

/-- The phone indicates to its home network the ME support of SOR-CMCI, and that of SOR-SNPN-SI-LS if it supports access to an SNPN providing access for localized services. If it supports access to an SNPN with credentials from a credentials holder, it indicates the support of SOR-SNPN-SI when it registers in a subscribed SNPN, in the HPLMN or in an EHPLMN; if it supports equivalent SNPNs too, also when it registers in a non-subscribed SNPN. -/
abbrev supportIndicated : Rule (IdleDeed [tellsSupport sorCmci, tellsSupport sorSnpnSi, tellsSupport sorSnpnSiLs]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.deed = tellsSupport sorCmci ∨ (x.deed = tellsSupport sorSnpnSiLs ∧ x.is supportsLocalizedServices) ∨ (x.deed = tellsSupport sorSnpnSi ∧ x.is supportsCredentialsHolder ∧ (x.is asInitial ∨ x.is asEmergency ∨ x.is asMobility) ∧ (x.is inSubscribedSnpn ∨ x.is onHplmn ∨ x.is onEhplmn ∨ (x.is supportsEquivalentSnpns ∧ x.is onNonSubscribedSnpn)))
  demands x := x.done = true
  respected := { deed := tellsSupport sorSnpnSi, known := [supportsCredentialsHolder, asInitial, inSubscribedSnpn] }
  broken := { deed := tellsSupport sorSnpnSi, done := false, known := [supportsCredentialsHolder, asInitial, inSubscribedSnpn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportIndicated.watch : Watch supportIndicated where read := occasions [tellsSupport sorCmci, tellsSupport sorSnpnSi, tellsSupport sorSnpnSiLs]

/-- If the security check of steering information received in REGISTRATION ACCEPT or DL NAS TRANSPORT is successful, the phone removes the current PLMN from the "PLMNs where registration was aborted due to SOR", or the current SNPN from the "SNPNs where registration was aborted due to SOR" of the selected entry or PLMN subscription. -/
abbrev leavesAbortedList : Rule (IdleDeed [removesFrom abortedBySor, removesFrom abortedSnpns]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is steeringVerified ∧ x.is inAbortedList ∧ (x.deed == removesFrom abortedSnpns) = (x.is onNonSubscribedSnpn || x.is inSubscribedSnpn)
  demands x := x.done = true
  respected := { deed := removesFrom abortedBySor, known := [steeringVerified, inAbortedList] }
  broken := { deed := removesFrom abortedBySor, done := false, known := [steeringVerified, inAbortedList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leavesAbortedList.watch : Watch leavesAbortedList where read := occasions [removesFrom abortedBySor, removesFrom abortedSnpns]

/-- The phone may also remove PLMNs from the first list after a time of its choice. -/
abbrev abortedPlmnMayGo : Rule (IdleDeed [removesFrom abortedBySor]) where
  sources := [⟨"23.122", "C.1.1"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is inAbortedList
  demands x := x.done = true
  respected := { deed := removesFrom abortedBySor, known := [inAbortedList] }
  broken := { deed := removesFrom abortedBySor, done := false, known := [inAbortedList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortedPlmnMayGo.watch : Watch abortedPlmnMayGo where read := occasions [removesFrom abortedBySor]

/-- It deletes the first list when it is switched off or the USIM is removed. It deletes the second one upon an update of the entry selected in the "list of subscriber data", or the removal of the UICC with the USIM. -/
abbrev abortedListsDeleted : Rule (IdleDeed [deletes abortedBySor, deletes abortedSnpns]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is usimRemoved ∨ (x.deed = deletes abortedBySor ∧ x.is switchesOff) ∨ (x.deed = deletes abortedSnpns ∧ x.is selectedEntryUpdated)
  demands x := x.done = true
  respected := { deed := deletes abortedBySor, known := [switchesOff] }
  broken := { deed := deletes abortedBySor, done := false, known := [switchesOff] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortedListsDeleted.watch : Watch abortedListsDeleted where read := occasions [deletes abortedBySor, deletes abortedSnpns]

/-- When it is switched off, the ME does not delete the stored SOR-CMCI, nor the stored "Operator Controlled PLMN Selector with Access Technology" if the last steering information received contained the list of preferred PLMN/access technology combinations. It deletes both when a new USIM is inserted. -/
abbrev steeringDataKept : Rule (IdleDeed [deletes operatorSelectorOfMe, deletes sorCmci]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.4.1"⟩]
  strength := .must
  actors := ["ME", "MS", "UE"]
  applies x := x.is newUsim ∨ (x.is switchesOff ∧ (x.deed = deletes sorCmci ∨ x.is lastSteeringHadList))
  demands x := x.done = x.is newUsim
  respected := { deed := deletes sorCmci, done := false, known := [switchesOff] }
  broken := { deed := deletes sorCmci, known := [switchesOff] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringDataKept.watch : Watch steeringDataKept where read := occasions [deletes operatorSelectorOfMe, deletes sorCmci]

/-- The "Operator Controlled PLMN Selector with Access Technology" and the SOR-CMCI are kept in the non-volatile memory of the ME, each with the SUPI of the USIM. -/
abbrev steeringDataWithSupi : Rule (IdleDeed [storesWithSupi operatorSelectorOfMe, storesWithSupi sorCmci]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.4.1"⟩]
  strength := .must
  actors := ["ME", "MS", "UE"]
  applies x := (x.deed = storesWithSupi operatorSelectorOfMe ∧ x.is lastSteeringHadList) ∨ (x.deed = storesWithSupi sorCmci ∧ x.is cmciInMe)
  demands x := x.done = true
  respected := { deed := storesWithSupi sorCmci, known := [cmciInMe] }
  broken := { deed := storesWithSupi sorCmci, done := false, known := [cmciInMe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringDataWithSupi.watch : Watch steeringDataWithSupi where read := occasions [storesWithSupi operatorSelectorOfMe, storesWithSupi sorCmci]

/-- The ME deletes the stored SOR-SNPN-SI and SOR-SNPN-SI-LS when the subscriber identifier or the identity of the subscribed SNPN of the selected entry is updated, or the UICC containing the USIM is removed. -/
abbrev steeringSnpnsDeleted : Rule (IdleDeed [deletes sorSnpnSi, deletes sorSnpnSiLs]) where
  sources := [⟨"23.122", "C.1.2"⟩]
  strength := .must
  actors := ["ME", "MS", "UE"]
  applies x := x.is subscribedIdentityUpdated ∨ x.is usimRemoved
  demands x := x.done = true
  respected := { deed := deletes sorSnpnSi, known := [subscribedIdentityUpdated] }
  broken := { deed := deletes sorSnpnSi, done := false, known := [subscribedIdentityUpdated] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringSnpnsDeleted.watch : Watch steeringSnpnsDeleted where read := occasions [deletes sorSnpnSi, deletes sorSnpnSiLs]

/-- While it performs steering of roaming, the phone considers the list, the secured packet, the SOR-SNPN-SI or the SOR-SNPN-SI-LS received together with the available SOR-CMCI. -/
abbrev steeringWithCmci : Rule (IdleDeed [considersWithCmci]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is steeringSucceeded ∧ (x.is cmciReceived ∨ x.is cmciStored) ∧ [preferredList, securedPacket, sorSnpnSi, sorSnpnSiLs].any (fun i => x.is (steeringHas i)) = true
  demands x := x.done = true
  respected := { deed := considersWithCmci, known := [steeringSucceeded, cmciStored, steeringHas preferredList] }
  broken := { deed := considersWithCmci, done := false, known := [steeringSucceeded, cmciStored, steeringHas preferredList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringWithCmci.watch : Watch steeringWithCmci where read := occasions [considersWithCmci]

/-- The SOR-CMCI that applies: the one received over N1 NAS signalling for this steering, or else the one in the ME, or else the one in the USIM. -/
def cmciInUse (known : List Act) : Option String :=
  if known.contains cmciReceived then some ofTheMessage else if known.contains cmciInMe then some ofTheMe else if known.contains cmciInUsim then some ofTheUsim else none

/-- The SOR-CMCI received over N1 NAS signalling has precedence over the one configured in the phone. If none was received, or the security check was not successful, the phone uses the one stored in the non-volatile memory of the ME, and if there is none, the one stored in the USIM. -/
abbrev cmciPrecedence : Rule (IdleDeed [usesCmciOf ofTheMessage, usesCmciOf ofTheMe, usesCmciOf ofTheUsim]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩, ⟨"23.122", "C.4.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is appliesCmciNow ∧ (cmciInUse x.known).isSome = true
  demands x := x.done = (cmciInUse x.known == some x.deed.name)
  respected := { deed := usesCmciOf ofTheMe, known := [appliesCmciNow, cmciInMe, cmciInUsim] }
  broken := { deed := usesCmciOf ofTheUsim, known := [appliesCmciNow, cmciInMe, cmciInUsim] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cmciPrecedence.watch : Watch cmciPrecedence where read := occasions [usesCmciOf ofTheMessage, usesCmciOf ofTheMe, usesCmciOf ofTheUsim]

/-- If the phone is told not to store the SOR-CMCI received, it does not overwrite with it the one stored in the ME. -/
abbrev cmciNotOverwritten : Rule (IdleDeed [replacesCmci]) where
  sources := [⟨"23.122", "C.4.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is cmciNotToBeStored
  demands x := x.done = false
  respected := { deed := replacesCmci, done := false, known := [cmciReceived, cmciNotToBeStored] }
  broken := { deed := replacesCmci, known := [cmciReceived, cmciNotToBeStored] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cmciNotOverwritten.watch : Watch cmciNotOverwritten where read := occasions [replacesCmci]

/-- If the SOR-CMCI received contains no rule, the phone deletes the one stored in the non-volatile memory of the ME when it came in plain text with the indicator to store it, or in a secured packet from which the USIM gave it in a USAT REFRESH command of type "Steering of Roaming". -/
abbrev emptyCmciDeletes : Rule (IdleDeed [deletes sorCmci]) where
  sources := [⟨"23.122", "C.4.1"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is cmciIsEmpty ∧ ((x.is steeringVerified ∧ x.is cmciToBeStored) ∨ (x.is steeringRefresh ∧ x.is refreshFromPacket))
  demands x := x.done = true
  respected := { deed := deletes sorCmci, known := [steeringVerified, cmciIsEmpty, cmciToBeStored] }
  broken := { deed := deletes sorCmci, done := false, known := [steeringVerified, cmciIsEmpty, cmciToBeStored] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptyCmciDeletes.watch : Watch emptyCmciDeletes where read := occasions [deletes sorCmci]

def steeringStorageSubjectScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, supportsN1Mode), (.deed, controlPlaneSteering)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, onVplmn), (.fact, steeringAltered), (.deed, detectsAlteration)] ++
  story 8 "ue 3" [(.fact, isUe), (.fact, supportsCredentialsHolder), (.fact, asInitial), (.fact, inSubscribedSnpn), (.deed, tellsSupport sorSnpnSi)] ++
  story 13 "ue 4" [(.fact, isUe), (.fact, inAbortedList), (.cause, steeringVerified), (.deed, removesFrom abortedBySor)] ++
  story 17 "ue 5" [(.fact, isUe), (.fact, inAbortedList), (.deed, removesFrom abortedBySor)] ++
  story 20 "ue 6" [(.fact, isUe), (.cause, switchesOff), (.deed, deletes abortedBySor)] ++
  story 23 "ue 7" [(.fact, isUe), (.cause, switchesOff), (.omission, deletes sorCmci)] ++
  story 26 "ue 8" [(.fact, isUe), (.fact, cmciInMe), (.deed, storesWithSupi sorCmci)] ++
  story 29 "ue 9" [(.fact, isUe), (.cause, subscribedIdentityUpdated), (.deed, deletes sorSnpnSi)] ++
  story 32 "ue 10" [(.fact, isUe), (.fact, steeringSucceeded), (.fact, cmciStored), (.fact, steeringHas preferredList), (.deed, considersWithCmci)] ++
  story 37 "ue 11" [(.fact, isUe), (.fact, appliesCmciNow), (.fact, cmciInMe), (.fact, cmciInUsim), (.deed, usesCmciOf ofTheMe)] ++
  story 42 "ue 12" [(.fact, isUe), (.fact, cmciReceived), (.fact, cmciNotToBeStored), (.omission, replacesCmci)] ++
  story 46 "ue 13" [(.fact, isUe), (.fact, cmciIsEmpty), (.fact, cmciToBeStored), (.cause, steeringVerified), (.deed, deletes sorCmci)]

def steeringStorageSubject : Subject where
  title := "23.122: steering of roaming over the control plane, what the phone supports and stores"
  members := [⟨steeringSupported.watch⟩, ⟨tamperingDetected.watch⟩, ⟨supportIndicated.watch⟩, ⟨leavesAbortedList.watch⟩,
    ⟨abortedPlmnMayGo.watch⟩, ⟨abortedListsDeleted.watch⟩, ⟨steeringDataKept.watch⟩, ⟨steeringDataWithSupi.watch⟩,
    ⟨steeringSnpnsDeleted.watch⟩, ⟨steeringWithCmci.watch⟩, ⟨cmciPrecedence.watch⟩, ⟨cmciNotOverwritten.watch⟩,
    ⟨emptyCmciDeletes.watch⟩]
  scenario := steeringStorageSubjectScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
