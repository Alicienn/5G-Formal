import FiveG.NetworkSelection.Events

/-! The flows of steering of roaming over the control plane, as the AMF, the UDM and the SOR-AF see them (23.122 C.2 to C.8): during a registration in a VPLMN (C.2) or in a non-subscribed SNPN (C.5); after it, with the list of preferred PLMNs (C.3, and C.8 in an SNPN), with an SOR-CMCI alone (C.4.3), and with SNPN selection information (C.6, and C.7 in a PLMN). What they share is one rule, sourced by clause. -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-- The AMF provides the registration type to the UDM as part of the registration procedure. -/
abbrev registrationTypeGiven : Rule (IdleDeed [givesRegistrationType]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := flowIn x.known registrationFlows = true
  demands x := x.done = true
  respected := { deed := givesRegistrationType, known := [inFlow "C.2", asInitial] }
  broken := { deed := givesRegistrationType, done := false, known := [inFlow "C.2", asInitial] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationTypeGiven.watch : Watch registrationTypeGiven where read := occasions [givesRegistrationType]

/-- In case of initial registration or emergency registration, the UDM then deletes the stored indicators of the ME support of SOR-CMCI and of SOR-SNPN-SI-LS, if any, and in a VPLMN also that of SOR-SNPN-SI. -/
abbrev supportsResetAtRegistration : Rule (IdleDeed [deletesSupport sorCmci, deletesSupport sorSnpnSi, deletesSupport sorSnpnSiLs]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := (x.is asInitial ∨ x.is asEmergency) ∧ (x.is (inFlow "C.2") ∨ (x.is (inFlow "C.5") ∧ x.deed ≠ deletesSupport sorSnpnSi)) ∧ x.is (supportStored x.deed.name)
  demands x := x.done = true
  respected := { deed := deletesSupport sorCmci, known := [inFlow "C.2", asInitial, supportStored sorCmci] }
  broken := { deed := deletesSupport sorCmci, done := false, known := [inFlow "C.2", asInitial, supportStored sorCmci] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsResetAtRegistration.watch : Watch supportsResetAtRegistration where read := occasions [deletesSupport sorCmci, deletesSupport sorSnpnSi, deletesSupport sorSnpnSiLs]

/-- The AMF asks the UDM: it has no subscription data for the phone, or the context of the phone says to retrieve SoR information at this type of registration. -/
def amfAsksUdm (known : List Act) : Bool :=
  let has := known.contains
  !has amfHasSubscription || (has asInitial && has steeringUpdateAtInitial) || (has asEmergency && has steeringUpdateAtEmergency)

/-- The AMF invokes Nudm_SDM_Get if it has no subscription data for the phone, or if the context of the phone asks to retrieve SoR information at the type of registration that goes on, initial or emergency. Otherwise it sends the REGISTRATION ACCEPT message without steering information. -/
abbrev amfAsksForSteering : Rule (IdleDeed [asksSubscriptionData, acceptsWithoutSteering]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := flowIn x.known registrationFlows = true ∧ (x.deed = asksSubscriptionData ∨ amfAsksUdm x.known = false)
  demands x := x.done = ((x.deed == asksSubscriptionData) == amfAsksUdm x.known)
  respected := { deed := asksSubscriptionData, known := [inFlow "C.2", asInitial] }
  broken := { deed := asksSubscriptionData, known := [inFlow "C.2", asInitial, amfHasSubscription] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfAsksForSteering.watch : Watch amfAsksForSteering where read := occasions [asksSubscriptionData, acceptsWithoutSteering]

/-- If the subscription information says so, the UDM provides the steering information when the phone performs initial registration in a VPLMN or in a non-subscribed SNPN; in an SNPN, except if the phone supports equivalent SNPNs, its ME does not support SOR-SNPN-SI and the SNPN is equivalent to the subscribed one. -/
abbrev steeredWhenMarked : Rule (IdleDeed [steersInRegistration]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩, ⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["UDM", "HPLMN", "subscribed SNPN"]
  applies x := ¬ x.is onHplmn ∧ (x.is (inFlow "C.2") ∨ (x.is (inFlow "C.5") ∧ equivalentWithoutSupport x.known = false)) ∧ x.is asInitial ∧ x.is markedForSteering
  demands x := x.done = true
  respected := { deed := steersInRegistration, known := [inFlow "C.2", asInitial, markedForSteering] }
  broken := { deed := steersInRegistration, done := false, known := [inFlow "C.2", asInitial, markedForSteering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeredWhenMarked.watch : Watch steeredWhenMarked where read := occasions [steersInRegistration]

/-- Otherwise the UDM may provide it, as the policy of the home network says: when the subscription information does not ask for it, and in the registrations for mobility and periodic update and for emergency services. The same exception applies in an SNPN. -/
abbrev maySteerOtherwise : Rule (IdleDeed [steersInRegistration]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩, ⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .may
  actors := ["UDM", "HPLMN", "subscribed SNPN"]
  applies x := ¬ x.is onHplmn ∧ (x.is (inFlow "C.2") ∨ (x.is (inFlow "C.5") ∧ equivalentWithoutSupport x.known = false)) ∧ ¬ (x.is asInitial ∧ x.is markedForSteering)
  demands x := x.done = true
  respected := { deed := steersInRegistration, known := [inFlow "C.2", asMobility] }
  broken := { deed := steersInRegistration, done := false, known := [inFlow "C.2", asMobility] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySteerOtherwise.watch : Watch maySteerOtherwise where read := occasions [steersInRegistration]

/-- If the UDM is to provide steering information in this registration, it obtains it from the SOR-AF, with a request and its answer, when the policy for the SOR-AF invocation is present. When the policy is absent, it does not ask the SOR-AF, and obtains what is available from the UDR. -/
abbrev steeringObtainedFrom : Rule (IdleDeed [udmFromUdr, udmFromSorAf]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := flowIn x.known registrationFlows = true ∧ x.is udmIsToSteer ∧ (x.deed = udmFromSorAf ∨ ¬ x.is sorAfPolicy)
  demands x := x.done = ((x.deed == udmFromSorAf) == x.is sorAfPolicy)
  respected := { deed := udmFromSorAf, known := [inFlow "C.2", udmIsToSteer, sorAfPolicy] }
  broken := { deed := udmFromSorAf, known := [inFlow "C.2", udmIsToSteer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringObtainedFrom.watch : Watch steeringObtainedFrom where read := occasions [udmFromUdr, udmFromSorAf]

/-- The request to the SOR-AF gives the identity of the PLMN or SNPN where the phone registers, the SUPI and the access type. -/
abbrev sorAfRequestContent : Rule (IdleDeed [sorAfRequestHas networkIdentity, sorAfRequestHas supiOfPhone, sorAfRequestHas accessType]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := flowIn x.known registrationFlows = true ∧ x.is udmIsToSteer ∧ x.is sorAfPolicy
  demands x := x.done = true
  respected := { deed := sorAfRequestHas networkIdentity, known := [inFlow "C.2", udmIsToSteer, sorAfPolicy] }
  broken := { deed := sorAfRequestHas networkIdentity, done := false, known := [inFlow "C.2", udmIsToSteer, sorAfPolicy] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sorAfRequestContent.watch : Watch sorAfRequestContent where read := occasions [sorAfRequestHas networkIdentity, sorAfRequestHas supiOfPhone, sorAfRequestHas accessType]

/-- When it asks the SOR-AF, the UDM keeps the identity of the PLMN or SNPN where the phone registers and the access type that it gives in the request. -/
abbrev udmKeepsWhereRegistering : Rule (IdleDeed [keepsInUdm networkIdentity, keepsInUdm accessType]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := flowIn x.known registrationFlows = true ∧ x.is udmIsToSteer ∧ x.is sorAfPolicy
  demands x := x.done = true
  respected := { deed := keepsInUdm networkIdentity, known := [inFlow "C.5", udmIsToSteer, sorAfPolicy] }
  broken := { deed := keepsInUdm networkIdentity, done := false, known := [inFlow "C.5", udmIsToSteer, sorAfPolicy] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmKeepsWhereRegistering.watch : Watch udmKeepsWhereRegistering where read := occasions [keepsInUdm networkIdentity, keepsInUdm accessType]

/-- What the UDM has obtained can be sent to the phone: in a VPLMN, the list of preferred PLMN/access technology combinations or a secured packet; in an SNPN, the SOR-SNPN-SI; and not too late. -/
def steeringObtained (known : List Act) : Bool :=
  !known.contains sorAfLate && (if known.contains (inFlow "C.5") then known.contains (udmObtained sorSnpnSi) else known.contains (udmObtained preferredList) || known.contains (udmObtained securedPacket))

/-- The UDM forms the steering information from what it has obtained. If it has obtained neither the list nor a secured packet, in an SNPN no SOR-SNPN-SI, or if the SOR-AF has not answered within the time defined by the operator, and if the phone performs an initial registration for which the subscription information asks for steering, the UDM forms the information from the indication that no change of what is stored in the phone is needed. -/
abbrev steeringFormed : Rule (IdleDeed [formsFromObtained, formsFromNoChange]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := flowIn x.known registrationFlows = true ∧ x.is udmIsToSteer ∧ (steeringObtained x.known = true ∨ (x.is asInitial ∧ x.is markedForSteering))
  demands x := x.done = ((x.deed == formsFromObtained) == steeringObtained x.known)
  respected := { deed := formsFromObtained, known := [inFlow "C.2", udmIsToSteer, udmObtained preferredList] }
  broken := { deed := formsFromObtained, done := false, known := [inFlow "C.2", udmIsToSteer, udmObtained preferredList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringFormed.watch : Watch steeringFormed where read := occasions [formsFromObtained, formsFromNoChange]

/-- The UDM answers the AMF with the steering information, within the Access and Mobility Subscription data. -/
abbrev udmAnswersWithSteering : Rule (IdleDeed [answersWithSteering]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := flowIn x.known registrationFlows = true ∧ x.is udmIsToSteer
  demands x := x.done = true
  respected := { deed := answersWithSteering, known := [inFlow "C.2", udmIsToSteer] }
  broken := { deed := answersWithSteering, done := false, known := [inFlow "C.2", udmIsToSteer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmAnswersWithSteering.watch : Watch udmAnswersWithSteering where read := occasions [answersWithSteering]

/-- As part of the registration, the AMF subscribes at the UDM to notification of changes of the subscription data, including updates of the steering information. -/
abbrev changesSubscribed : Rule (IdleDeed [subscribesToChanges]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := flowIn x.known registrationFlows = true
  demands x := x.done = true
  respected := { deed := subscribesToChanges, known := [inFlow "C.2"] }
  broken := { deed := subscribesToChanges, done := false, known := [inFlow "C.2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changesSubscribed.watch : Watch changesSubscribed where read := occasions [subscribesToChanges]

/-- When the phone performs initial registration for emergency services, in a VPLMN with a valid USIM, and the AMF performs the authentication procedure, the steering procedure may apply, as the policy of the home network says. -/
abbrev emergencyMayBeSteered : Rule (IdleDeed [appliesSteeringFlow]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .may
  actors := ["HPLMN", "subscribed SNPN", "AMF"]
  applies x := x.is emergencyAuthenticated ∧ x.is homePolicyAllows ∧ (x.is (inFlow "C.5") ∨ (x.is (inFlow "C.2") ∧ x.is validSim))
  demands x := x.done = true
  respected := { deed := appliesSteeringFlow, known := [inFlow "C.5", emergencyAuthenticated, homePolicyAllows] }
  broken := { deed := appliesSteeringFlow, done := false, known := [inFlow "C.5", emergencyAuthenticated, homePolicyAllows] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyMayBeSteered.watch : Watch emergencyMayBeSteered where read := occasions [appliesSteeringFlow]

def steeringRegistrationSubjectScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, asInitial), (.deed, givesRegistrationType)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, asInitial), (.fact, supportStored sorCmci), (.deed, deletesSupport sorCmci)] ++
  story 10 "ue 3" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, asInitial), (.deed, asksSubscriptionData)] ++
  story 14 "ue 4" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, asInitial), (.fact, markedForSteering), (.deed, steersInRegistration)] ++
  story 19 "ue 5" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, asMobility), (.deed, steersInRegistration)] ++
  story 23 "ue 6" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, udmIsToSteer), (.fact, sorAfPolicy), (.deed, udmFromSorAf)] ++
  story 28 "ue 7" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, udmIsToSteer), (.fact, sorAfPolicy), (.deed, sorAfRequestHas networkIdentity)] ++
  story 33 "ue 8" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, udmIsToSteer), (.fact, udmObtained preferredList), (.deed, formsFromObtained)] ++
  story 38 "ue 9" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, udmIsToSteer), (.deed, answersWithSteering)] ++
  story 42 "ue 10" [(.fact, isUe), (.fact, inFlow "C.2"), (.deed, subscribesToChanges)] ++
  story 45 "ue 11" [(.fact, isUe), (.fact, inFlow "C.5"), (.fact, emergencyAuthenticated), (.fact, homePolicyAllows), (.deed, appliesSteeringFlow)] ++
  story 50 "ue 12" [(.fact, isUe), (.fact, inFlow "C.5"), (.fact, udmIsToSteer), (.fact, sorAfPolicy), (.deed, keepsInUdm accessType)]

def steeringRegistrationSubject : Subject where
  title := "23.122: steering during a registration, the networks"
  members := [⟨registrationTypeGiven.watch⟩, ⟨supportsResetAtRegistration.watch⟩, ⟨amfAsksForSteering.watch⟩, ⟨steeredWhenMarked.watch⟩,
    ⟨maySteerOtherwise.watch⟩, ⟨steeringObtainedFrom.watch⟩, ⟨sorAfRequestContent.watch⟩, ⟨steeringFormed.watch⟩,
    ⟨udmAnswersWithSteering.watch⟩, ⟨changesSubscribed.watch⟩, ⟨emergencyMayBeSteered.watch⟩, ⟨udmKeepsWhereRegistering.watch⟩]
  scenario := steeringRegistrationSubjectScenario
  together := Or.inr (by decide +kernel)

/-- The item of the ME support on which this item depends. -/
def supportFor (item : String) : String := if item == storeCmciIndicator then sorCmci else item
/-- The SOR-AF can give this item, in the flow that goes on: the ME supports it, and during registration the SOR-AF also gives the list, or in an SNPN the SOR-SNPN-SI. -/
def sorAfCanGive (known : List Act) (item : String) : Bool :=
  known.contains (meSupports (supportFor item)) &&
  (if known.contains (inFlow "C.2") then known.contains (sorAfAnswerHas preferredList) && item != sorSnpnSi && item != sorSnpnSiLs
   else if known.contains (inFlow "C.5") then known.contains (sorAfAnswerHas sorSnpnSi)
   else true)

/-- In its answer during a registration, the SOR-AF may include the list of preferred PLMN/access technology combinations, provide a secured packet, or give neither of them; in an SNPN, it may include the SOR-SNPN-SI. -/
abbrev sorAfMayAnswer : Rule (IdleDeed [sorAfGives preferredList, sorAfGives securedPacket, sorAfGives neitherOfThem, sorAfGives sorSnpnSi]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .may
  actors := ["SOR-AF"]
  applies x := (x.is (inFlow "C.2") ∧ x.deed ≠ sorAfGives sorSnpnSi) ∨ (x.is (inFlow "C.5") ∧ x.deed = sorAfGives sorSnpnSi)
  demands x := x.done = true
  respected := { deed := sorAfGives preferredList, known := [inFlow "C.2"] }
  broken := { deed := sorAfGives preferredList, done := false, known := [inFlow "C.2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sorAfMayAnswer.watch : Watch sorAfMayAnswer where read := occasions [sorAfGives preferredList, sorAfGives securedPacket, sorAfGives neitherOfThem, sorAfGives sorSnpnSi]

/-- The SOR-AF provides the SOR-CMCI, and the indicator to store it, only if the ME supports the SOR-CMCI, and during a registration only together with the list, or in an SNPN with the SOR-SNPN-SI. After a registration in an SNPN, this is said of the SOR-CMCI only. In an SNPN, it provides the SOR-SNPN-SI-LS only if the ME supports it, during a registration only together with the SOR-SNPN-SI; after the registration, the SOR-SNPN-SI only if the ME supports it. -/
abbrev sorAfGivesWhatIsSupported : Rule (IdleDeed [sorAfGives sorCmci, sorAfGives storeCmciIndicator, sorAfGives sorSnpnSi, sorAfGives sorSnpnSiLs]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.5"⟩, ⟨"23.122", "C.6"⟩]
  strength := .must
  actors := ["SOR-AF"]
  applies x := x.done = true ∧ (x.deed.name = sorCmci ∧ flowIn x.known ["C.2", "C.3", "C.5", "C.6"] = true ∨ x.deed.name = storeCmciIndicator ∧ flowIn x.known ["C.2", "C.3", "C.5"] = true ∨ x.deed.name = sorSnpnSiLs ∧ flowIn x.known ["C.5", "C.6"] = true ∨ x.deed.name = sorSnpnSi ∧ x.is (inFlow "C.6"))
  demands x := sorAfCanGive x.known x.deed.name = true
  respected := { deed := sorAfGives sorCmci, known := [inFlow "C.2", sorAfAnswerHas preferredList, meSupports sorCmci] }
  broken := { deed := sorAfGives sorCmci, known := [inFlow "C.2", sorAfAnswerHas preferredList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sorAfGivesWhatIsSupported.watch : Watch sorAfGivesWhatIsSupported where read := occasions [sorAfGives sorCmci, sorAfGives storeCmciIndicator, sorAfGives sorSnpnSi, sorAfGives sorSnpnSiLs]

/-- In these cases, the SOR-AF may provide the SOR-CMCI, with or without the indicator to store it, and in an SNPN, during a registration, the SOR-SNPN-SI-LS. -/
abbrev sorAfMayAdd : Rule (IdleDeed [sorAfGives sorCmci, sorAfGives storeCmciIndicator, sorAfGives sorSnpnSi, sorAfGives sorSnpnSiLs]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.5"⟩]
  strength := .may
  actors := ["SOR-AF"]
  applies x := ((x.deed.name = sorCmci ∨ x.deed.name = storeCmciIndicator) ∧ flowIn x.known ["C.2", "C.3", "C.5"] = true ∨ x.deed.name = sorSnpnSiLs ∧ x.is (inFlow "C.5")) ∧ sorAfCanGive x.known x.deed.name = true
  demands x := x.done = true
  respected := { deed := sorAfGives sorCmci, known := [inFlow "C.3", meSupports sorCmci] }
  broken := { deed := sorAfGives sorCmci, done := false, known := [inFlow "C.3", meSupports sorCmci] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sorAfMayAdd.watch : Watch sorAfMayAdd where read := occasions [sorAfGives sorCmci, sorAfGives storeCmciIndicator, sorAfGives sorSnpnSi, sorAfGives sorSnpnSiLs]

/-- After the registration, the SOR-AF includes the SOR-CMCI in a secured packet only if it has determined that the ME and the USIM of this SUPI support the SOR-CMCI. -/
abbrev cmciInPacketOnlyIf : Rule (IdleDeed [sorAfGives cmciInPacket]) where
  sources := [⟨"23.122", "C.3"⟩]
  strength := .must
  actors := ["SOR-AF"]
  applies x := x.is (inFlow "C.3") ∧ x.done = true
  demands x := x.is (meSupports sorCmci) ∧ x.is usimSupportsCmci
  respected := { deed := sorAfGives cmciInPacket, known := [inFlow "C.3", meSupports sorCmci, usimSupportsCmci] }
  broken := { deed := sorAfGives cmciInPacket, known := [inFlow "C.3", meSupports sorCmci] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cmciInPacketOnlyIf.watch : Watch cmciInPacketOnlyIf where read := occasions [sorAfGives cmciInPacket]

/-- When the SOR-AF provides the SOR-CMCI alone in a secured packet, it includes the indication that the packet does not contain the list of preferred PLMN/access technology combinations. -/
abbrev noListInPacketSaid : Rule (IdleDeed [sorAfGives noListInPacket]) where
  sources := [⟨"23.122", "C.4.3"⟩]
  strength := .must
  actors := ["SOR-AF"]
  applies x := x.is (inFlow "C.4.3") ∧ x.is packetHasCmciOnly
  demands x := x.done = true
  respected := { deed := sorAfGives noListInPacket, known := [inFlow "C.4.3", packetHasCmciOnly] }
  broken := { deed := sorAfGives noListInPacket, done := false, known := [inFlow "C.4.3", packetHasCmciOnly] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noListInPacketSaid.watch : Watch noListInPacketSaid where read := occasions [sorAfGives noListInPacket]

/-- What the UDM may add to the list or to the SOR-SNPN-SI that it obtains from the UDR: the SOR-CMCI; after the registration also the indicator to store it; in an SNPN the SOR-SNPN-SI-LS. -/
def addedFromUdr (known : List Act) (item : String) : Bool :=
  let has := known.contains
  (has (inFlow "C.2") && !has sorAfPolicy && has (udmObtained preferredList) && item == sorCmci) ||
  (has (inFlow "C.3") && has steeringFromUdr && has (udmObtained preferredList) && (item == sorCmci || item == storeCmciIndicator)) ||
  (has (inFlow "C.5") && !has sorAfPolicy && has (udmObtained sorSnpnSi) && (item == sorCmci || item == sorSnpnSiLs))

/-- With the list of preferred PLMN/access technology combinations from the UDR, the UDM obtains the SOR-CMCI, if available, when the indicator of the ME support of SOR-CMCI is stored for the phone, and otherwise does not; after the registration, the same is true of the indicator to store it. In an SNPN, with the SOR-SNPN-SI from the UDR, the UDM so obtains the SOR-CMCI, and the SOR-SNPN-SI-LS when the ME support of it is stored. -/
abbrev udmObtainsWhatIsSupported : Rule (IdleDeed [udmObtains sorCmci, udmObtains storeCmciIndicator, udmObtains sorSnpnSiLs]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := addedFromUdr x.known x.deed.name = true ∧ (x.is (supportStored (supportFor x.deed.name)) → x.is (availableInUdr x.deed.name))
  demands x := x.done = x.is (supportStored (supportFor x.deed.name))
  respected := { deed := udmObtains sorCmci, known := [inFlow "C.2", udmObtained preferredList, supportStored sorCmci, availableInUdr sorCmci] }
  broken := { deed := udmObtains sorCmci, known := [inFlow "C.2", udmObtained preferredList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmObtainsWhatIsSupported.watch : Watch udmObtainsWhatIsSupported where read := occasions [udmObtains sorCmci, udmObtains storeCmciIndicator, udmObtains sorSnpnSiLs]

/-- When the policy for the SOR-AF invocation is absent and the UDM has obtained the SOR-CMCI from the UDR, it may indicate to the phone to store it in the ME. With the SOR-AF, this indicator comes from the SOR-AF, and this permission does not apply. -/
abbrev udmMayAskToStore : Rule (IdleDeed [asksToStoreCmci]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .may
  actors := ["UDM"]
  applies x := flowIn x.known registrationFlows = true ∧ ¬ x.is sorAfPolicy ∧ x.is (udmObtained sorCmci)
  demands x := x.done = true
  respected := { deed := asksToStoreCmci, known := [inFlow "C.2", udmObtained sorCmci] }
  broken := { deed := asksToStoreCmci, done := false, known := [inFlow "C.2", udmObtained sorCmci] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmMayAskToStore.watch : Watch udmMayAskToStore where read := occasions [asksToStoreCmci]

/-- If the UDM has not obtained the indicator to store the SOR-CMCI in the ME, it includes this indicator set to "Do not store SOR-CMCI in ME"; during a registration, if the indicator of the ME support of SOR-CMCI is stored for the phone. -/
abbrev notStoringSaid : Rule (IdleDeed [tellsNotToStore]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := (x.is (inFlow "C.2") ∧ x.is (supportStored sorCmci)) ∨ x.is (inFlow "C.3")
  demands x := x.done = !x.is (udmObtained storeCmciIndicator)
  respected := { deed := tellsNotToStore, known := [inFlow "C.3"] }
  broken := { deed := tellsNotToStore, done := false, known := [inFlow "C.3"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notStoringSaid.watch : Watch notStoringSaid where read := occasions [tellsNotToStore]

/-- After the registration, the UDM includes in the steering information what it has obtained, and the indication that no change is needed of the list that this flow does not carry. With an SOR-CMCI alone, the network of the phone decides on the indication; for the subscribed SNPN, the AMF must have reported the support of SOR-SNPN-SI. -/
def udmIncludes (known : List Act) (item : String) : Bool :=
  let has := known.contains
  let got := has (udmObtained item)
  (has (inFlow "C.3") && got && [sorCmci, storeCmciIndicator].contains item) ||
  (has (inFlow "C.4.3") && (if has (udmObtained securedPacket) then item == securedPacket
    else has (udmObtained sorCmci) &&
      ((has onHplmn || has onVplmn) && ((got && [sorCmci, storeCmciIndicator].contains item) || item == noPlmnListChange) ||
       (has onNonSubscribedSnpn || (has inSubscribedSnpn && has (supportStored sorSnpnSi))) && ((got && [sorCmci, storeCmciIndicator].contains item) || item == noSnpnSiChange)))) ||
  (has (inFlow "C.6") && got && [sorSnpnSi, sorCmci, storeCmciIndicator, sorSnpnSiLs].contains item) ||
  (has (inFlow "C.7") && (has (udmObtained sorSnpnSi) || has (udmObtained sorSnpnSiLs)) && ((got && [sorSnpnSi, sorSnpnSiLs].contains item) || item == noPlmnListChange))
def includedItems : List String := [sorCmci, storeCmciIndicator, sorSnpnSi, sorSnpnSiLs, securedPacket, noPlmnListChange, noSnpnSiChange]

/-- After the registration, the UDM includes in the steering information the SOR-CMCI, the indicator to store it, the SOR-SNPN-SI and the SOR-SNPN-SI-LS that it has obtained for this flow. When it sends the SOR-CMCI alone in a secured packet, it includes the packet; in plain text, it adds the indication that no change is needed of the stored "Operator Controlled PLMN Selector with Access Technology" list in the HPLMN or a VPLMN, and of the stored SOR-SNPN-SI in a non-subscribed SNPN, or in the subscribed SNPN if the AMF has reported that the phone supports SOR-SNPN-SI. The first indication also goes with the SOR-SNPN-SI or SOR-SNPN-SI-LS sent in the HPLMN or a VPLMN. -/
abbrev obtainedIsIncluded : Rule (IdleDeed (includedItems.map includesForPhone)) where
  sources := [⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := udmIncludes x.known x.deed.name = true
  demands x := x.done = true
  respected := { deed := includesForPhone sorCmci, known := [inFlow "C.6", udmObtained sorCmci] }
  broken := { deed := includesForPhone sorCmci, done := false, known := [inFlow "C.6", udmObtained sorCmci] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def obtainedIsIncluded.watch : Watch obtainedIsIncluded where read := occasions (includedItems.map includesForPhone)

def steeringContentSubjectScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, inFlow "C.2"), (.deed, sorAfGives preferredList)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, sorAfAnswerHas preferredList), (.fact, meSupports sorCmci), (.deed, sorAfGives sorCmci)] ++
  story 9 "ue 3" [(.fact, isUe), (.fact, inFlow "C.3"), (.fact, meSupports sorCmci), (.deed, sorAfGives sorCmci)] ++
  story 13 "ue 4" [(.fact, isUe), (.fact, inFlow "C.3"), (.fact, meSupports sorCmci), (.fact, usimSupportsCmci), (.deed, sorAfGives cmciInPacket)] ++
  story 18 "ue 5" [(.fact, isUe), (.fact, inFlow "C.4.3"), (.fact, packetHasCmciOnly), (.deed, sorAfGives noListInPacket)] ++
  story 22 "ue 6" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, udmObtained preferredList), (.fact, supportStored sorCmci), (.fact, availableInUdr sorCmci), (.deed, udmObtains sorCmci)] ++
  story 28 "ue 7" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, udmObtained sorCmci), (.deed, asksToStoreCmci)] ++
  story 32 "ue 8" [(.fact, isUe), (.fact, inFlow "C.3"), (.deed, tellsNotToStore)] ++
  story 35 "ue 9" [(.fact, isUe), (.fact, inFlow "C.6"), (.fact, udmObtained sorCmci), (.deed, includesForPhone sorCmci)]

def steeringContentSubject : Subject where
  title := "23.122: what the SOR-AF and the UDM put in the steering information"
  members := [⟨sorAfMayAnswer.watch⟩, ⟨sorAfGivesWhatIsSupported.watch⟩, ⟨sorAfMayAdd.watch⟩, ⟨cmciInPacketOnlyIf.watch⟩,
    ⟨noListInPacketSaid.watch⟩, ⟨udmObtainsWhatIsSupported.watch⟩, ⟨udmMayAskToStore.watch⟩, ⟨notStoringSaid.watch⟩,
    ⟨obtainedIsIncluded.watch⟩]
  scenario := steeringContentSubjectScenario
  together := Or.inr (by decide +kernel)

/-- During an initial or emergency registration, the home network requests an acknowledgement of the successful security check if the UDM supports SOR-CMCI, or in an SNPN also if it supports SOR-SNPN-SI-LS. After a registration in an SNPN, the UDM requests it if it has obtained the SOR-CMCI. After a registration, the notification contains the request whenever the home network decided that the phone is to acknowledge. -/
abbrev acknowledgementRequested : Rule (IdleDeed [asksAcknowledgement]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.5"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["UDM", "HPLMN", "subscribed SNPN"]
  applies x := ((x.is asInitial ∨ x.is asEmergency) ∧ ((x.is (inFlow "C.2") ∧ x.is (udmSupports sorCmci)) ∨ (x.is (inFlow "C.5") ∧ (x.is (udmSupports sorCmci) ∨ x.is (udmSupports sorSnpnSiLs))))) ∨ (x.is (inFlow "C.6") ∧ x.is (udmObtained sorCmci)) ∨ (flowIn x.known laterFlows = true ∧ x.is acknowledgementWanted)
  demands x := x.done = true
  respected := { deed := asksAcknowledgement, known := [inFlow "C.2", asInitial, udmSupports sorCmci] }
  broken := { deed := asksAcknowledgement, done := false, known := [inFlow "C.2", asInitial, udmSupports sorCmci] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acknowledgementRequested.watch : Watch acknowledgementRequested where read := occasions [asksAcknowledgement]

/-- In the other cases, the home network may request it. -/
abbrev acknowledgementMayBeRequested : Rule (IdleDeed [asksAcknowledgement]) where
  sources := [⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩, ⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .may
  actors := ["UDM", "HPLMN", "subscribed SNPN"]
  applies x := flowIn x.known (registrationFlows ++ laterFlows) = true
  demands x := x.done = true
  respected := { deed := asksAcknowledgement, known := [inFlow "C.2", asMobility] }
  broken := { deed := asksAcknowledgement, done := false, known := [inFlow "C.2", asMobility] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acknowledgementMayBeRequested.watch : Watch acknowledgementMayBeRequested where read := occasions [asksAcknowledgement]

/-- After the registration, when the SOR-AF has new steering information for the phone, it asks the UDM to update the phone. -/
abbrev sorAfAsksForUpdate : Rule (IdleDeed [sorAfUpdatesUdm]) where
  sources := [⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["SOR-AF"]
  applies x := flowIn x.known laterFlows = true ∧ x.is steeringFromSorAf
  demands x := x.done = true
  respected := { deed := sorAfUpdatesUdm, known := [inFlow "C.3", steeringFromSorAf] }
  broken := { deed := sorAfUpdatesUdm, done := false, known := [inFlow "C.3", steeringFromSorAf] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sorAfAsksForUpdate.watch : Watch sorAfAsksForUpdate where read := occasions [sorAfUpdatesUdm]

/-- What triggers a flow after the registration: new information from the SOR-AF, if the UDM supports this and the policy for the SOR-AF invocation is present; or information that becomes available from the UDR. For the list or a secured packet in an SNPN, the HPLMN must also support sending them there. -/
def laterFlowTriggered (known : List Act) : Bool :=
  let has := known.contains
  (has steeringFromUdr || (has steeringFromSorAf && has udmSupportsSorAf && has sorAfPolicy)) && (!has (inFlow "C.8") || has homeSteersPlmnsInSnpn)

/-- After the registration, the UDM notifies the AMF with the steering information to deliver transparently to the phone when new information comes from the UDR, or from the SOR-AF if the UDM supports it and the policy for the SOR-AF invocation is present. For the list of preferred PLMN/access technology combinations or a secured packet in an SNPN, the HPLMN must also support sending them there. -/
abbrev udmNotifies : Rule (IdleDeed [notifiesAmf]) where
  sources := [⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := flowIn x.known laterFlows = true
  demands x := x.done = laterFlowTriggered x.known
  respected := { deed := notifiesAmf, known := [inFlow "C.3", steeringFromUdr] }
  broken := { deed := notifiesAmf, done := false, known := [inFlow "C.3", steeringFromUdr] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udmNotifies.watch : Watch udmNotifies where read := occasions [notifiesAmf]

/-- The AMF sends the steering information received from the UDM to the phone: during a registration, transparently in the REGISTRATION ACCEPT message; after it, in a DL NAS TRANSPORT message. -/
abbrev amfDelivers : Rule (IdleDeed [sendsInAccept, sendsInDownlink]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.5"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := flowIn x.known (registrationFlows ++ laterFlows) = true ∧ x.is steeringAtAmf
  demands x := x.done = ((x.deed == sendsInAccept) == flowIn x.known registrationFlows)
  respected := { deed := sendsInAccept, known := [inFlow "C.2", steeringAtAmf] }
  broken := { deed := sendsInDownlink, known := [inFlow "C.2", steeringAtAmf] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfDelivers.watch : Watch amfDelivers where read := occasions [sendsInAccept, sendsInDownlink]

/-- If the AMF receives an SOR transparent container, in REGISTRATION COMPLETE or UL NAS TRANSPORT, it provides it to the UDM. -/
abbrev containerPassedOn : Rule (IdleDeed [passesContainer]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.5"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := flowIn x.known (registrationFlows ++ laterFlows) = true ∧ x.is containerReceived
  demands x := x.done = true
  respected := { deed := passesContainer, known := [inFlow "C.2", containerReceived] }
  broken := { deed := passesContainer, done := false, known := [inFlow "C.2", containerReceived] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerPassedOn.watch : Watch containerPassedOn where read := occasions [passesContainer]

/-- If the home network has decided that the phone is to acknowledge, the UDM verifies that the acknowledgement is provided by the phone. -/
abbrev acknowledgementIsVerified : Rule (IdleDeed [verifiesAcknowledgement]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.5"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := flowIn x.known (registrationFlows ++ laterFlows) = true ∧ x.is containerReceived ∧ x.is acknowledgementAsked
  demands x := x.done = true
  respected := { deed := verifiesAcknowledgement, known := [inFlow "C.2", containerReceived, acknowledgementAsked] }
  broken := { deed := verifiesAcknowledgement, done := false, known := [inFlow "C.2", containerReceived, acknowledgementAsked] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acknowledgementIsVerified.watch : Watch acknowledgementIsVerified where read := occasions [verifiesAcknowledgement]

def supportItems : List String := [sorCmci, sorSnpnSi, sorSnpnSiLs]
/-- The indicators that the UDM handles when it receives the container, in the flow that goes on. In an SNPN with a list of preferred PLMNs, C.8, the indicator does not depend on the container. -/
def handledInFlow (known : List Act) (item : String) : Bool :=
  flowIn known ["C.2", "C.3", "C.7"] || (known.contains (inFlow "C.4.3") && item != sorSnpnSiLs) || (flowIn known ["C.5", "C.6"] && item != sorSnpnSi)

/-- For each indicator of the ME support, the UDM stores it if the header of the SOR transparent container sets it to "supported", and otherwise deletes the stored one, if any: SOR-CMCI, SOR-SNPN-SI and SOR-SNPN-SI-LS; not the last one when an SOR-CMCI alone was sent, nor SOR-SNPN-SI in the flows of an SNPN. -/
abbrev supportsUpdated : Rule (IdleDeed (supportItems.map storesSupport ++ supportItems.map deletesSupport)) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.5"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.is containerReceived ∧ handledInFlow x.known x.deed.name = true ∧ (x.deed = storesSupport x.deed.name ∨ x.is (supportStored x.deed.name))
  demands x := x.done = ((x.deed == storesSupport x.deed.name) == x.is (supportInContainer x.deed.name))
  respected := { deed := storesSupport sorCmci, known := [inFlow "C.2", containerReceived, supportInContainer sorCmci] }
  broken := { deed := storesSupport sorCmci, known := [inFlow "C.2", containerReceived] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsUpdated.watch : Watch supportsUpdated where read := occasions (supportItems.map storesSupport ++ supportItems.map deletesSupport)

/-- When the phone registers on a non-subscribed SNPN, and when it answers after having received a list of preferred PLMN/access technology combinations or a secured packet there, the UDM stores the indicator of the ME support of SOR-SNPN-SI, except if the phone supports equivalent SNPNs, its ME does not support SOR-SNPN-SI and the SNPN is equivalent to the subscribed one. -/
abbrev snpnSiSupportStored : Rule (IdleDeed [storesSupport sorSnpnSi]) where
  sources := [⟨"23.122", "C.5"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := (x.is (inFlow "C.5") ∨ (x.is (inFlow "C.8") ∧ x.is containerReceived)) ∧ equivalentWithoutSupport x.known = false
  demands x := x.done = true
  respected := { deed := storesSupport sorSnpnSi, known := [inFlow "C.5", asInitial] }
  broken := { deed := storesSupport sorSnpnSi, done := false, known := [inFlow "C.5", asInitial] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnSiSupportStored.watch : Watch snpnSiSupportStored where read := occasions [storesSupport sorSnpnSi]

/-- The UDM informs the SOR-AF about the successful delivery if the policy for the SOR-AF invocation is present and the UDM has received and verified the acknowledgement. In the flows of C.6, C.7 and C.8 that a request of the SOR-AF has started, it does so once the acknowledgement is verified. -/
abbrev sorAfInformed : Rule (IdleDeed [informsSorAf]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.5"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := x.is acknowledgementVerified ∧ ((flowIn x.known (registrationFlows ++ laterFlows) = true ∧ x.is sorAfPolicy) ∨ (flowIn x.known ["C.6", "C.7", "C.8"] = true ∧ x.is startedBySorAf))
  demands x := x.done = true
  respected := { deed := informsSorAf, known := [inFlow "C.2", acknowledgementVerified, sorAfPolicy] }
  broken := { deed := informsSorAf, done := false, known := [inFlow "C.2", acknowledgementVerified, sorAfPolicy] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sorAfInformed.watch : Watch sorAfInformed where read := occasions [informsSorAf]

/-- What this information contains, in the flow that goes on: the SUPI, the successful delivery, and the stored indicators of the ME support. When an SOR-CMCI alone was sent, the indicator of SOR-CMCI is always there. -/
def inDeliveryNotice (known : List Act) (item : String) : Bool :=
  [supiOfPhone, successfulDelivery].contains item ||
  (item == sorCmci && known.contains (inFlow "C.4.3")) ||
  (known.contains (supportStored item) &&
    (flowIn known ["C.2", "C.3"] || (flowIn known ["C.5", "C.6"] && item != sorSnpnSi) || (known.contains (inFlow "C.4.3") && item != sorSnpnSiLs) || (known.contains (inFlow "C.7") && item != sorCmci) || (known.contains (inFlow "C.8") && item == sorSnpnSi)))

/-- This information gives the SUPI, the successful delivery, and those of the indicators of the ME support that are stored for the phone: of SOR-CMCI, except in C.7 and C.8, and in C.4.3 in any case; of SOR-SNPN-SI, except in C.5 and C.6; of SOR-SNPN-SI-LS, except in C.4.3 and C.8. -/
abbrev deliveryNoticeContent : Rule (IdleDeed ([supiOfPhone, successfulDelivery, sorCmci, sorSnpnSi, sorSnpnSiLs].map deliveryNoticeHas)) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.5"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["UDM"]
  applies x := flowIn x.known (registrationFlows ++ laterFlows) = true ∧ x.is acknowledgementVerified ∧ x.is sorAfPolicy ∧ inDeliveryNotice x.known x.deed.name = true
  demands x := x.done = true
  respected := { deed := deliveryNoticeHas sorCmci, known := [inFlow "C.2", acknowledgementVerified, sorAfPolicy, supportStored sorCmci] }
  broken := { deed := deliveryNoticeHas sorCmci, done := false, known := [inFlow "C.2", acknowledgementVerified, sorAfPolicy, supportStored sorCmci] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deliveryNoticeContent.watch : Watch deliveryNoticeContent where read := occasions ([supiOfPhone, successfulDelivery, sorCmci, sorSnpnSi, sorSnpnSiLs].map deliveryNoticeHas)

def steeringDeliverySubjectScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, asInitial), (.fact, udmSupports sorCmci), (.deed, asksAcknowledgement)] ++
  story 6 "ue 2" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, asMobility), (.deed, asksAcknowledgement)] ++
  story 10 "ue 3" [(.fact, isUe), (.fact, inFlow "C.3"), (.fact, steeringFromSorAf), (.deed, sorAfUpdatesUdm)] ++
  story 14 "ue 4" [(.fact, isUe), (.fact, inFlow "C.3"), (.fact, steeringFromUdr), (.deed, notifiesAmf)] ++
  story 18 "ue 5" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, steeringAtAmf), (.deed, sendsInAccept)] ++
  story 22 "ue 6" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, containerReceived), (.deed, passesContainer)] ++
  story 26 "ue 7" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, containerReceived), (.fact, acknowledgementAsked), (.deed, verifiesAcknowledgement)] ++
  story 31 "ue 8" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, containerReceived), (.fact, supportInContainer sorCmci), (.deed, storesSupport sorCmci)] ++
  story 36 "ue 9" [(.fact, isUe), (.fact, inFlow "C.5"), (.fact, asInitial), (.deed, storesSupport sorSnpnSi)] ++
  story 40 "ue 10" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, acknowledgementVerified), (.fact, sorAfPolicy), (.deed, informsSorAf)] ++
  story 45 "ue 11" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, acknowledgementVerified), (.fact, sorAfPolicy), (.fact, supportStored sorCmci), (.deed, deliveryNoticeHas sorCmci)]

def steeringDeliverySubject : Subject where
  title := "23.122: delivery and acknowledgement of the steering information, the networks"
  members := [⟨acknowledgementRequested.watch⟩, ⟨acknowledgementMayBeRequested.watch⟩, ⟨sorAfAsksForUpdate.watch⟩, ⟨udmNotifies.watch⟩,
    ⟨amfDelivers.watch⟩, ⟨containerPassedOn.watch⟩, ⟨acknowledgementIsVerified.watch⟩, ⟨supportsUpdated.watch⟩,
    ⟨snpnSiSupportStored.watch⟩, ⟨sorAfInformed.watch⟩, ⟨deliveryNoticeContent.watch⟩]
  scenario := steeringDeliverySubjectScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
