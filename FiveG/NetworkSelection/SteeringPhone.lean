import FiveG.NetworkSelection.Events

/-! The flows of steering of roaming over the control plane, as the phone sees them (23.122 C.2 to C.8): the check of the information, the lists that it changes, the acknowledgement, and what the phone does next. The list of preferred PLMN/access technology combinations is in `Abnormal.lean`, with the same demand of 4.4.6, and the choice of a network of higher priority in 4.4.3.3 and 4.9.3. -/
namespace FiveG.NetworkSelection
open FiveG.Nas FiveG.NrIdle

/-- When it receives steering information in DL NAS TRANSPORT, the phone performs a security check to verify that the home network provided it. -/
abbrev steeringChecked : Rule (IdleDeed [checksSteering]) where
  sources := [⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := flowIn x.known laterFlows = true ∧ x.is steeringInDownlink
  demands x := x.done = true
  respected := { deed := checksSteering, known := [inFlow "C.3", steeringInDownlink] }
  broken := { deed := checksSteering, done := false, known := [inFlow "C.3", steeringInDownlink] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringChecked.watch : Watch steeringChecked where read := occasions [checksSteering]

/-- If the check is successful and the steering information contains a secured packet, the ME uploads the packet to the USIM, provided that the USIM Service Table shows "data download via SMS Point-to-point" as allocated and activated. -/
abbrev packetUploaded : Rule (IdleDeed [uploadsPacket]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["ME", "MS", "UE"]
  applies x := flowIn x.known ["C.2", "C.3", "C.8"] = true ∧ x.is steeringVerified ∧ x.is (steeringHas securedPacket) ∧ x.is dataDownloadActive
  demands x := x.done = true
  respected := { deed := uploadsPacket, known := [inFlow "C.2", steeringVerified, steeringHas securedPacket, dataDownloadActive] }
  broken := { deed := uploadsPacket, done := false, known := [inFlow "C.2", steeringVerified, steeringHas securedPacket, dataDownloadActive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetUploaded.watch : Watch packetUploaded where read := occasions [uploadsPacket]

/-- If the check is successful, the ME replaces, for the entry or PLMN subscription that is selected, each of these lists by the one received, if any: the credentials holder controlled prioritized lists of preferred SNPNs and of GINs, from the SOR-SNPN-SI, and those for access for localized services in SNPN, from the SOR-SNPN-SI-LS. -/
abbrev holderListsReplaced : Rule (IdleDeed ([holderSnpns, holderGins, holderLocalizedSnpns, holderLocalizedGins].map replacesHolderList)) where
  sources := [⟨"23.122", "C.5"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩]
  strength := .must
  actors := ["ME", "MS", "UE"]
  applies x := flowIn x.known ["C.5", "C.6", "C.7"] = true ∧ x.is steeringVerified ∧ x.is (steeringHas x.deed.name)
  demands x := x.done = true
  respected := { deed := replacesHolderList holderSnpns, known := [inFlow "C.5", steeringVerified, steeringHas holderSnpns] }
  broken := { deed := replacesHolderList holderSnpns, done := false, known := [inFlow "C.5", steeringVerified, steeringHas holderSnpns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def holderListsReplaced.watch : Watch holderListsReplaced where read := occasions ([holderSnpns, holderGins, holderLocalizedSnpns, holderLocalizedGins].map replacesHolderList)

/-- The SNPN or the tracking area in question must leave this list. -/
def leavesForSteering (known : List Act) (list : String) : Bool :=
  if [temporarySnpns, permanentSnpns].contains list then known.contains identifiedBySi
  else if [temporaryLocalized, permanentLocalized].contains list then known.contains identifiedBySiLs
  else known.contains areaOfSiLs
def snpnListsCleaned : List String := [temporarySnpns, permanentSnpns, temporaryLocalized, permanentLocalized, ta5Roaming, ta5Regional]

/-- The ME then deletes from the lists of temporarily and permanently forbidden SNPNs those that the received SOR-SNPN-SI identifies, or that are stored along with a GIN that it identifies; the SOR-SNPN-SI-LS does so for the two lists for access for localized services in SNPN. The ME also deletes, from the two lists of 5GS forbidden tracking areas associated with the SNPN and the selected entry or PLMN subscription, the tracking areas of the location validity information that the SOR-SNPN-SI-LS gives for an SNPN, and for a GIN those associated with it. -/
abbrev snpnListsAreCleaned : Rule (IdleDeed (snpnListsCleaned.map removesFrom)) where
  sources := [⟨"23.122", "C.5"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩]
  strength := .must
  actors := ["ME", "MS", "UE"]
  applies x := flowIn x.known ["C.5", "C.6", "C.7"] = true ∧ x.is steeringVerified ∧ x.is presentInList ∧ leavesForSteering x.known x.deed.name = true
  demands x := x.done = true
  respected := { deed := removesFrom temporarySnpns, known := [inFlow "C.5", steeringVerified, presentInList, identifiedBySi] }
  broken := { deed := removesFrom temporarySnpns, done := false, known := [inFlow "C.5", steeringVerified, presentInList, identifiedBySi] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnListsAreCleaned.watch : Watch snpnListsAreCleaned where read := occasions (snpnListsCleaned.map removesFrom)

/-- If, at a registration, expected steering information is missing or the check is not successful, the phone stores the PLMN identity in the "PLMNs where registration was aborted due to SOR", or the SNPN identity in the "SNPNs where registration was aborted due to SOR" of the selected entry or PLMN subscription, if it is not there yet. -/
abbrev abortedNetworkListed : Rule (IdleDeed [addsTo abortedBySor, addsTo abortedSnpns]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := (x.is steeringMissing ∨ x.is steeringCheckFails) ∧ ¬ x.is inAbortedList ∧ ((x.deed = addsTo abortedBySor ∧ x.is (inFlow "C.2")) ∨ (x.deed = addsTo abortedSnpns ∧ x.is (inFlow "C.5")))
  demands x := x.done = true
  respected := { deed := addsTo abortedBySor, known := [inFlow "C.2", steeringMissing] }
  broken := { deed := addsTo abortedBySor, done := false, known := [inFlow "C.2", steeringMissing] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abortedNetworkListed.watch : Watch abortedNetworkListed where read := occasions [addsTo abortedBySor, addsTo abortedSnpns]

def steeringCheckSubjectScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, inFlow "C.3"), (.cause, steeringInDownlink), (.deed, checksSteering)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, steeringHas securedPacket), (.fact, dataDownloadActive), (.cause, steeringVerified), (.deed, uploadsPacket)] ++
  story 11 "ue 3" [(.fact, isUe), (.fact, inFlow "C.5"), (.fact, steeringHas holderSnpns), (.cause, steeringVerified), (.deed, replacesHolderList holderSnpns)] ++
  story 16 "ue 4" [(.fact, isUe), (.fact, inFlow "C.5"), (.fact, presentInList), (.fact, identifiedBySi), (.cause, steeringVerified), (.deed, removesFrom temporarySnpns)] ++
  story 22 "ue 5" [(.fact, isUe), (.fact, inFlow "C.2"), (.cause, steeringMissing), (.deed, addsTo abortedBySor)]

def steeringCheckSubject : Subject where
  title := "23.122: check of the steering information and the lists that it changes"
  members := [⟨steeringChecked.watch⟩, ⟨packetUploaded.watch⟩, ⟨holderListsReplaced.watch⟩, ⟨snpnListsAreCleaned.watch⟩,
    ⟨abortedNetworkListed.watch⟩]
  scenario := steeringCheckSubjectScenario
  together := Or.inr (by decide +kernel)

/-- At a registration, the phone sends the REGISTRATION COMPLETE message without an SOR transparent container if the check is successful and the UDM has not requested an acknowledgement; and if the check is not successful, or the expected information is missing, but REGISTRATION ACCEPT includes the container. -/
abbrev completesWithoutAcknowledgement : Rule (IdleDeed [completesPlainly, completesWithAcknowledgement]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := flowIn x.known registrationFlows = true ∧ ((x.is steeringVerified ∧ ¬ x.is acknowledgementAsked) ∨ ((x.is steeringCheckFails ∨ x.is steeringMissing) ∧ x.is acceptHasContainer))
  demands x := x.done = (x.deed == completesPlainly)
  respected := { deed := completesPlainly, known := [inFlow "C.2", steeringVerified] }
  broken := { deed := completesWithAcknowledgement, known := [inFlow "C.2", steeringVerified] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completesWithoutAcknowledgement.watch : Watch completesWithoutAcknowledgement where read := occasions [completesPlainly, completesWithAcknowledgement]

/-- The phone acts at once on the list, or in an SNPN decides to perform SNPN selection, and step 7 then says that the steps after it are skipped, the one of the acknowledgement among them. -/
def actsAtOnce (known : List Act) : Bool :=
  let has := known.contains
  has steeringVerified && has automaticMode && has higherPossible && ((has (inFlow "C.2") && has (steeringHas preferredList)) || (has (inFlow "C.5") && has decidesSelection))

/-- If the phone in automatic mode goes on at once after the list of preferred PLMN/access technology combinations, or after its decision to perform SNPN selection, because there is or may be a higher priority network, step 7 makes it skip the step of the acknowledgement. -/
abbrev laterStepsSkipped : Rule (IdleDeed [completesWithAcknowledgement]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := actsAtOnce x.known = true
  demands x := x.done = false
  respected := { deed := completesWithAcknowledgement, done := false, known := [inFlow "C.2", steeringVerified, automaticMode, higherPossible, steeringHas preferredList] }
  broken := { deed := completesWithAcknowledgement, known := [inFlow "C.2", steeringVerified, automaticMode, higherPossible, steeringHas preferredList] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def laterStepsSkipped.watch : Watch laterStepsSkipped where read := occasions [completesWithAcknowledgement]

/-- If the UDM has requested an acknowledgement and the check is successful, the phone sends the REGISTRATION COMPLETE message with an SOR transparent container that includes the acknowledgement. This is not judged where step 7 skips this step and step 9 says nothing against it, that is without any SOR-CMCI. With an SOR-CMCI, step 7 skips the step too, while step 9 d) still expects it: the text contradicts itself there (problem 23.122/44), and the `Clash` with `laterStepsSkipped` shows it. -/
abbrev acknowledgesAtRegistration : Rule (IdleDeed [completesWithAcknowledgement]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := flowIn x.known registrationFlows = true ∧ x.is steeringVerified ∧ x.is acknowledgementAsked ∧ (actsAtOnce x.known = false ∨ x.is cmciReceived ∨ x.is cmciStored)
  demands x := x.done = true
  respected := { deed := completesWithAcknowledgement, known := [inFlow "C.2", steeringVerified, acknowledgementAsked] }
  broken := { deed := completesWithAcknowledgement, done := false, known := [inFlow "C.2", steeringVerified, acknowledgementAsked] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acknowledgesAtRegistration.watch : Watch acknowledgesAtRegistration where read := occasions [completesWithAcknowledgement]

/-- After the registration, the phone sends UL NAS TRANSPORT with an SOR transparent container that includes its acknowledgement if the check is successful and the UDM has requested it, and otherwise does not. After a secured packet, it waits for the UICC responses that the packet was received successfully; in the flow of C.3, what follows from other responses is not judged. -/
abbrev acknowledgesInTransport : Rule (IdleDeed [acknowledgesInUplink]) where
  sources := [⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := flowIn x.known laterFlows = true ∧ (x.is steeringVerified ∨ x.is steeringCheckFails) ∧ ¬ (x.is (inFlow "C.3") ∧ x.is steeringVerified ∧ x.is acknowledgementAsked ∧ x.is (steeringHas securedPacket) ∧ ¬ x.is uiccConfirmed)
  demands x := x.done = (x.is steeringVerified && x.is acknowledgementAsked && !(x.is (inFlow "C.4.3") && x.is (steeringHas securedPacket) && !x.is uiccConfirmed))
  respected := { deed := acknowledgesInUplink, known := [inFlow "C.3", steeringVerified, acknowledgementAsked] }
  broken := { deed := acknowledgesInUplink, done := false, known := [inFlow "C.3", steeringVerified, acknowledgementAsked] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acknowledgesInTransport.watch : Watch acknowledgesInTransport where read := occasions [acknowledgesInUplink]

/-- The indicators that the phone must set to "supported" in the container that acknowledges, in the flow that goes on. -/
def setsIndicator (known : List Act) (item : String) : Bool :=
  (item == sorCmci && flowIn known ["C.2", "C.3", "C.4.3", "C.5", "C.6"]) ||
  (item == sorSnpnSiLs && known.contains supportsLocalizedServices && flowIn known ["C.2", "C.3", "C.5", "C.6", "C.7"]) ||
  (item == sorSnpnSi && known.contains (inFlow "C.8"))

/-- In the container that acknowledges, the phone sets to "supported" the ME support of SOR-CMCI; that of SOR-SNPN-SI-LS if it supports access to an SNPN providing access for localized services; and, after a list of preferred PLMN/access technology combinations or a secured packet in an SNPN, only that of SOR-SNPN-SI. With SNPN selection information in a PLMN, SOR-CMCI is not named. -/
abbrev supportsSet : Rule (IdleDeed [setsSupport sorCmci, setsSupport sorSnpnSi, setsSupport sorSnpnSiLs]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.5"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is buildsContainer ∧ setsIndicator x.known x.deed.name = true
  demands x := x.done = true
  respected := { deed := setsSupport sorCmci, known := [inFlow "C.2", buildsContainer] }
  broken := { deed := setsSupport sorCmci, done := false, known := [inFlow "C.2", buildsContainer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportsSet.watch : Watch supportsSet where read := occasions [setsSupport sorCmci, setsSupport sorSnpnSi, setsSupport sorSnpnSiLs]

/-- A phone that supports access to an SNPN with credentials from a credentials holder may set to "supported" the ME support of SOR-SNPN-SI in the container that it sends in a PLMN. -/
abbrev snpnSiMayBeSet : Rule (IdleDeed [setsSupport sorSnpnSi]) where
  sources := [⟨"23.122", "C.1.2"⟩, ⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.7"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is buildsContainer ∧ x.is supportsCredentialsHolder ∧ (flowIn x.known ["C.2", "C.3", "C.7"] = true ∨ (x.is (inFlow "C.4.3") ∧ (x.is onHplmn ∨ x.is onVplmn)))
  demands x := x.done = true
  respected := { deed := setsSupport sorSnpnSi, known := [inFlow "C.2", buildsContainer, supportsCredentialsHolder] }
  broken := { deed := setsSupport sorSnpnSi, done := false, known := [inFlow "C.2", buildsContainer, supportsCredentialsHolder] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnSiMayBeSet.watch : Watch snpnSiMayBeSet where read := occasions [setsSupport sorSnpnSi]

def steeringAcknowledgementSubjectScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, inFlow "C.2"), (.cause, steeringVerified), (.deed, completesPlainly)] ++
  story 5 "ue 2" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, automaticMode), (.fact, higherPossible), (.fact, steeringHas preferredList), (.cause, steeringVerified), (.omission, completesWithAcknowledgement)] ++
  story 12 "ue 3" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, acknowledgementAsked), (.cause, steeringVerified), (.deed, completesWithAcknowledgement)] ++
  story 17 "ue 4" [(.fact, isUe), (.fact, inFlow "C.3"), (.fact, acknowledgementAsked), (.cause, steeringVerified), (.deed, acknowledgesInUplink)] ++
  story 22 "ue 5" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, buildsContainer), (.deed, setsSupport sorCmci)] ++
  story 26 "ue 6" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, buildsContainer), (.fact, supportsCredentialsHolder), (.deed, setsSupport sorSnpnSi)]

def steeringAcknowledgementSubject : Subject where
  title := "23.122: acknowledgement of the steering information by the phone"
  members := [⟨completesWithoutAcknowledgement.watch⟩, ⟨laterStepsSkipped.watch⟩, ⟨acknowledgesAtRegistration.watch⟩, ⟨acknowledgesInTransport.watch⟩,
    ⟨supportsSet.watch⟩, ⟨snpnSiMayBeSet.watch⟩]
  scenario := steeringAcknowledgementSubjectScenario
  together := Or.inr (by decide +kernel)

/-- The outcome is a failure: the check was not successful, now or in manual mode before, or expected information is missing. -/
def steeringFailed (known : List Act) : Bool := [steeringCheckFails, steeringMissing].any known.contains || (known.contains switchedToAutomatic && known.contains remembersFailure)
/-- The phone is in a visited network. The flow of C.8 is only for a non-subscribed SNPN. -/
def inVisited (known : List Act) : Bool := known.contains onVplmn || known.contains onNonSubscribedSnpn || flowIn known ["C.2", "C.5", "C.8"]
/-- The ways of a phone in automatic mode after a failure; none if the text leaves it in the network. -/
def waysAfterFailure (known : List Act) : List String :=
  let has := known.contains
  if !(has automaticMode && inVisited known) then []
  else if has switchedToAutomatic then [waitWay]
  else if flowIn known registrationFlows then
    if has inAbortedList || has inUserList then []
    else if has (inFlow "C.2") && has steeringCheckFails && has asMobility && has cmciStored && has ongoingSessions then [cmciWay] else [releaseWay]
  else if !has steeringCheckFails then []
  else if has (inFlow "C.4.3") then (if has cmciStored then [cmciWay] else [waitWay])
  else if !has ongoingSessions then [releaseWay] else if has cmciStored then [cmciWay] else [waitWay]
/-- The ways of a phone in automatic mode after a successful check: on the USAT REFRESH command that answers a secured packet, on the list of preferred PLMN/access technology combinations, or on its decision to perform SNPN selection. -/
def waysAfterSuccess (known : List Act) : List String :=
  let has := known.contains
  let cmci := has cmciReceived || has cmciStored
  let higher := has higherPossible
  let refreshed := has steeringRefresh && has refreshFromPacket
  let listed := has steeringVerified && has (steeringHas preferredList)
  if has (inFlow "C.4.3") && has steeringVerified && has cmciReceived && has steeringTimersRun then [cmciWay]
  else if !has automaticMode then []
  else if has (inFlow "C.2") then
    if refreshed then (if cmci then [cmciWay] else if higher && !has acknowledgementAsked then [releaseWay, stayWay] else [])
    else if listed then (if cmci then (if higher || has acknowledgementAsked then [cmciWay] else []) else if higher then [releaseWay, stayWay] else [])
    else []
  else if has (inFlow "C.3") then
    if refreshed || (listed && has onVplmn) then (if cmci then [cmciWay] else [waitWay]) else []
  else if has (inFlow "C.5") && has steeringVerified && has decidesSelection then
    (if cmci then (if higher || (has acknowledgementAsked && has (steeringHas sorSnpnSi)) then [cmciWay] else []) else if higher then [releaseWay, stayWay] else [])
  else if has (inFlow "C.6") && has steeringVerified && has decidesSelection && has onNonSubscribedSnpn then (if cmci then [cmciWay] else [waitWay])
  else []
def steeringWays (known : List Act) : List String := if steeringFailed known then waysAfterFailure known else waysAfterSuccess known
/-- The steering information was just checked or found missing, or its secured packet has led to a USAT REFRESH command in one of the two flows that say what follows, or a phone that remembers a failure switches to automatic mode. -/
def steeringOutcome (known : List Act) : Bool := steeringFailed known || known.contains steeringVerified || (known.contains steeringRefresh && known.contains refreshFromPacket && flowIn known ["C.2", "C.3"])

/-- What a phone in automatic mode does once the steering information is checked.
After a successful check: with an SOR-CMCI received or configured, it applies C.4. Without one, during a registration and if there is or may be a higher priority network, it either releases its N1 NAS signalling connection locally and then attempts to obtain service on such a network, or does not release it; after the registration, it waits for idle mode or RRC inactive before the attempt. In a PLMN, this follows from the list of preferred PLMN/access technology combinations, after the registration only in a VPLMN, or from the USAT REFRESH command after a secured packet; in an SNPN, from its own decision to perform SNPN selection. An SOR-CMCI sent alone is applied so if timers Tsor-cm run.
After a failure in a visited network: during a registration, if this network is neither in the list of those where registration was aborted due to SOR nor in the user controlled list, it releases the connection and attempts; but in a VPLMN, in mobility registration updating, after a check that was not successful, with a stored SOR-CMCI and ongoing PDU sessions or services, it applies C.4. After the registration, it releases the connection and attempts if it has no ongoing PDU session or service; if it has, it applies C.4 with a stored SOR-CMCI, and waits without one. When an SOR-CMCI alone was sent, ongoing sessions do not matter: C.4 with a stored SOR-CMCI, else the wait. A phone that met the failure in manual mode and is still registered there waits, once it switches to automatic mode.
In every other case, as in manual mode or at home, steering makes the phone do none of these. -/
abbrev steeredPhoneGoesOn : Rule (IdleDeed [goesOnWith cmciWay, goesOnWith releaseWay, goesOnWith stayWay, goesOnWith waitWay, goesOnWith noWay]) where
  sources := [⟨"23.122", "C.0"⟩, ⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩, ⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.5"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := flowIn x.known (registrationFlows ++ laterFlows) = true ∧ steeringOutcome x.known = true ∧ x.done = true
  demands x := x.deed.value ∈ if steeringWays x.known = [] then [noWay, stayWay] else steeringWays x.known
  respected := { deed := goesOnWith cmciWay, known := [inFlow "C.3", steeringVerified, automaticMode, onVplmn, steeringHas preferredList, cmciReceived] }
  broken := { deed := goesOnWith waitWay, known := [inFlow "C.3", steeringVerified, automaticMode, onVplmn, steeringHas preferredList, cmciReceived] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeredPhoneGoesOn.watch : Watch steeredPhoneGoesOn where read := occasions [goesOnWith cmciWay, goesOnWith releaseWay, goesOnWith stayWay, goesOnWith waitWay, goesOnWith noWay]

/-- When it leaves a visited network after a failure, the phone considers the current PLMN or SNPN as the one of lowest priority. After a successful check, it does not. -/
abbrev currentIsLowest : Rule (IdleDeed [takesCurrentAsLowest]) where
  sources := [⟨"23.122", "C.0"⟩, ⟨"23.122", "C.1.1"⟩, ⟨"23.122", "C.1.2"⟩, ⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.2"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.5"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is steeringVerified ∨ (steeringFailed x.known = true ∧ waysAfterFailure x.known ≠ [])
  demands x := x.done = !x.is steeringVerified
  respected := { deed := takesCurrentAsLowest, known := [inFlow "C.3", steeringCheckFails, automaticMode, onVplmn] }
  broken := { deed := takesCurrentAsLowest, done := false, known := [inFlow "C.3", steeringCheckFails, automaticMode, onVplmn] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def currentIsLowest.watch : Watch currentIsLowest where read := occasions [takesCurrentAsLowest]

/-- A phone that waits because of steering attempts to obtain service on a higher priority network once it is in idle mode or in 5GMM-CONNECTED mode with RRC inactive indication, not before, and not while it has an emergency PDU session. One that has released its connection for steering does so then. In a PLMN, it acts as if timer T had expired; in an SNPN, it follows 4.9.3. -/
abbrev steeredAttempt : Rule (IdleDeed [periodicSearchNow, searchesHigherSnpn]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.4.3"⟩, ⟨"23.122", "C.5"⟩, ⟨"23.122", "C.6"⟩, ⟨"23.122", "C.7"⟩, ⟨"23.122", "C.8"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := flowIn x.known (registrationFlows ++ laterFlows) = true ∧ ((x.deed == searchesHigherSnpn) == x.is onNonSubscribedSnpn) = true ∧ (x.is waitsForSteering ∨ x.is releasedForSteering) ∧ ¬ (x.is (inFlow "C.6") ∧ x.is steeringSucceeded ∧ x.is hadEmergencySession)
  demands x := x.done = (!x.is emergencyPduSession && (x.is releasedForSteering || x.is idleNow || x.is rrcInactive))
  respected := { deed := periodicSearchNow, known := [inFlow "C.3", onVplmn, waitsForSteering, idleNow] }
  broken := { deed := periodicSearchNow, known := [inFlow "C.3", onVplmn, waitsForSteering] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeredAttempt.watch : Watch steeredAttempt where read := occasions [periodicSearchNow, searchesHigherSnpn]

/-- In a non-subscribed SNPN, after steering information received there after the registration and successfully checked, a phone in automatic mode may attempt to perform SNPN selection once its emergency PDU session is released. -/
abbrev mayAttemptAfterEmergency : Rule (IdleDeed [searchesHigherSnpn]) where
  sources := [⟨"23.122", "C.6"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is (inFlow "C.6") ∧ x.is steeringSucceeded ∧ x.is onNonSubscribedSnpn ∧ x.is automaticMode ∧ x.is hadEmergencySession
  demands x := x.done = true
  respected := { deed := searchesHigherSnpn, known := [inFlow "C.6", steeringSucceeded, onNonSubscribedSnpn, automaticMode, hadEmergencySession] }
  broken := { deed := searchesHigherSnpn, done := false, known := [inFlow "C.6", steeringSucceeded, onNonSubscribedSnpn, automaticMode, hadEmergencySession] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAttemptAfterEmergency.watch : Watch mayAttemptAfterEmergency where read := occasions [searchesHigherSnpn]

/-- After an SOR-SNPN-SI or SOR-SNPN-SI-LS received during a registration and successfully checked, the phone may perform SNPN selection. -/
abbrev mayDecideOnSelection : Rule (IdleDeed [decidesOnSelection]) where
  sources := [⟨"23.122", "C.5"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is (inFlow "C.5") ∧ x.is steeringVerified ∧ (x.is (steeringHas sorSnpnSi) ∨ x.is (steeringHas sorSnpnSiLs))
  demands x := x.done = true
  respected := { deed := decidesOnSelection, known := [inFlow "C.5", steeringVerified, steeringHas sorSnpnSi] }
  broken := { deed := decidesOnSelection, done := false, known := [inFlow "C.5", steeringVerified, steeringHas sorSnpnSi] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDecideOnSelection.watch : Watch mayDecideOnSelection where read := occasions [decidesOnSelection]

def steeringWaysSubjectScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, inFlow "C.3"), (.fact, automaticMode), (.fact, onVplmn), (.fact, steeringHas preferredList), (.fact, cmciReceived), (.cause, steeringVerified), (.deed, goesOnWith cmciWay)] ++
  story 9 "ue 2" [(.fact, isUe), (.fact, inFlow "C.3"), (.fact, automaticMode), (.fact, onVplmn), (.cause, steeringCheckFails), (.deed, takesCurrentAsLowest)] ++
  story 15 "ue 3" [(.fact, isUe), (.fact, inFlow "C.3"), (.fact, onVplmn), (.fact, waitsForSteering), (.fact, idleNow), (.deed, periodicSearchNow)] ++
  story 21 "ue 4" [(.fact, isUe), (.fact, inFlow "C.6"), (.fact, steeringSucceeded), (.fact, onNonSubscribedSnpn), (.fact, automaticMode), (.fact, hadEmergencySession), (.deed, searchesHigherSnpn)] ++
  story 28 "ue 5" [(.fact, isUe), (.fact, inFlow "C.5"), (.fact, steeringHas sorSnpnSi), (.cause, steeringVerified), (.deed, decidesOnSelection)]

def steeringWaysSubject : Subject where
  title := "23.122: what a phone does once steering information is checked"
  members := [⟨steeredPhoneGoesOn.watch⟩, ⟨currentIsLowest.watch⟩, ⟨steeredAttempt.watch⟩, ⟨mayAttemptAfterEmergency.watch⟩,
    ⟨mayDecideOnSelection.watch⟩]
  scenario := steeringWaysSubjectScenario
  together := Or.inr (by decide +kernel)

/-- During a registration, the steering information does not make the phone release its N1 NAS signalling connection while it has an emergency PDU session, nor in a VPLMN, after a successful check, while it performs an emergency services fallback. -/
abbrev noReleaseInEmergency : Rule (IdleDeed [releasesForSteering]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := flowIn x.known registrationFlows = true ∧ (x.is emergencyPduSession ∨ (x.is emergencyFallbackRuns ∧ x.is (inFlow "C.2") ∧ x.is steeringSucceeded))
  demands x := x.done = false
  respected := { deed := releasesForSteering, done := false, known := [inFlow "C.2", steeringSucceeded, releaseDue, emergencyPduSession] }
  broken := { deed := releasesForSteering, known := [inFlow "C.2", steeringSucceeded, releaseDue, emergencyPduSession] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noReleaseInEmergency.watch : Watch noReleaseInEmergency where read := occasions [releasesForSteering]

/-- The phone bound to release this connection does so after the release of the emergency PDU session. In a VPLMN, only if it is camped on an NG-RAN cell; otherwise it takes no further action. -/
abbrev releasesAfterEmergency : Rule (IdleDeed [releasesForSteering]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := flowIn x.known registrationFlows = true ∧ x.is releaseDue ∧ x.is emergencySessionReleased ∧ ¬ (x.is emergencyPduSession ∨ (x.is emergencyFallbackRuns ∧ x.is (inFlow "C.2") ∧ x.is steeringSucceeded))
  demands x := x.done = (x.is (inFlow "C.5") || x.is onNgranCell)
  respected := { deed := releasesForSteering, known := [inFlow "C.5", releaseDue, emergencySessionReleased] }
  broken := { deed := releasesForSteering, done := false, known := [inFlow "C.5", releaseDue, emergencySessionReleased] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesAfterEmergency.watch : Watch releasesAfterEmergency where read := occasions [releasesForSteering]

/-- If, after the successful check, the phone in automatic mode knows from its list that there is a higher priority network and its connection was not released within a time of its choice, it may release it locally, except with an emergency PDU session, or in a VPLMN during an emergency services fallback. -/
abbrev mayReleaseInTheEnd : Rule (IdleDeed [releasesForSteering]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := flowIn x.known registrationFlows = true ∧ x.is steeringSucceeded ∧ x.is automaticMode ∧ x.is higherListed ∧ ¬ x.is appliesCmciNow ∧ ¬ x.is releaseWayTaken ∧ ¬ x.is (steeringHas noPlmnListChange) ∧ ¬ x.is (steeringHas noSnpnSiChange) ∧ x.is connectionLasts ∧ ¬ (x.is emergencyPduSession ∨ (x.is emergencyFallbackRuns ∧ x.is (inFlow "C.2") ∧ x.is steeringSucceeded))
  demands x := x.done = true
  respected := { deed := releasesForSteering, known := [inFlow "C.2", steeringSucceeded, automaticMode, higherListed, connectionLasts] }
  broken := { deed := releasesForSteering, done := false, known := [inFlow "C.2", steeringSucceeded, automaticMode, higherListed, connectionLasts] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReleaseInTheEnd.watch : Watch mayReleaseInTheEnd where read := occasions [releasesForSteering]

/-- The phone bound to release this connection suspends the transmission of 5GSM messages until the connection is released. -/
abbrev sessionMessagesSuspended : Rule (IdleDeed [suspendsSessionMessages]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := flowIn x.known registrationFlows = true ∧ x.is releaseDue
  demands x := x.done = true
  respected := { deed := suspendsSessionMessages, known := [inFlow "C.2", releaseDue] }
  broken := { deed := suspendsSessionMessages, done := false, known := [inFlow "C.2", releaseDue] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionMessagesSuspended.watch : Watch sessionMessagesSuspended where read := occasions [suspendsSessionMessages]

/-- Until its attempts to obtain service on a higher priority network are completed, the phone does not initiate a new N1 NAS signalling connection, unless for a registration for emergency services, an emergency PDU session or, in a PLMN, an emergency services fallback. In an SNPN, the text only says so during a registration and after a successful check. -/
abbrev noNewConnectionMeanwhile : Rule (IdleDeed [newConnection]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.3"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is steeredAttemptsPending ∧ (flowIn x.known ["C.2", "C.3"] = true ∨ (x.is (inFlow "C.5") ∧ x.is steeringSucceeded)) ∧ ¬ x.is asEmergency ∧ ¬ x.is establishingEmergency ∧ ¬ (x.is emergencyFallbackRuns ∧ flowIn x.known ["C.2", "C.3"] = true)
  demands x := x.done = false
  respected := { deed := newConnection, done := false, known := [inFlow "C.2", steeredAttemptsPending] }
  broken := { deed := newConnection, known := [inFlow "C.2", steeredAttemptsPending] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNewConnectionMeanwhile.watch : Watch noNewConnectionMeanwhile where read := occasions [newConnection]

/-- If the phone on the way of the local release needs to disable the N1 mode capability and no emergency service is pending, it first attempts to obtain service on a higher priority network. It disables the capability if it could select none and selected the last registered network. After a secured packet, the text does not say this. -/
abbrev disablesN1AfterAttempt : Rule (IdleDeed [disablesN1 .gpp]) where
  sources := [⟨"23.122", "C.2"⟩, ⟨"23.122", "C.5"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := flowIn x.known registrationFlows = true ∧ x.is releaseWayTaken ∧ x.is needsN1Disabled ∧ ¬ x.is emergencyServicePending ∧ ¬ x.is refreshFromPacket
  demands x := x.done = x.is backOnLastRegistered
  respected := { deed := disablesN1 .gpp, known := [inFlow "C.2", releaseWayTaken, needsN1Disabled, backOnLastRegistered] }
  broken := { deed := disablesN1 .gpp, known := [inFlow "C.2", releaseWayTaken, needsN1Disabled] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disablesN1AfterAttempt.watch : Watch disablesN1AfterAttempt where read := occasions [disablesN1 .gpp]

/-- If, after a successful check at a registration in a VPLMN, the phone in automatic mode knows from its list of available PLMNs that there is a higher priority one, it attempts to obtain service on such a PLMN after the release of the connection, as if timer T had expired. Not so if it applies the rules of an SOR-CMCI, has taken the way of the local release, or received the indication that no change of the stored list is needed. -/
abbrev attemptsInTheEnd : Rule (IdleDeed [periodicSearchNow]) where
  sources := [⟨"23.122", "C.2"⟩]
  strength := .must
  actors := ["MS", "UE"]
  applies x := x.is (inFlow "C.2") ∧ x.is steeringSucceeded ∧ x.is automaticMode ∧ x.is higherListed ∧ ¬ x.is appliesCmciNow ∧ ¬ x.is releaseWayTaken ∧ ¬ x.is (steeringHas noPlmnListChange) ∧ x.is connectionEnded
  demands x := x.done = true
  respected := { deed := periodicSearchNow, known := [inFlow "C.2", steeringSucceeded, automaticMode, higherListed, connectionEnded] }
  broken := { deed := periodicSearchNow, done := false, known := [inFlow "C.2", steeringSucceeded, automaticMode, higherListed, connectionEnded] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attemptsInTheEnd.watch : Watch attemptsInTheEnd where read := occasions [periodicSearchNow]

/-- In a non-subscribed SNPN, on the same conditions, it may attempt to obtain service on a higher priority SNPN. -/
abbrev mayAttemptInTheEnd : Rule (IdleDeed [searchesHigherSnpn]) where
  sources := [⟨"23.122", "C.5"⟩]
  strength := .may
  actors := ["MS", "UE"]
  applies x := x.is (inFlow "C.5") ∧ x.is steeringSucceeded ∧ x.is automaticMode ∧ x.is higherListed ∧ ¬ x.is appliesCmciNow ∧ ¬ x.is releaseWayTaken ∧ ¬ x.is (steeringHas noSnpnSiChange) ∧ x.is connectionEnded
  demands x := x.done = true
  respected := { deed := searchesHigherSnpn, known := [inFlow "C.5", steeringSucceeded, automaticMode, higherListed, connectionEnded] }
  broken := { deed := searchesHigherSnpn, done := false, known := [inFlow "C.5", steeringSucceeded, automaticMode, higherListed, connectionEnded] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAttemptInTheEnd.watch : Watch mayAttemptInTheEnd where read := occasions [searchesHigherSnpn]

def steeringReleaseSubjectScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, steeringSucceeded), (.fact, releaseDue), (.fact, emergencyPduSession), (.omission, releasesForSteering)] ++
  story 7 "ue 2" [(.fact, isUe), (.fact, inFlow "C.5"), (.fact, releaseDue), (.cause, emergencySessionReleased), (.deed, releasesForSteering)] ++
  story 12 "ue 3" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, steeringSucceeded), (.fact, automaticMode), (.fact, higherListed), (.fact, connectionLasts), (.deed, releasesForSteering)] ++
  story 19 "ue 4" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, releaseDue), (.deed, suspendsSessionMessages)] ++
  story 23 "ue 5" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, steeredAttemptsPending), (.omission, newConnection)] ++
  story 27 "ue 6" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, releaseWayTaken), (.fact, needsN1Disabled), (.fact, backOnLastRegistered), (.deed, disablesN1 .gpp)] ++
  story 33 "ue 7" [(.fact, isUe), (.fact, inFlow "C.2"), (.fact, steeringSucceeded), (.fact, automaticMode), (.fact, higherListed), (.fact, connectionEnded), (.deed, periodicSearchNow)] ++
  story 40 "ue 8" [(.fact, isUe), (.fact, inFlow "C.5"), (.fact, steeringSucceeded), (.fact, automaticMode), (.fact, higherListed), (.fact, connectionEnded), (.deed, searchesHigherSnpn)]

def steeringReleaseSubject : Subject where
  title := "23.122: release of the connection and last step of steering at a registration"
  members := [⟨noReleaseInEmergency.watch⟩, ⟨releasesAfterEmergency.watch⟩, ⟨mayReleaseInTheEnd.watch⟩, ⟨sessionMessagesSuspended.watch⟩,
    ⟨noNewConnectionMeanwhile.watch⟩, ⟨disablesN1AfterAttempt.watch⟩, ⟨attemptsInTheEnd.watch⟩, ⟨mayAttemptInTheEnd.watch⟩]
  scenario := steeringReleaseSubjectScenario
  together := Or.inr (by decide +kernel)

end FiveG.NetworkSelection
