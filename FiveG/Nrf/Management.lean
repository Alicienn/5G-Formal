import FiveG.Nrf.Node

/-! What an NRF and the NFs do around registrations, heart-beats and subscriptions, beside the messages themselves, and who uses which operation (29.510 5.1, 5.2.1, 5.2.2, 5.3.1, 5.3.2.1). -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## Who uses an operation -/

/-- The operations on SCP domain routing information. -/
def routingOps : List NrfOp := [.getRoutingInfo, .subscribeRoutingInfo, .notifyRoutingInfo, .unsubscribeRoutingInfo]
/-- The operations by which the status of NF instances is followed. -/
def statusOps : List NrfOp := [.subscribe, .updateSubscription, .notifyStatus, .unsubscribe]
def registrationOps : List NrfOp := [.putProfile, .updateProfile, .heartBeat, .deregister]
/-- The clause lets this node use the operation for these instances: a consumer its services, or the NRF to notify. An operation of an optional feature needs that both sides support it. -/
def isAllowed (x : NrfInvoked "permission") : Bool :=
  let nf := x.kind == .nf && x.nfType != "NRF"; let nrf := x.kind == .nf && x.nfType == "NRF"; let scp := x.kind == .scp; let sepp := x.kind == .sepp
  let across := !x.isNot .targetInOtherNetwork
  if x.about == "NF" then
    registrationOps.contains x.op && !across && nf || x.op == .notifyStatus && nrf || [.subscribe, .updateSubscription, .unsubscribe, .discover].contains x.op && (nf || scp && (x.op == .discover || !across)) ||
    [.listInstances, .retrieveProfile].contains x.op && !across && nf || x.op == .discover && nrf || [.getToken, .retrieveKey, .bootstrap].contains x.op && nf
  else if x.about == "NRF" then registrationOps.contains x.op && !across && nrf || x.op == .discover && !across && (nf || scp) || x.op == .bootstrap && nrf
  else if x.about == "SCP" then registrationOps.contains x.op && !across && scp || (statusOps.contains x.op && x.op != .notifyStatus || x.op == .discover) && !across && scp || x.op == .notifyStatus && !across && nrf || routingOps.contains x.op && x.is .featureSupported && (scp && x.op != .notifyRoutingInfo || nrf) || [.listInstances, .retrieveProfile].contains x.op && !across && nf
  else if x.about == "SEPP" then registrationOps.contains x.op && !across && sepp || (statusOps.contains x.op && x.op != .notifyStatus || x.op == .discover) && !across && (nf || scp) || x.op == .notifyStatus && !across && nrf || [.listInstances, .retrieveProfile].contains x.op && !across && nf
  else x.about == "shared data" && x.is .featureSupported && ([.putSharedData, .updateSharedData, .deregisterSharedData, .retrieveSharedData, .retrieveSharedDataList, .subscribe, .updateSubscription, .unsubscribe].contains x.op && nf || [.retrieveSharedData, .retrieveSharedDataList, .notifyStatus].contains x.op && nrf)

/-- Who may use the operations of the NRF, and for what. An NF, an SCP, a SEPP and, in another NRF of its PLMN, an NRF register, update and deregister their own profile, and show by it that they are operative. Lists and profiles of the instances registered in the PLMN are read by NF service consumers. An NF or an SCP follows the status of NF and SEPP instances, and an SCP that of SCP instances; for NF instances an NF does so in another PLMN too. An NF or an SCP discovers NF instances, in another PLMN too, SEPP instances and the instances of an NRF set; an SCP discovers SCP instances; an NRF sends the discovery on to an NRF of another PLMN. Where the features exist for it on both sides, an SCP or an NRF gets SCP domain routing information and subscribes to it; NFs register, update, remove, read and follow shared data, and an NRF reads them in another one. NFs ask for tokens and keys, and NFs and NRFs for bootstrapping information. -/
abbrev operationsMayBeUsed : Rule (NrfInvoked "permission") where
  sources := [⟨"29.510", "5.1"⟩, ⟨"29.510", "5.2.1"⟩, ⟨"29.510", "5.2.2.1"⟩, ⟨"29.510", "5.2.2.2.1"⟩, ⟨"29.510", "5.2.2.3.1"⟩, ⟨"29.510", "5.2.2.3.2"⟩, ⟨"29.510", "5.2.2.4.1"⟩, ⟨"29.510", "5.2.2.5.1"⟩, ⟨"29.510", "5.2.2.6.1"⟩, ⟨"29.510", "5.2.2.7.1"⟩, ⟨"29.510", "5.2.2.8.1"⟩, ⟨"29.510", "5.2.2.9.1"⟩, ⟨"29.510", "5.3.1"⟩, ⟨"29.510", "5.3.2.1"⟩, ⟨"29.510", "5.3.2.2.1"⟩, ⟨"29.510", "5.4.1"⟩, ⟨"29.510", "5.4.2.1"⟩, ⟨"29.510", "5.5.1"⟩, ⟨"29.510", "5.5.2.1"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP", "SEPP", "NRF"]
  applies x := isAllowed x = true
  demands x := x.done = true
  respected := { kind := .scp, nfType := "SCP", op := .subscribe, about := "SCP", told := [(.targetInOtherNetwork, false)], done := true }
  broken := { kind := .scp, nfType := "SCP", op := .subscribe, about := "SCP", told := [(.targetInOtherNetwork, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def operationsMayBeUsed.watch : Watch operationsMayBeUsed where read := nrfInvoked "permission"

/-- An NRF of another PLMN does not register, update or deregister a profile in an NRF, nor read there the list of the instances or a profile. -/
abbrev foreignNrfHasNoAccess : Rule (NrfInvoked "NRF of another PLMN") where
  sources := [⟨"29.510", "5.2.2.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.nfType = "NRF" ∧ x.is .invokedByNrfOfOtherNetwork = true ∧ x.op ∈ registrationOps ++ [.listInstances, .retrieveProfile]
  demands x := x.done = false
  respected := { nfType := "NRF", op := .putProfile, told := [(.invokedByNrfOfOtherNetwork, true)], done := false }
  broken := { nfType := "NRF", op := .putProfile, told := [(.invokedByNrfOfOtherNetwork, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def foreignNrfHasNoAccess.watch : Watch foreignNrfHasNoAccess where read := nrfInvoked "NRF of another PLMN"

/-- Subscriptions to the status of instances, their notifications and their removal do not pass between an SCP and an NRF of different PLMNs, nor, for SCP or SEPP instances, between any two nodes of different PLMNs. SCP and SEPP instances are not discovered from another PLMN either. -/
abbrev scpStatusStaysInThePlmn : Rule (NrfInvoked "status across PLMNs") where
  sources := [⟨"29.510", "5.2.2.1"⟩, ⟨"29.510", "5.3.1"⟩, ⟨"29.510", "5.3.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.is .targetInOtherNetwork = true ∧ (x.op ∈ statusOps ∧ (x.kind = .scp ∨ x.about ∈ ["SCP", "SEPP"]) ∨ x.op = .discover ∧ x.about ∈ ["SCP", "SEPP"])
  demands x := x.done = false
  respected := { kind := .scp, nfType := "SCP", op := .subscribe, told := [(.targetInOtherNetwork, true)], done := false }
  broken := { nfType := "NRF", op := .notifyStatus, about := "SEPP", told := [(.targetInOtherNetwork, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpStatusStaysInThePlmn.watch : Watch scpStatusStaysInThePlmn where read := nrfInvoked "status across PLMNs"

/-- An operation that belongs to an optional feature is used only if both sides support this feature: the registration, the update and the removal of shared data with "Shared-Data-Registration"; their retrieval, and subscriptions to their changes with the notifications, with "Shared-Data-Retrieval"; the operations on SCP domain routing information with "SCPDRI". -/
abbrev operationsNeedTheirFeature : Rule (NrfInvoked "feature of an operation") where
  sources := [⟨"29.510", "5.2.1"⟩, ⟨"29.510", "5.2.2.1"⟩, ⟨"29.510", "5.2.2.2.1"⟩, ⟨"29.510", "5.2.2.2.4"⟩, ⟨"29.510", "5.2.2.3.1"⟩, ⟨"29.510", "5.2.2.4.1"⟩, ⟨"29.510", "5.2.2.5.1"⟩, ⟨"29.510", "5.2.2.6.1"⟩, ⟨"29.510", "5.2.2.7.1"⟩, ⟨"29.510", "5.3.2.1"⟩, ⟨"29.510", "6.1.9"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.isNot .featureSupported = true ∧ (x.op ∈ routingOps ++ [.putSharedData, .updateSharedData, .deregisterSharedData, .retrieveSharedData, .retrieveSharedDataList] ∨ x.op ∈ statusOps ∧ x.about = "shared data")
  demands x := x.done = false
  respected := { kind := .scp, nfType := "SCP", op := .getRoutingInfo, about := "SCP", told := [(.featureSupported, false)], done := false }
  broken := { kind := .scp, nfType := "SCP", op := .getRoutingInfo, about := "SCP", told := [(.featureSupported, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def operationsNeedTheirFeature.watch : Watch operationsNeedTheirFeature where read := nrfInvoked "feature of an operation"

/-- An NRF offers to other NFs the management of NF profiles, the discovery of NFs, OAuth 2.0 access tokens and bootstrapping. -/
abbrev nrfOffersItsServices : Rule (NrfDecided .offersService) where
  sources := [⟨"29.510", "5.1"⟩, ⟨"29.510", "5.2.1"⟩, ⟨"29.510", "5.3.1"⟩, ⟨"29.510", "5.4.1"⟩, ⟨"29.510", "5.5.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["Nnrf_NFManagement", "Nnrf_NFDiscovery", "Nnrf_AccessToken", "Nnrf_Bootstrapping"]
  demands x := x.done = true
  respected := { nfType := "NRF", about := "Nnrf_NFManagement", done := true }
  broken := { nfType := "NRF", about := "Nnrf_NFManagement", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfOffersItsServices.watch : Watch nrfOffersItsServices where read := nrfDecided .offersService

/-- An NRF that is configured with several PLMN IDs supports the registration, the update and the deregistration of the NF instances of each of them. -/
abbrev everyOwnPlmnIdIsServed : Rule (NrfDecided .servesPlmnId) where
  sources := [⟨"29.510", "5.2.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .ownPlmnId = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.ownPlmnId, true)], done := true }
  broken := { nfType := "NRF", told := [(.ownPlmnId, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def everyOwnPlmnIdIsServed.watch : Watch everyOwnPlmnIdIsServed where read := nrfDecided .servesPlmnId

/-- The scenarios with an SNPN, or with NFs in given places, and whether the procedures for two PLMNs are used in them. -/
def scenarios : List (String × Bool) := [
  ("SNPN without roaming", false), ("SNPN, credentials holder with AAA-S", false), ("SNPN, credentials holder with AUSF and UDM", true), ("SNPN, onboarding without default credentials server", false),
  ("SNPN, onboarding, default credentials server with AAA-S", false), ("SNPN, onboarding, default credentials server with AUSF and UDM", true),
  ("source and target NF in one PLMN that does not serve the UE", false), ("source NF in the home PLMN, target NF in the serving PLMN", true), ("source and target NF in any two PLMNs", true)]

/-- The procedures for one PLMN are used for an SNPN without roaming, for access or onboarding with an external AAA server, and for onboarding without a default credentials server; and for any source and target NF of one PLMN, be it serving a UE or not. Those for two PLMNs are used for access or onboarding with the AUSF and the UDM of the credentials holder or of the default credentials server, and between any two PLMNs, whichever of the two is the home one. -/
abbrev scenarioDecidesTheProcedures : Rule (NrfDecided .usesProcedures) where
  sources := [⟨"29.510", "5.1"⟩, ⟨"29.510", "5.2.2.1"⟩, ⟨"29.510", "5.3.2.1"⟩]
  strength := .must
  actors := ["NRF", "NF service consumer"]
  applies x := x.about ∈ scenarios.map (·.1)
  demands x := (x.about, x.done) ∈ scenarios
  respected := { nfType := "NRF", about := "SNPN, credentials holder with AUSF and UDM", done := true }
  broken := { nfType := "NRF", about := "SNPN without roaming", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scenarioDecidesTheProcedures.watch : Watch scenarioDecidesTheProcedures where read := nrfDecided .usesProcedures

/-- An NRF of a lower level that needs unknown shared data gets them from the NRF of the higher level where operation and maintenance configured them. -/
abbrev lowerNrfReadsSharedData : Rule (NrfDecided .readsSharedData) where
  sources := [⟨"29.510", "5.2.2.10"⟩, ⟨"29.510", "5.2.2.11"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .sharedDataAtHigherNrf = true ∧ x.is .unknownSharedDataNeeded = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.sharedDataAtHigherNrf, true), (.unknownSharedDataNeeded, true)], done := true }
  broken := { nfType := "NRF", told := [(.sharedDataAtHigherNrf, true), (.unknownSharedDataNeeded, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lowerNrfReadsSharedData.watch : Watch lowerNrfReadsSharedData where read := nrfDecided .readsSharedData

/-- A consumer that found in the profiles one identity of shared data that it does not know retrieves these shared data by their identity. -/
abbrev oneUnknownSharedDataIsRead : Rule (NrfDecided .readsSharedData) where
  sources := [⟨"29.510", "5.2.2.10"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.about = "SharedDataRetrieval" ∧ x.is .oneUnknownSharedDataId = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "SharedDataRetrieval", told := [(.oneUnknownSharedDataId, true)], done := true }
  broken := { nfType := "AMF", about := "SharedDataRetrieval", told := [(.oneUnknownSharedDataId, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneUnknownSharedDataIsRead.watch : Watch oneUnknownSharedDataIsRead where read := nrfDecided .readsSharedData

/-- A consumer that found in the profiles several identities of shared data that it does not know retrieves these shared data as a list. -/
abbrev severalUnknownSharedDataAreRead : Rule (NrfDecided .readsSharedData) where
  sources := [⟨"29.510", "5.2.2.11"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.about = "SharedDataListRetrieval" ∧ x.is .severalUnknownSharedDataIds = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "SharedDataListRetrieval", told := [(.severalUnknownSharedDataIds, true)], done := true }
  broken := { nfType := "AMF", about := "SharedDataListRetrieval", told := [(.severalUnknownSharedDataIds, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalUnknownSharedDataAreRead.watch : Watch severalUnknownSharedDataAreRead where read := nrfDecided .readsSharedData

/-! ## NRF sets -/

/-- All the NRF instances of an NRF set share the same data, such as the NF profiles that are registered and the subscriptions to the status of NFs. -/
abbrev setSharesItsContext : Rule (NrfDecided .sharesContext) where
  sources := [⟨"29.510", "5.2.2.1"⟩, ⟨"29.510", "5.3.2.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["NF profiles", "subscriptions"] ∧ x.is .nrfInSet = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "NF profiles", told := [(.nrfInSet, true)], done := true }
  broken := { nfType := "NRF", about := "NF profiles", told := [(.nrfInSet, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setSharesItsContext.watch : Watch setSharesItsContext where read := nrfDecided .sharesContext

/-- A consumer may have the identity of the NRF set by configuration, or learn it from the answer to a bootstrapping request. -/
abbrev setIdentityMayBeLearned : Rule (NrfDecided .learnsTheSet) where
  sources := [⟨"29.510", "5.2.2.1"⟩, ⟨"29.510", "5.3.2.1"⟩, ⟨"29.510", "5.5.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.about ∈ ["configuration", "bootstrapping response"] ∧ x.is .nrfInSet = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "configuration", told := [(.nrfInSet, true)], done := true }
  broken := { nfType := "AMF", about := "configuration", told := [(.nrfInSet, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setIdentityMayBeLearned.watch : Watch setIdentityMayBeLearned where read := nrfDecided .learnsTheSet

/-- A consumer may register with any NRF instance of the NRF set. -/
abbrev anyInstanceOfTheSetMayBeUsed : Rule (NrfDecided .registersWith) where
  sources := [⟨"29.510", "5.2.2.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.about = "any instance" ∧ x.is .nrfInSet = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "any instance", told := [(.nrfInSet, true)], done := true }
  broken := { nfType := "AMF", about := "any instance", told := [(.nrfInSet, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anyInstanceOfTheSetMayBeUsed.watch : Watch anyInstanceOfTheSetMayBeUsed where read := nrfDecided .registersWith

/-- When the NRF instance with which it registered is down, a consumer may do without a new registration in another instance of the set, since the instances share the profiles and the subscriptions. -/
abbrev noNewRegistrationIsNeeded : Rule (NrfDecided .registersAgain) where
  sources := [⟨"29.510", "5.2.2.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .nrfInSet = true ∧ x.is .registeredInstanceDown = true
  demands x := x.done = false
  respected := { nfType := "AMF", told := [(.nrfInSet, true), (.registeredInstanceDown, true)], done := false }
  broken := { nfType := "AMF", told := [(.nrfInSet, true), (.registeredInstanceDown, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNewRegistrationIsNeeded.watch : Watch noNewRegistrationIsNeeded where read := nrfDecided .registersAgain

/-- An NRF of an NRF set may give a binding indication for the instance that the consumer is to prefer, as when it registers, updates its profile or sends a heart-beat. -/
abbrev nrfMayGiveABinding : Rule (NrfDecided .givesBinding) where
  sources := [⟨"29.510", "5.2.2.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["registration", "update", "heart-beat"] ∧ x.is .nrfInSet = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "registration", told := [(.nrfInSet, true)], done := true }
  broken := { nfType := "NRF", about := "registration", told := [(.nrfInSet, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfMayGiveABinding.watch : Watch nrfMayGiveABinding where read := nrfDecided .givesBinding

/-! ## Registrations -/

/-- An NF that registered, with a status that lets it be discovered, can be discovered by other NFs. -/
abbrev registeredNfIsDiscoverable : Rule (NrfDecided .makesDiscoverable) where
  sources := [⟨"29.510", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .registered = true ∧ x.is .operativeStatus = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.registered, true), (.operativeStatus, true)], done := true }
  broken := { nfType := "NRF", told := [(.registered, true), (.operativeStatus, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredNfIsDiscoverable.watch : Watch registeredNfIsDiscoverable where read := nrfDecided .makesDiscoverable

/-- The NRF accepts the registration of instances of each NF type of the enumeration, and of custom NF types: those that 3GPP does not define, or that this version of the API does not. -/
abbrev everyNfTypeIsAccepted : Rule (NrfDecided .acceptsNfType) where
  sources := [⟨"29.510", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["defined type", "custom type"]
  demands x := x.done = true
  respected := { nfType := "NRF", about := "defined type", done := true }
  broken := { nfType := "NRF", about := "defined type", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def everyNfTypeIsAccepted.watch : Watch everyNfTypeIsAccepted where read := nrfDecided .acceptsNfType

/-- The NRF accepts a profile with vendor-specific attributes, with attributes whose type it does not know, or with `customInfo` for a custom NF type, and stores them with the profile. -/
abbrev unknownAttributesAreStored : Rule (NrfDecided .storesAttribute) where
  sources := [⟨"29.510", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["vendor-specific attribute", "attribute of unknown type", "customInfo"]
  demands x := x.done = true
  respected := { nfType := "NRF", about := "vendor-specific attribute", done := true }
  broken := { nfType := "NRF", about := "vendor-specific attribute", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownAttributesAreStored.watch : Watch unknownAttributesAreStored where read := nrfDecided .storesAttribute

/-- The NRF accepts changes of the vendor-specific attributes of a profile that is registered. -/
abbrev vendorAttributesCanBeChanged : Rule (NrfDecided .changesAttribute) where
  sources := [⟨"29.510", "5.2.2.3.1B"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about = "vendor-specific attribute"
  demands x := x.done = true
  respected := { nfType := "NRF", about := "vendor-specific attribute", done := true }
  broken := { nfType := "NRF", about := "vendor-specific attribute", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vendorAttributesCanBeChanged.watch : Watch vendorAttributesCanBeChanged where read := nrfDecided .changesAttribute

/-- Before it registers, an NF asks the NRF for its capabilities with an OPTIONS request on the collection of the NF instances, unless it already has the features of the NRF from bootstrapping. -/
abbrev capabilitiesAreChecked : Rule (NrfDecided .checksCapabilities) where
  sources := [⟨"29.510", "5.2.2.2.2"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.isNot .nrfFeaturesReceived = true ∧ x.isNot .registered = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.nrfFeaturesReceived, false), (.registered, false)], done := true }
  broken := { nfType := "AMF", told := [(.nrfFeaturesReceived, false), (.registered, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesAreChecked.watch : Watch capabilitiesAreChecked where read := nrfDecided .checksCapabilities

/-- In the answer to the OPTIONS request, the NRF may tell capabilities such as the support of compressed content in registrations, or of certain attributes of the profile. -/
abbrev capabilitiesMayBeTold : Rule (NrfDecided .tellsCapability) where
  sources := [⟨"29.510", "5.2.2.2.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["compressed content", "attributes of the profile"]
  demands x := x.done = true
  respected := { nfType := "NRF", about := "compressed content", done := true }
  broken := { nfType := "NRF", about := "compressed content", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesMayBeTold.watch : Watch capabilitiesMayBeTold where read := nrfDecided .tellsCapability

/-- A consumer does not register an NF instance, or shared data, with an identity that is already in use in the PLMN of the NRF. -/
abbrev identityIsUniqueInThePlmn : Rule (NrfDecided .usesIdentity) where
  sources := [⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "5.2.2.2.4"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.about ∈ ["NF instance", "shared data"] ∧ x.is .usedByAnother = true
  demands x := x.done = false
  respected := { nfType := "AMF", about := "NF instance", told := [(.usedByAnother, true)], done := false }
  broken := { nfType := "AMF", about := "NF instance", told := [(.usedByAnother, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def identityIsUniqueInThePlmn.watch : Watch identityIsUniqueInThePlmn where read := nrfDecided .usesIdentity

/-- The NRF handles a registration whose UUIDs have letters in upper case as if they were in lower case. -/
abbrev upperCaseIsAccepted : Rule (NrfDecided .treatsAsLowerCase) where
  sources := [⟨"29.510", "5.2.2.2.2"⟩, ⟨"29.510", "5.2.2.2.4"⟩, ⟨"29.510", "6.1.3.6.2"⟩, ⟨"29.510", "6.3.5.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .upperCaseUuid = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.upperCaseUuid, true)], done := true }
  broken := { nfType := "NRF", told := [(.upperCaseUuid, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upperCaseIsAccepted.watch : Watch upperCaseIsAccepted where read := nrfDecided .treatsAsLowerCase

/-- An NF whose registration was refused for unknown shared data may register these shared data in the NRF, and then try its registration again. -/
abbrev unknownSharedDataMayBeRegistered : Rule (NrfDecided .registersSharedDataFirst) where
  sources := [⟨"29.510", "5.2.2.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .refusedForUnknownSharedData = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.refusedForUnknownSharedData, true)], done := true }
  broken := { nfType := "AMF", told := [(.refusedForUnknownSharedData, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownSharedDataMayBeRegistered.watch : Watch unknownSharedDataMayBeRegistered where read := nrfDecided .registersSharedDataFirst

/-- An NF whose registration was refused because the shared data are not configured in the NRF may try again without identities of shared data in its profile. -/
abbrev sharedDataMayBeGivenUp : Rule (NrfDecided .registersWithoutSharedData) where
  sources := [⟨"29.510", "5.2.2.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .refusedForMissingConfiguration = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.refusedForMissingConfiguration, true)], done := true }
  broken := { nfType := "AMF", told := [(.refusedForMissingConfiguration, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedDataMayBeGivenUp.watch : Watch sharedDataMayBeGivenUp where read := nrfDecided .registersWithoutSharedData

/-- An NRF in which another NRF registered uses the profile of that one when it forwards or redirects discovery requests. -/
abbrev registeredNrfIsUsed : Rule (NrfDecided .usesInformationOfNrf) where
  sources := [⟨"29.510", "5.2.2.2.1"⟩, ⟨"29.510", "5.2.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .registered = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.registered, true)], done := true }
  broken := { nfType := "NRF", told := [(.registered, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registeredNrfIsUsed.watch : Watch registeredNrfIsUsed where read := nrfDecided .usesInformationOfNrf

/-- The NRF applies all the operations of a patch of a profile, or of shared data, or none: it never applies a part of them. -/
abbrev patchIsAtomic : Rule (NrfDecided .appliesPatch) where
  sources := [⟨"29.510", "5.2.2.3.1B"⟩, ⟨"29.510", "5.2.2.3.1D"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about = "a part"
  demands x := x.done = false
  respected := { nfType := "NRF", about := "a part", done := false }
  broken := { nfType := "NRF", about := "a part", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def patchIsAtomic.watch : Watch patchIsAtomic where read := nrfDecided .appliesPatch

/-- The deregistration removes the profile of the NF instance from the NRF or, with their feature, the shared data. -/
abbrev deregistrationRemoves : Rule (NrfDecided .removes) where
  sources := [⟨"29.510", "5.2.2.4.1"⟩, ⟨"29.510", "5.2.2.4.2"⟩, ⟨"29.510", "5.2.2.4.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["profile", "shared data"] ∧ x.is .succeeded = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "profile", told := [(.succeeded, true)], done := true }
  broken := { nfType := "NRF", about := "profile", told := [(.succeeded, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deregistrationRemoves.watch : Watch deregistrationRemoves where read := nrfDecided .removes

/-! ## Shared data -/

/-- An NRF with the feature "Shared-Data-Registration" supports the registration, the update and the removal of shared data by NFs, where the shared data are not configured in it by operation and maintenance. -/
abbrev sharedDataOperationsAreSupported : Rule (NrfDecided .supportsSharedDataOperation) where
  sources := [⟨"29.510", "5.2.1"⟩, ⟨"29.510", "5.2.2.1"⟩, ⟨"29.510", "5.2.2.2.1"⟩, ⟨"29.510", "5.2.2.2.4"⟩, ⟨"29.510", "5.2.2.3.1C"⟩, ⟨"29.510", "5.2.2.3.1D"⟩, ⟨"29.510", "5.2.2.4.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["registration", "update", "removal"] ∧ x.is .sharedRegistrationSupported = true ∧ x.isNot .sharedDataConfiguredLocally = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "registration", told := [(.sharedRegistrationSupported, true), (.sharedDataConfiguredLocally, false)], done := true }
  broken := { nfType := "NRF", about := "registration", told := [(.sharedRegistrationSupported, true), (.sharedDataConfiguredLocally, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedDataOperationsAreSupported.watch : Watch sharedDataOperationsAreSupported where read := nrfDecided .supportsSharedDataOperation

/-- Where the shared data are configured in the NRF by operation and maintenance, the NRF may do without the support of their registration, update and removal by NFs. -/
abbrev configuredSharedDataNeedNoOperation : Rule (NrfDecided .supportsSharedDataOperation) where
  sources := [⟨"29.510", "5.2.1"⟩, ⟨"29.510", "5.2.2.1"⟩, ⟨"29.510", "5.2.2.2.4"⟩, ⟨"29.510", "5.2.2.3.1C"⟩, ⟨"29.510", "5.2.2.3.1D"⟩, ⟨"29.510", "5.2.2.4.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["registration", "update", "removal"] ∧ x.is .sharedRegistrationSupported = true ∧ x.is .sharedDataConfiguredLocally = true
  demands x := x.done = false
  respected := { nfType := "NRF", about := "registration", told := [(.sharedRegistrationSupported, true), (.sharedDataConfiguredLocally, true)], done := false }
  broken := { nfType := "NRF", about := "registration", told := [(.sharedRegistrationSupported, true), (.sharedDataConfiguredLocally, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configuredSharedDataNeedNoOperation.watch : Watch configuredSharedDataNeedNoOperation where read := nrfDecided .supportsSharedDataOperation

/-- A replacement or a partial update of shared data, which operation and maintenance triggers, is made at all the consumers that share them, never at a part of them only. -/
abbrev sharedDataChangeEverywhere : Rule (NrfDecided .changesSharedDataAt) where
  sources := [⟨"29.510", "5.2.2.3.1C"⟩, ⟨"29.510", "5.2.2.3.1D"⟩]
  strength := .must
  actors := ["OA&M"]
  applies x := x.about = "a part of them"
  demands x := x.done = false
  respected := { nfType := "OA&M", about := "a part of them", done := false }
  broken := { nfType := "OA&M", about := "a part of them", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedDataChangeEverywhere.watch : Watch sharedDataChangeEverywhere where read := nrfDecided .changesSharedDataAt

/-- Operation and maintenance sees to it that one consumer only conveys to the NRF the replacement or the partial update of shared data. -/
abbrev oneConsumerConveysTheChange : Rule (NrfDecided .letsConvey) where
  sources := [⟨"29.510", "5.2.2.3.1C"⟩, ⟨"29.510", "5.2.2.3.1D"⟩]
  strength := .must
  actors := ["OA&M"]
  applies x := x.about ∈ ["replacement", "partial update"] ∧ x.is .otherConsumerConveysIt = true
  demands x := x.done = false
  respected := { nfType := "OA&M", about := "replacement", told := [(.otherConsumerConveysIt, true)], done := false }
  broken := { nfType := "OA&M", about := "replacement", told := [(.otherConsumerConveysIt, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneConsumerConveysTheChange.watch : Watch oneConsumerConveysTheChange where read := nrfDecided .letsConvey

/-! ## Heart-beats -/

/-- Each NF that is registered contacts the NRF periodically with an update of its profile, at the interval that the NRF gave it, to show that it is still operative. -/
abbrev heartBeatsArePeriodic : Rule (NrfDecided .sendsHeartBeat) where
  sources := [⟨"29.510", "5.2.1"⟩, ⟨"29.510", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "SEPP"]
  applies x := x.is .registered = true ∧ x.is .intervalElapsed = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.registered, true), (.intervalElapsed, true)], done := true }
  broken := { nfType := "AMF", told := [(.registered, true), (.intervalElapsed, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def heartBeatsArePeriodic.watch : Watch heartBeatsArePeriodic where read := nrfDecided .sendsHeartBeat

/-- The NRF changes the status of an NF to SUSPENDED when it has not updated its profile for the configured time, which is longer than the heart-beat interval. -/
abbrev silentNfIsSuspended : Rule (NrfDecided .suspends) where
  sources := [⟨"29.510", "5.2.2.3.2"⟩, ⟨"23.527", "6.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .silentTooLong = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.silentTooLong, true)], done := true }
  broken := { nfType := "NRF", told := [(.silentTooLong, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def silentNfIsSuspended.watch : Watch silentNfIsSuspended where read := nrfDecided .suspends

/-- The NRF does not change the status of an NF to SUSPENDED for want of heart-beats before the configured time is over, even if the heart-beat interval is. It is only about a change that is made for this reason, "missing heart-beats": one for another reason, such as a failure of the NF or a certificate that expired or was revoked (6.1.6.3.7), is not judged here. -/
abbrev nfIsNotSuspendedTooEarly : Rule (NrfDecided .suspends) where
  sources := [⟨"29.510", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about = "missing heart-beats" ∧ x.isNot .silentTooLong = true
  demands x := x.done = false
  respected := { nfType := "NRF", about := "missing heart-beats", told := [(.silentTooLong, false)], done := false }
  broken := { nfType := "NRF", about := "missing heart-beats", told := [(.silentTooLong, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nfIsNotSuspendedTooEarly.watch : Watch nfIsNotSuspendedTooEarly where read := nrfDecided .suspends

/-- An NF that is suspended, and its services, cannot be discovered any more. Nothing else has to be known; only an NF said at once to be suspended and to have the status REGISTERED or CANARY_RELEASE, which cannot be, is left out. -/
abbrev suspendedNfIsNotDiscoverable : Rule (NrfDecided .makesDiscoverable) where
  sources := [⟨"29.510", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .suspended = true ∧ x.is .operativeStatus = false
  demands x := x.done = false
  respected := { nfType := "NRF", told := [(.suspended, true)], done := false }
  broken := { nfType := "NRF", told := [(.suspended, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suspendedNfIsNotDiscoverable.watch : Watch suspendedNfIsNotDiscoverable where read := nrfDecided .makesDiscoverable

/-- Until the NRF has given a new heart-beat interval to the NF, with the answer to its next heart-beat, it checks its heart-beats with the former interval. -/
abbrev newIntervalWaitsUntilItIsTold : Rule (NrfDecided .checksWithNewInterval) where
  sources := [⟨"29.510", "5.2.2.3.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.isNot .newIntervalTold = true
  demands x := x.done = false
  respected := { nfType := "NRF", told := [(.newIntervalTold, false)], done := false }
  broken := { nfType := "NRF", told := [(.newIntervalTold, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newIntervalWaitsUntilItIsTold.watch : Watch newIntervalWaitsUntilItIsTold where read := nrfDecided .checksWithNewInterval

/-- An NF may be configured not to tell minor changes of its load, by a granularity or by thresholds that the load crosses. -/
abbrev minorLoadChangesMayBeWithheld : Rule (NrfDecided .withholdsLoad) where
  sources := [⟨"29.510", "5.2.2.3.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .minorLoadChange = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.minorLoadChange, true)], done := true }
  broken := { nfType := "AMF", told := [(.minorLoadChange, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def minorLoadChangesMayBeWithheld.watch : Watch minorLoadChangesMayBeWithheld where read := nrfDecided .withholdsLoad

/-! ## Authorization of subscriptions -/

/-- The NRF checks the attributes of the requester in a subscription, together with its access token if it has one, against the authorization attributes in the profiles of the NF instances to monitor. -/
abbrev subscriptionIsChecked : Rule (NrfDecided .checksAuthorization) where
  sources := [⟨"29.510", "5.2.2.5.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true
  demands x := x.done = true
  respected := { nfType := "NRF", done := true }
  broken := { nfType := "NRF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionIsChecked.watch : Watch subscriptionIsChecked where read := nrfDecided .checksAuthorization

/-- The NRF rejects a subscription that the authorization attributes of its NF instances do not allow for any of them. -/
abbrev unauthorizedSubscriptionIsRejected : Rule (NrfDecided .acceptsSubscription) where
  sources := [⟨"29.510", "5.2.2.5.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .noneAuthorized = true
  demands x := x.done = false
  respected := { nfType := "NRF", told := [(.noneAuthorized, true)], done := false }
  broken := { nfType := "NRF", told := [(.noneAuthorized, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorizedSubscriptionIsRejected.watch : Watch unauthorizedSubscriptionIsRejected where read := nrfDecided .acceptsSubscription

/-- The NRF may accept a subscription to a set of NF instances when only a part of them allows it. -/
abbrev partlyAuthorizedSetMayBeAccepted : Rule (NrfDecided .acceptsSubscription) where
  sources := [⟨"29.510", "5.2.2.5.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .forASet = true ∧ x.is .someAuthorized = true ∧ x.isNot .noneAuthorized = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.forASet, true), (.someAuthorized, true), (.noneAuthorized, false)], done := true }
  broken := { nfType := "NRF", told := [(.forASet, true), (.someAuthorized, true), (.noneAuthorized, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partlyAuthorizedSetMayBeAccepted.watch : Watch partlyAuthorizedSetMayBeAccepted where read := nrfDecided .acceptsSubscription

/-- When a subscription or a discovery request asks for complete profiles, the NRF verifies that the entity is authorized to have them, by its local policies or by an access token that grants it. -/
abbrev rightToCompleteProfilesIsVerified : Rule (NrfDecided .verifiesCompleteProfile) where
  sources := [⟨"29.510", "5.2.2.5.2"⟩, ⟨"29.510", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["subscription", "discovery"] ∧ x.is .completeProfileAsked = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "subscription", told := [(.completeProfileAsked, true)], done := true }
  broken := { nfType := "NRF", about := "subscription", told := [(.completeProfileAsked, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rightToCompleteProfilesIsVerified.watch : Watch rightToCompleteProfilesIsVerified where read := nrfDecided .verifiesCompleteProfile

/-- To an entity that is not authorized to have them, the NRF does not give complete profiles: it rejects the subscription or the discovery request, or handles it without access to them. -/
abbrev completeProfilesNeedAuthorization : Rule (NrfDecided .givesCompleteProfile) where
  sources := [⟨"29.510", "5.2.2.5.2"⟩, ⟨"29.510", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["subscription", "discovery"] ∧ x.isNot .completeProfileAuthorized = true
  demands x := x.done = false
  respected := { nfType := "NRF", about := "subscription", told := [(.completeProfileAuthorized, false)], done := false }
  broken := { nfType := "NRF", about := "subscription", told := [(.completeProfileAuthorized, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completeProfilesNeedAuthorization.watch : Watch completeProfilesNeedAuthorization where read := nrfDecided .givesCompleteProfile

/-! ## Life of a subscription -/

/-- A consumer that subscribes is ready to receive the notifications of the NRF at the callback URI that it gave. -/
abbrev consumerIsReadyForNotifications : Rule (NrfDecided .isReadyAtCallback) where
  sources := [⟨"29.510", "5.2.2.5.2"⟩, ⟨"29.510", "5.2.2.5.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is .succeeded = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.succeeded, true)], done := true }
  broken := { nfType := "AMF", told := [(.succeeded, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerIsReadyForNotifications.watch : Watch consumerIsReadyForNotifications where read := nrfDecided .isReadyAtCallback

/-- A consumer that wants further notifications after the end of its subscription, on NF instances or on SCP domain routing information, creates a new one. -/
abbrev expiredSubscriptionIsReplaced : Rule (NrfDecided .subscribesAgain) where
  sources := [⟨"29.510", "5.2.2.5.2"⟩, ⟨"29.510", "5.3.2.4"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.about ∈ ["NF instances", "SCP domain routing information"] ∧ x.is .subscriptionExpired = true ∧ x.is .wantsToGoOn = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "NF instances", told := [(.subscriptionExpired, true), (.wantsToGoOn, true)], done := true }
  broken := { nfType := "AMF", about := "NF instances", told := [(.subscriptionExpired, true), (.wantsToGoOn, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiredSubscriptionIsReplaced.watch : Watch expiredSubscriptionIsReplaced where read := nrfDecided .subscribesAgain

/-- A consumer may ask for a new validity time of its subscription when the present one is about to end. -/
abbrev subscriptionMayBeProlonged : Rule (NrfDecided .prolongs) where
  sources := [⟨"29.510", "5.2.2.5.6"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .aboutToExpire = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.aboutToExpire, true)], done := true }
  broken := { nfType := "AMF", told := [(.aboutToExpire, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionMayBeProlonged.watch : Watch subscriptionMayBeProlonged where read := nrfDecided .prolongs

end FiveG.Nrf
