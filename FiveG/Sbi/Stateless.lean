import FiveG.Sbi.Decisions

/-! Stateless network functions (29.500 6.5). -/
namespace FiveG.Sbi
open FiveG.Http (lower)

/-- A network function, such as an AMF, may become stateless by storing its contexts in the UDSF, or its own structured data in the UDR. -/
abbrev nfMayBecomeStateless : Rule (Decided .becomesStateless) where
  sources := [⟨"29.500", "6.5.1"⟩, ⟨"29.500", "6.5.2.1"⟩, ⟨"29.500", "6.5.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .contextsStoredOutside = true ∧ x.nfType ≠ "UDR" ∧ x.nfType ≠ "UDSF"
  demands x := x.done = true
  respected := { nfType := "AMF", circumstances := [(.contextsStoredOutside, true)], done := true }
  broken := { nfType := "AMF", circumstances := [(.contextsStoredOutside, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nfMayBecomeStateless.watch : Watch nfMayBecomeStateless where read := decided .becomesStateless

/-- A UDR and a UDSF cannot become stateless. -/
abbrev udrAndUdsfKeepState : Rule (Decided .becomesStateless) where
  sources := [⟨"29.500", "6.5.3.1"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.nfType = "UDR" ∨ x.nfType = "UDSF"
  demands x := x.done = false
  respected := { nfType := "UDR", circumstances := [], done := false }
  broken := { nfType := "UDR", circumstances := [], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def udrAndUdsfKeepState.watch : Watch udrAndUdsfKeepState where read := decided .becomesStateless

/-- A UDM, a PCF and an NEF may store their own structured data in the UDR. -/
abbrev ownDataMayBeInTheUdr : Rule (Decided .storesOwnDataInUdr) where
  sources := [⟨"29.500", "6.5.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.nfType ∈ ["UDM", "PCF", "NEF"]
  demands x := x.done = true
  respected := { nfType := "UDM", circumstances := [], done := true }
  broken := { nfType := "UDM", circumstances := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownDataMayBeInTheUdr.watch : Watch ownDataMayBeInTheUdr where read := decided .storesOwnDataInUdr

/-- An NF may be deployed with several stateless instances in a set of NF instances. -/
abbrev instancesMayFormASet : Rule (Decided .deploysInstancesInASet) where
  sources := [⟨"29.500", "6.5.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .contextsStoredOutside = true
  demands x := x.done = true
  respected := { circumstances := [(.contextsStoredOutside, true)], done := true }
  broken := { circumstances := [(.contextsStoredOutside, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def instancesMayFormASet.watch : Watch instancesMayFormASet where read := decided .deploysInstancesInASet

/-- The instances of an NF service may be grouped in an NF Service Set if they are interchangeable because they share the same context data. -/
abbrev interchangeableInstancesMayBeGrouped : Rule (Decided .groupsInstancesInServiceSet) where
  sources := [⟨"29.500", "6.5.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .instancesShareContexts = true
  demands x := x.done = true
  respected := { circumstances := [(.instancesShareContexts, true)], done := true }
  broken := { circumstances := [(.instancesShareContexts, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interchangeableInstancesMayBeGrouped.watch : Watch interchangeableInstancesMayBeGrouped where read := decided .groupsInstancesInServiceSet

/-- Instances of an NF service that do not share the same context data are not grouped in an NF Service Set. -/
abbrev othersAreNotGrouped : Rule (Decided .groupsInstancesInServiceSet) where
  sources := [⟨"29.500", "6.5.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isNot .instancesShareContexts = true
  demands x := x.done = false
  respected := { circumstances := [(.instancesShareContexts, false)], done := false }
  broken := { circumstances := [(.instancesShareContexts, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def othersAreNotGrouped.watch : Watch othersAreNotGrouped where read := decided .groupsInstancesInServiceSet

/-- A UDM, AUSF, UDR or PCF group may consist of one or several sets. -/
abbrev groupMayHaveSeveralSets : Rule (Decided .groupsSeveralSets) where
  sources := [⟨"29.500", "6.5.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.nfType ∈ ["UDM", "AUSF", "UDR", "PCF"]
  demands x := x.done = true
  respected := { nfType := "UDM", circumstances := [], done := true }
  broken := { nfType := "UDM", circumstances := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupMayHaveSeveralSets.watch : Watch groupMayHaveSeveralSets where read := decided .groupsSeveralSets

/-- An AMF that subscribes to notifications gives its GUAMI, or information about a backup AMF, in addition to its callback URI. -/
abbrev amfSaysWhoReplacesIt : Rule (Decided .givesGuamiOrBackupAmf) where
  sources := [⟨"29.500", "6.5.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.nfType = "AMF" ∧ x.is .subscribesToNotifications = true
  demands x := x.done = true
  respected := { nfType := "AMF", circumstances := [(.subscribesToNotifications, true)], done := true }
  broken := { nfType := "AMF", circumstances := [(.subscribesToNotifications, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfSaysWhoReplacesIt.watch : Watch amfSaysWhoReplacesIt where read := decided .givesGuamiOrBackupAmf

/-- An AMF that subscribes to notifications may give the name of the AMF service to which they are to be sent. -/
abbrev amfMayNameItsService : Rule (Decided .namesServiceForNotifications) where
  sources := [⟨"29.500", "6.5.2.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.nfType = "AMF" ∧ x.is .subscribesToNotifications = true
  demands x := x.done = true
  respected := { nfType := "AMF", circumstances := [(.subscribesToNotifications, true)], done := true }
  broken := { nfType := "AMF", circumstances := [(.subscribesToNotifications, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfMayNameItsService.watch : Watch amfMayNameItsService where read := decided .namesServiceForNotifications

/-- The service that an AMF names for notifications is one that it produces and has registered in the NRF, or a custom service registered in the NRF for this purpose. -/
abbrev namedServiceIsRegistered : Rule (Decided .namesServiceOfTheNrf) where
  sources := [⟨"29.500", "6.5.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.nfType = "AMF" ∧ x.is .serviceNamedForNotifications = true
  demands x := x.done = true
  respected := { nfType := "AMF", circumstances := [(.serviceNamedForNotifications, true)], done := true }
  broken := { nfType := "AMF", circumstances := [(.serviceNamedForNotifications, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namedServiceIsRegistered.watch : Watch namedServiceIsRegistered where read := decided .namesServiceOfTheNrf

/-- A consumer that subscribes may give the API URIs of the NRF in 3gpp-Sbi-Nrf-Uri-Callback, for the reselection of a consumer. -/
abbrev callbackNrfMayBeGiven : Rule (Decided .givesCallbackNrfUri) where
  sources := [⟨"29.500", "6.5.3.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .subscribesToNotifications = true
  demands x := x.done = true
  respected := { circumstances := [(.subscribesToNotifications, true)], done := true }
  broken := { circumstances := [(.subscribesToNotifications, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackNrfMayBeGiven.watch : Watch callbackNrfMayBeGiven where read := decided .givesCallbackNrfUri

/-- A producer, a consumer or an SCP may use the Nnrf_NFDiscovery service to discover the other instances of the set of its peer, or a backup AMF. -/
abbrev setMayBeDiscovered : Rule (Decided .discoversOthersOfTheSet) where
  sources := [⟨"29.500", "6.5.2.2"⟩, ⟨"29.500", "6.5.2.3"⟩, ⟨"29.500", "6.5.3.2"⟩, ⟨"29.500", "6.5.3.3"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .peerBelongsToSet = true ∨ x.is .peerHasBackupAmf = true
  demands x := x.done = true
  respected := { circumstances := [(.peerBelongsToSet, true)], done := true }
  broken := { circumstances := [(.peerBelongsToSet, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setMayBeDiscovered.watch : Watch setMayBeDiscovered where read := decided .discoversOthersOfTheSet

/-- To reselect a consumer, the NRF discovery URI received in 3gpp-Sbi-Nrf-Uri-Callback is used. -/
abbrev callbackNrfIsUsed : Rule (Decided .discoversWithCallbackNrfUri) where
  sources := [⟨"29.500", "6.5.3.2"⟩]
  strength := .should
  actors := ["NF service producer", "SCP"]
  applies x := x.is .callbackNrfUriReceived = true ∧ x.is .consumerHasChanged = true
  demands x := x.done = true
  respected := { circumstances := [(.callbackNrfUriReceived, true), (.consumerHasChanged, true)], done := true }
  broken := { circumstances := [(.callbackNrfUriReceived, true), (.consumerHasChanged, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackNrfIsUsed.watch : Watch callbackNrfIsUsed where read := decided .discoversWithCallbackNrfUri

/-- If the AMF gave the name of its service, the producer looks for the same service at the AMFs of the set or at the backup AMF, and sends the notifications to the endpoint address of this service, with its callback URI prefix if any. -/
abbrev sameAmfServiceIsUsed : Rule (Decided .usesEndpointOfSameService) where
  sources := [⟨"29.500", "6.5.2.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.is .sendsToOtherAmf = true ∧ x.is .serviceNamedForNotifications = true
  demands x := x.done = true
  respected := { circumstances := [(.sendsToOtherAmf, true), (.serviceNamedForNotifications, true)], done := true }
  broken := { circumstances := [(.sendsToOtherAmf, true), (.serviceNamedForNotifications, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameAmfServiceIsUsed.watch : Watch sameAmfServiceIsUsed where read := decided .usesEndpointOfSameService

/-- If the AMF did not give the name of a service, the notifications are sent to an endpoint address registered in the NF profile of the AMF. -/
abbrev profileEndpointIsUsed : Rule (Decided .usesEndpointOfNfProfile) where
  sources := [⟨"29.500", "6.5.2.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.is .sendsToOtherAmf = true ∧ x.isNot .serviceNamedForNotifications = true
  demands x := x.done = true
  respected := { circumstances := [(.sendsToOtherAmf, true), (.serviceNamedForNotifications, false)], done := true }
  broken := { circumstances := [(.sendsToOtherAmf, true), (.serviceNamedForNotifications, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def profileEndpointIsUsed.watch : Watch profileEndpointIsUsed where read := decided .usesEndpointOfNfProfile

/-- The producer or the consumer that has an AMF as its peer may subscribe to GUAMI changes with AMFStatusChange. -/
abbrev amfStatusMayBeFollowed : Rule (Decided .subscribesToAmfStatus) where
  sources := [⟨"29.500", "6.5.2.2"⟩, ⟨"29.500", "6.5.2.3"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .peerIsAmf = true
  demands x := x.done = true
  respected := { circumstances := [(.peerIsAmf, true)], done := true }
  broken := { circumstances := [(.peerIsAmf, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfStatusMayBeFollowed.watch : Watch amfStatusMayBeFollowed where read := decided .subscribesToAmfStatus

/-- A node may become aware that its peer has changed by an AMFStatusChange notification of an AMF, by an updated binding in a request whose entity at the binding level is another one, by an error response, by a failure of the link, or by a notification of the NRF that the peer has deregistered. -/
abbrev peerChangeMayBeNoticed : Rule (Decided .noticesPeerChange) where
  sources := [⟨"29.500", "6.5.2.2"⟩, ⟨"29.500", "6.5.2.3"⟩, ⟨"29.500", "6.5.3.2"⟩, ⟨"29.500", "6.5.3.3"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .statusChangeNotified = true ∧ x.is .peerIsAmf = true ∨ x.is .bindingLevelEntityChanged = true ∨ x.is .errorReceived = true ∨ x.is .linkFailed = true ∨ x.is .deregistrationNotified = true
  demands x := x.done = true
  respected := { circumstances := [(.linkFailed, true)], done := true }
  broken := { circumstances := [(.linkFailed, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peerChangeMayBeNoticed.watch : Watch peerChangeMayBeNoticed where read := decided .noticesPeerChange

/-- The response of an instance that has been replaced may be a 3xx redirection to the new one. -/
abbrev replacedPeerMayRedirect : Rule (Decided .redirectsToNewPeer) where
  sources := [⟨"29.500", "6.5.2.2"⟩, ⟨"29.500", "6.5.2.3"⟩, ⟨"29.500", "6.5.3.2"⟩, ⟨"29.500", "6.5.3.3"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .hasBeenReplaced = true
  demands x := x.done = true
  respected := { circumstances := [(.hasBeenReplaced, true)], done := true }
  broken := { circumstances := [(.hasBeenReplaced, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacedPeerMayRedirect.watch : Watch replacedPeerMayRedirect where read := decided .redirectsToNewPeer

/-- A node that becomes aware that its peer has changed, and does not know the new one, selects one; instead of an AMF, it selects an AMF of the AMF set or the backup AMF received earlier. -/
abbrev newPeerIsSelected : Rule (Decided .selectsNewPeer) where
  sources := [⟨"29.500", "6.5.2.2"⟩, ⟨"29.500", "6.5.2.3"⟩, ⟨"29.500", "6.5.3.2"⟩, ⟨"29.500", "6.5.3.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .awareOfPeerChange = true ∧ x.isNot .newPeerKnown = true
  demands x := x.done = true ∧ (x.is .peerIsAmf = true → x.is .chosenWithinSetOrBackup = true)
  respected := { circumstances := [(.awareOfPeerChange, true), (.newPeerKnown, false), (.peerIsAmf, true), (.chosenWithinSetOrBackup, true)], done := true }
  broken := { circumstances := [(.awareOfPeerChange, true), (.newPeerKnown, false), (.peerIsAmf, true), (.chosenWithinSetOrBackup, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newPeerIsSelected.watch : Watch newPeerIsSelected where read := decided .selectsNewPeer

/-- If binding information is available and the node supports the binding mechanism, it reselects by the binding information. -/
abbrev bindingGuidesTheReselection : Rule (Decided .reselectsByBinding) where
  sources := [⟨"29.500", "6.5.3.2"⟩, ⟨"29.500", "6.5.3.3"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .awareOfPeerChange = true ∧ x.isNot .newPeerKnown = true ∧ x.is .bindingInfoAvailable = true ∧ x.is .supportsBinding = true
  demands x := x.done = true
  respected := { circumstances := [(.awareOfPeerChange, true), (.newPeerKnown, false), (.bindingInfoAvailable, true), (.supportsBinding, true)], done := true }
  broken := { circumstances := [(.awareOfPeerChange, true), (.newPeerKnown, false), (.bindingInfoAvailable, true), (.supportsBinding, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindingGuidesTheReselection.watch : Watch bindingGuidesTheReselection where read := decided .reselectsByBinding

/-- If binding information is not available, or the node does not support the binding mechanism, it reselects as 23.527 6.5.3 says for a producer, and 6.6.3 for a consumer. -/
abbrev reselectionWithoutBinding : Rule (Decided .reselectsWithoutBinding) where
  sources := [⟨"29.500", "6.5.3.2"⟩, ⟨"29.500", "6.5.3.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .awareOfPeerChange = true ∧ x.isNot .newPeerKnown = true ∧ (x.isNot .bindingInfoAvailable = true ∨ x.isNot .supportsBinding = true)
  demands x := x.done = true
  respected := { circumstances := [(.awareOfPeerChange, true), (.newPeerKnown, false), (.bindingInfoAvailable, false)], done := true }
  broken := { circumstances := [(.awareOfPeerChange, true), (.newPeerKnown, false), (.bindingInfoAvailable, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reselectionWithoutBinding.watch : Watch reselectionWithoutBinding where read := decided .reselectsWithoutBinding

/-- After a change of consumer, a default notification goes to the default notification URI of the default notification subscription of the reselected consumer. -/
abbrev defaultUriOfTheNewConsumer : Rule (Decided .usesDefaultNotificationUri) where
  sources := [⟨"29.500", "6.5.2.2"⟩, ⟨"29.500", "6.5.3.2"⟩]
  strength := .must
  actors := ["NF service producer", "SCP"]
  applies x := x.is .awareOfPeerChange = true ∧ x.is .consumerHasChanged = true ∧ x.is .defaultNotification = true
  demands x := x.done = true
  respected := { circumstances := [(.awareOfPeerChange, true), (.consumerHasChanged, true), (.defaultNotification, true)], done := true }
  broken := { circumstances := [(.awareOfPeerChange, true), (.consumerHasChanged, true), (.defaultNotification, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultUriOfTheNewConsumer.watch : Watch defaultUriOfTheNewConsumer where read := decided .usesDefaultNotificationUri

/-- After a change of consumer, for other notifications, the authority and the callback URI prefix, if any, of the notification URI are replaced by those of the new consumer. -/
abbrev callbackUriIsRewritten : Rule (Decided .rewritesCallbackUri) where
  sources := [⟨"29.500", "6.5.2.2"⟩, ⟨"29.500", "6.5.3.2"⟩]
  strength := .must
  actors := ["NF service producer", "SCP"]
  applies x := x.is .awareOfPeerChange = true ∧ x.is .consumerHasChanged = true ∧ x.isNot .defaultNotification = true
  demands x := x.done = true
  respected := { circumstances := [(.awareOfPeerChange, true), (.consumerHasChanged, true), (.defaultNotification, false)], done := true }
  broken := { circumstances := [(.awareOfPeerChange, true), (.consumerHasChanged, true), (.defaultNotification, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackUriIsRewritten.watch : Watch callbackUriIsRewritten where read := decided .rewritesCallbackUri

/-- When the port number and callback URI prefix of the new consumer are not available, those of the old notification URI are reused. -/
abbrev oldPortAndPrefixAreReused : Rule (Decided .reusesOldPortAndPrefix) where
  sources := [⟨"29.500", "6.5.2.2"⟩, ⟨"29.500", "6.5.3.2"⟩]
  strength := .should
  actors := ["NF service producer", "SCP"]
  applies x := x.is .replacesAuthority = true ∧ x.isNot .newPortAndPrefixAvailable = true
  demands x := x.done = true
  respected := { circumstances := [(.replacesAuthority, true), (.newPortAndPrefixAvailable, false)], done := true }
  broken := { circumstances := [(.replacesAuthority, true), (.newPortAndPrefixAvailable, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldPortAndPrefixAreReused.watch : Watch oldPortAndPrefixAreReused where read := decided .reusesOldPortAndPrefix

/-- After a change of producer, the apiRoot of the resource URIs is replaced by that of the new producer. -/
abbrev apiRootIsReplaced : Rule (Decided .replacesApiRoot) where
  sources := [⟨"29.500", "6.5.2.3"⟩, ⟨"29.500", "6.5.3.3"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.is .awareOfPeerChange = true ∧ x.isNot .consumerHasChanged = true
  demands x := x.done = true
  respected := { circumstances := [(.awareOfPeerChange, true), (.consumerHasChanged, false)], done := true }
  broken := { circumstances := [(.awareOfPeerChange, true), (.consumerHasChanged, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def apiRootIsReplaced.watch : Watch apiRootIsReplaced where read := decided .replacesApiRoot

/-- The URI made for the new peer is used in subsequent communication. -/
abbrev newUriIsUsedFromThenOn : Rule (Decided .keepsUsingNewUri) where
  sources := [⟨"29.500", "6.5.2.2"⟩, ⟨"29.500", "6.5.2.3"⟩, ⟨"29.500", "6.5.3.2"⟩, ⟨"29.500", "6.5.3.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .uriReplaced = true
  demands x := x.done = true
  respected := { circumstances := [(.uriReplaced, true)], done := true }
  broken := { circumstances := [(.uriReplaced, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newUriIsUsedFromThenOn.watch : Watch newUriIsUsedFromThenOn where read := decided .keepsUsingNewUri

/-- Each instance of a set is prepared to receive the notifications, or the updates of resources, that were for another one: it handles them, answers with a 3xx redirection to a new instance, or with another HTTP error. -/
abbrev membersOfASetArePrepared : Rule (Decided .handlesRedirectsOrRejects) where
  sources := [⟨"29.500", "6.5.2.2"⟩, ⟨"29.500", "6.5.2.3"⟩, ⟨"29.500", "6.5.3.2"⟩, ⟨"29.500", "6.5.3.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .memberOfSet = true ∧ (x.is .notificationForPeer = true ∨ x.is .resourceUpdateForPeer = true)
  demands x := x.done = true
  respected := { circumstances := [(.memberOfSet, true), (.notificationForPeer, true)], done := true }
  broken := { circumstances := [(.memberOfSet, true), (.notificationForPeer, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def membersOfASetArePrepared.watch : Watch membersOfASetArePrepared where read := decided .handlesRedirectsOrRejects

/-- A producer is prepared to receive updates of the resources of the service, and a consumer the notifications of the service, from any instance of the set of its peer. -/
abbrev anyMemberMaySend : Rule (Decided .acceptsFromAnyOfTheSet) where
  sources := [⟨"29.500", "6.5.2.2"⟩, ⟨"29.500", "6.5.2.3"⟩, ⟨"29.500", "6.5.3.2"⟩, ⟨"29.500", "6.5.3.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .peerBelongsToSet = true ∧ (x.is .updateOfResource = true ∨ x.is .notificationOfService = true)
  demands x := x.done = true
  respected := { circumstances := [(.peerBelongsToSet, true), (.notificationOfService, true)], done := true }
  broken := { circumstances := [(.peerBelongsToSet, true), (.notificationOfService, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anyMemberMaySend.watch : Watch anyMemberMaySend where read := decided .acceptsFromAnyOfTheSet

/-- A new consumer that does not support the handling of notifications whose URI was rewritten for it, or an AMF to which the UE moved from another AMF set, updates the producers with its new callback URI. -/
abbrev newConsumerGivesItsUri : Rule (Decided .givesNewCallbackUri) where
  sources := [⟨"29.500", "6.5.2.2"⟩, ⟨"29.500", "6.5.3.2"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.is .tookContextsOver = true ∧ (x.isNot .handlesRewrittenUri = true ∨ x.is .comesFromOtherAmfSet = true)
  demands x := x.done = true
  respected := { circumstances := [(.tookContextsOver, true), (.handlesRewrittenUri, false)], done := true }
  broken := { circumstances := [(.tookContextsOver, true), (.handlesRewrittenUri, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newConsumerGivesItsUri.watch : Watch newConsumerGivesItsUri where read := decided .givesNewCallbackUri

/-- For an explicit subscription, a new consumer that cannot take notifications sent to a rewritten URI is advised to give its new URI by updating the subscription or creating a new one, depending on the API. A recommendation, as the update itself is. -/
abbrev explicitSubscriptionIsUpdated : Rule (Decided .updatesOrReplacesSubscription) where
  sources := [⟨"29.500", "6.5.3.2"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.is .tookContextsOver = true ∧ x.isNot .handlesRewrittenUri = true ∧ x.is .explicitSubscription = true
  demands x := x.done = true
  respected := { circumstances := [(.tookContextsOver, true), (.handlesRewrittenUri, false), (.explicitSubscription, true)], done := true }
  broken := { circumstances := [(.tookContextsOver, true), (.handlesRewrittenUri, false), (.explicitSubscription, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def explicitSubscriptionIsUpdated.watch : Watch explicitSubscriptionIsUpdated where read := decided .updatesOrReplacesSubscription

/-- For an implicit subscription, a new consumer that cannot take notifications sent to a rewritten URI is advised to give its new URI in a service update request. A recommendation, as the update itself is. -/
abbrev implicitSubscriptionIsUpdated : Rule (Decided .updatesByServiceRequest) where
  sources := [⟨"29.500", "6.5.3.2"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.is .tookContextsOver = true ∧ x.isNot .handlesRewrittenUri = true ∧ x.isNot .explicitSubscription = true
  demands x := x.done = true
  respected := { circumstances := [(.tookContextsOver, true), (.handlesRewrittenUri, false), (.explicitSubscription, false)], done := true }
  broken := { circumstances := [(.tookContextsOver, true), (.handlesRewrittenUri, false), (.explicitSubscription, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def implicitSubscriptionIsUpdated.watch : Watch implicitSubscriptionIsUpdated where read := decided .updatesByServiceRequest

/-- A consumer that subscribes to notifications, and a producer that receives a request to establish a service, may give a binding indication. -/
abbrev statelessNfMayGiveABinding : Rule (Decided .givesBindingIndication) where
  sources := [⟨"29.500", "6.5.3.2"⟩, ⟨"29.500", "6.5.3.3"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .subscribesToNotifications = true ∨ x.is .establishesService = true
  demands x := x.done = true
  respected := { circumstances := [(.subscribesToNotifications, true)], done := true }
  broken := { circumstances := [(.subscribesToNotifications, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statelessNfMayGiveABinding.watch : Watch statelessNfMayGiveABinding where read := decided .givesBindingIndication

/-- A new consumer may include an updated binding indication in a service request or a notification response; a new producer may do so in a notification or callback request, if this is not restricted. -/
abbrev updatedBindingMayBeGiven : Rule (Decided .givesUpdatedBinding) where
  sources := [⟨"29.500", "6.5.3.2"⟩, ⟨"29.500", "6.5.3.3"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .tookContextsOver = true ∧ (x.is .sendsServiceRequest = true ∨ x.is .sendsNotificationResponse = true ∨ x.is .sendsNotificationRequest = true) ∧ ¬ (x.is .sendsNotificationRequest = true ∧ x.is .notificationBindingRestricted = true)
  demands x := x.done = true
  respected := { circumstances := [(.tookContextsOver, true), (.sendsServiceRequest, true)], done := true }
  broken := { circumstances := [(.tookContextsOver, true), (.sendsServiceRequest, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatedBindingMayBeGiven.watch : Watch updatedBindingMayBeGiven where read := decided .givesUpdatedBinding

/-- A producer does not send an updated binding indication in a notification request when this is restricted for the callback URI. -/
abbrev restrictedUpdateIsNotSent : Rule (Decided .givesUpdatedBinding) where
  sources := [⟨"29.500", "6.5.3.3"⟩, ⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.is .sendsNotificationRequest = true ∧ x.is .notificationBindingRestricted = true
  demands x := x.done = false
  respected := { circumstances := [(.sendsNotificationRequest, true), (.notificationBindingRestricted, true)], done := false }
  broken := { circumstances := [(.sendsNotificationRequest, true), (.notificationBindingRestricted, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictedUpdateIsNotSent.watch : Watch restrictedUpdateIsNotSent where read := decided .givesUpdatedBinding

/-- An AMF that receives a request to establish a service may give information about a backup AMF in a suitable resource. -/
abbrev backupAmfMayBeTold : Rule (Decided .givesBackupAmf) where
  sources := [⟨"29.500", "6.5.2.3"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.nfType = "AMF" ∧ x.is .establishesService = true
  demands x := x.done = true
  respected := { nfType := "AMF", circumstances := [(.establishesService, true)], done := true }
  broken := { nfType := "AMF", circumstances := [(.establishesService, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def backupAmfMayBeTold.watch : Watch backupAmfMayBeTold where read := decided .givesBackupAmf

/-- A new producer may generate a new resource URI and return it to the consumer when it receives a service request related to the resource. -/
abbrev newProducerMayGiveANewUri : Rule (Decided .returnsNewResourceUri) where
  sources := [⟨"29.500", "6.5.3.3"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.is .tookContextsOver = true ∧ x.is .requestForResource = true
  demands x := x.done = true
  respected := { circumstances := [(.tookContextsOver, true), (.requestForResource, true)], done := true }
  broken := { circumstances := [(.tookContextsOver, true), (.requestForResource, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newProducerMayGiveANewUri.watch : Watch newProducerMayGiveANewUri where read := decided .returnsNewResourceUri

/-- An SCP that detects that the target of a request, a service or a notification request, is not available reselects one by the Routing Binding Indication or the 3gpp-Sbi-Discovery headers, if the request has them. -/
abbrev scpReselectsTheTarget : Rule (Decided .reselectsByProvidedInfo) where
  sources := [⟨"29.500", "6.5.3.2"⟩, ⟨"29.500", "6.5.3.3"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .targetUnavailable = true ∧ x.is .selectionInfoProvided = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.targetUnavailable, true), (.selectionInfoProvided, true)], done := true }
  broken := { kind := .scp, circumstances := [(.targetUnavailable, true), (.selectionInfoProvided, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpReselectsTheTarget.watch : Watch scpReselectsTheTarget where read := decided .reselectsByProvidedInfo

end FiveG.Sbi
