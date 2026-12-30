import FiveG.Nrf.Requests

/-! What the NRF notifies to its subscribers, when, and what these do with it (29.510 5.2.2.6, 5.3.2.5). Where a notification is delivered is in `FiveG/Sbi/Notifications.lean`. -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## Messages -/

/-- A notification of the NRF, on NF instances or on SCP domain routing information, is sent to the callback URI that the consumer gave when it subscribed, with its path and its query. -/
abbrev notificationGoesToTheWholeUri : Rule (NrfSent "path of a notification") where
  sources := [⟨"29.510", "5.2.2.6.1"⟩, ⟨"29.510", "5.2.2.6.2"⟩, ⟨"29.510", "5.2.2.6.3"⟩, ⟨"29.510", "5.2.2.6.4"⟩, ⟨"29.510", "5.3.2.5"⟩, ⟨"29.510", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.notifyStatus, .notifyRoutingInfo] = true ∧ x.known "callback URI" ≠ [] ∧ isIndirect x.sent.facts = false
  demands x := ∃ u ∈ x.known "callback URI", ∃ r ∈ Http.Uri.read u, r.path = x.request.path ∧ r.query = x.request.query
  respected := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_DEREGISTERED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1, .known "callback URI" "https://amf1.example.com/notify/7"]) (sender := anNrf) (to := aConsumer) }
  broken := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_DEREGISTERED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1, .known "callback URI" "https://amf1.example.com/notify/8"]) (sender := anNrf) (to := aConsumer) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationGoesToTheWholeUri.watch : Watch notificationGoesToTheWholeUri where read := nrfMessages "path of a notification"

/-- The new state of a profile in a notification: whole, or as changes. -/
def profileGiven (j : Json) : Bool := (j.values "nfProfile" ++ j.values "completeNfProfile").any Json.isObject || !(elementsAt j "profileChanges").isEmpty
def notificationContent (j : Json) : Bool :=
  let event := textAt j "event"
  event.isSome && j.one "nfInstanceUri" Json.isString && (event != some "NF_REGISTERED" || (j.values "nfProfile" ++ j.values "completeNfProfile").any Json.isObject) && (event != some "NF_PROFILE_CHANGED" || profileGiven j)

/-- A notification on an NF instance names the event and the instance. That of a registration has the profile as well, and that of a changed profile the new data of the profile, whole or as changes. -/
abbrev notificationHasItsContent : Rule (NrfSent "content of a notification") where
  sources := [⟨"29.510", "5.2.2.6.2"⟩, ⟨"29.510", "6.1.5.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.notifyStatus] = true ∧ textAt x.json "event" ≠ some "SHARED_DATA_CHANGED"
  demands x := notificationContent x.json = true
  respected := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_REGISTERED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfProfile\":{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1]) (sender := anNrf) (to := aConsumer) }
  broken := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_REGISTERED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1]) (sender := anNrf) (to := aConsumer) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationHasItsContent.watch : Watch notificationHasItsContent where read := nrfMessages "content of a notification"

/-- A notification on SCP domain routing information has this information as it is after the change. -/
abbrev routingNotificationHasTheMap : Rule (NrfSent "content of a routing notification") where
  sources := [⟨"29.510", "5.3.2.5"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.notifyRoutingInfo] = true
  demands x := ∃ i ∈ x.json.values "routingInfo", i.has "scpDomainList" = true
  respected := { sent := nrfAsk .notifyRoutingInfo "{\"routingInfo\":{\"scpDomainList\":{}}}" (sender := anNrf) (to := nrfScp), intent := some .notifyRoutingInfo }
  broken := { sent := nrfAsk .notifyRoutingInfo "{}" (sender := anNrf) (to := nrfScp), intent := some .notifyRoutingInfo }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingNotificationHasTheMap.watch : Watch routingNotificationHasTheMap where read := nrfMessages "content of a routing notification"

/-- The event that is notified for what happened to the NF instance. Nothing is said here of a change to CANARY_RELEASE that is notified to a subscriber without the feature. -/
def eventFor {a : String} (x : NrfSent a) : Option String :=
  if x.is .becomesCanary && !x.is .subscriberSupportsCanary then none
  else if x.is .newlyRegistered then some "NF_REGISTERED" else if x.is .deregistered then some "NF_DEREGISTERED"
  else if [.profileChanged, .statusChanged, .startsMatching, .stopsMatching].any x.is then some "NF_PROFILE_CHANGED" else none

/-- The event is NF_REGISTERED for a new registration, NF_DEREGISTERED for a deregistration, and NF_PROFILE_CHANGED for a change of the profile or of the status, also when by this change the instance begins or ceases to belong to the NFs of the subscription, or to be accessible to the subscriber. The case of a change to CANARY_RELEASE for a subscriber that does not support the feature is left out. -/
abbrev eventIsOfTheOccasion : Rule (NrfSent "event of a notification") where
  sources := [⟨"29.510", "5.2.2.6.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.notifyStatus] = true ∧ (eventFor x).isSome = true
  demands x := textAt x.json "event" = eventFor x
  respected := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_PROFILE_CHANGED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfProfile\":{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"},\"conditionEvent\":\"NF_REMOVED\"}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1]) (sender := anNrf) (to := aConsumer), told := [(.stopsMatching, true)] }
  broken := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_DEREGISTERED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1]) (sender := anNrf) (to := aConsumer), told := [(.stopsMatching, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventIsOfTheOccasion.watch : Watch eventIsOfTheOccasion where read := nrfMessages "event of a notification"

/-- A notification of a changed profile says with `conditionEvent` that by this change the NF instance begins to match the condition of the subscription, or to be accessible to the subscriber: NF_ADDED; or that it ceases to: NF_REMOVED. Without such a change, the attribute is not there. -/
abbrev matchingChangeIsIndicated : Rule (NrfSent "reason of a notification") where
  sources := [⟨"29.510", "5.2.2.6.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.notifyStatus] = true ∧ textAt x.json "event" = some "NF_PROFILE_CHANGED" ∧ (x.is .startsMatching = true ∨ x.is .stopsMatching = true ∨ x.isNot .startsMatching = true ∧ x.isNot .stopsMatching = true)
  demands x := textAt x.json "conditionEvent" = if x.is .startsMatching = true then some "NF_ADDED" else if x.is .stopsMatching = true then some "NF_REMOVED" else none
  respected := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_PROFILE_CHANGED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfProfile\":{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"},\"conditionEvent\":\"NF_REMOVED\"}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1]) (sender := anNrf) (to := aConsumer), told := [(.stopsMatching, true)] }
  broken := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_PROFILE_CHANGED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfProfile\":{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1]) (sender := anNrf) (to := aConsumer), told := [(.stopsMatching, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def matchingChangeIsIndicated.watch : Watch matchingChangeIsIndicated where read := nrfMessages "reason of a notification"

/-- The NRF may tell the change of a profile with the whole new profile. -/
abbrev wholeProfileMayBeSent : Rule (NrfSent "whole profile in a notification") where
  sources := [⟨"29.510", "5.2.2.6.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.asksFor [.notifyStatus] = true ∧ textAt x.json "event" = some "NF_PROFILE_CHANGED"
  demands x := x.json.has "nfProfile" = true ∨ x.json.has "completeNfProfile" = true
  respected := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_PROFILE_CHANGED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfProfile\":{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1]) (sender := anNrf) (to := aConsumer) }
  broken := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_PROFILE_CHANGED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"profileChanges\":[{\"op\":\"REPLACE\",\"path\":\"/capacity\"}]}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1]) (sender := anNrf) (to := aConsumer) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wholeProfileMayBeSent.watch : Watch wholeProfileMayBeSent where read := nrfMessages "whole profile in a notification"

/-- The NRF may tell the change of a profile with the changes only, from a profile that the consumer may have from a discovery. -/
abbrev changesMayBeSent : Rule (NrfSent "changes in a notification") where
  sources := [⟨"29.510", "5.2.2.6.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.asksFor [.notifyStatus] = true ∧ textAt x.json "event" = some "NF_PROFILE_CHANGED"
  demands x := elementsAt x.json "profileChanges" ≠ []
  respected := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_PROFILE_CHANGED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"profileChanges\":[{\"op\":\"REPLACE\",\"path\":\"/capacity\"}]}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1]) (sender := anNrf) (to := aConsumer) }
  broken := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_PROFILE_CHANGED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfProfile\":{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1]) (sender := anNrf) (to := aConsumer) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changesMayBeSent.watch : Watch changesMayBeSent where read := nrfMessages "changes in a notification"

/-- The identities of the service instances in the profile of a notification, in either form of the list. -/
def serviceInstancesIn (j : Json) : List String := ((j.values "nfProfile" ++ j.values "completeNfProfile").flatMap fun p => elementsAt p "nfServices" ++ elementsAt p "nfServiceList").filterMap (textAt · "serviceInstanceId")
/-- The last segments of the paths that a notification says to be removed. -/
def pathsRemoved (j : Json) : List String := (elementsAt j "profileChanges").filterMap fun c => if (textAt c "op").any (sameText · "remove") then (textAt c "path").map lastSegment else none

/-- When a service instance changes to the status CANARY_RELEASE, a subscriber that does not support the feature "Canary-Release" gets a notification NF_PROFILE_CHANGED in which this service instance is no longer in the profile. -/
abbrev canaryServiceIsRemoved : Rule (NrfSent "service instance that becomes a canary") where
  sources := [⟨"29.510", "5.2.2.6.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.notifyStatus] = true ∧ x.is .serviceBecomesCanary = true ∧ x.isNot .subscriberSupportsCanary = true ∧ x.known "service instance that becomes a canary" ≠ []
  demands x := textAt x.json "event" = some "NF_PROFILE_CHANGED" ∧ profileGiven x.json = true ∧ ∀ s ∈ x.known "service instance that becomes a canary", s ∉ serviceInstancesIn x.json ∧ (x.json.has "profileChanges" = true → elementsAt x.json "profileChanges" ≠ [] ∧ (s ∈ pathsRemoved x.json ∨ (elementsAt x.json "profileChanges").any (fun c => (textAt c "path").any fun p => p == "/nfServices" || p == "/nfServiceList") = true))
  respected := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_PROFILE_CHANGED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"profileChanges\":[{\"op\":\"REMOVE\",\"path\":\"/nfServiceList/s1\"}]}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1, .known "service instance that becomes a canary" "s1"]) (sender := anNrf) (to := aConsumer), told := [(.serviceBecomesCanary, true), (.subscriberSupportsCanary, false)] }
  broken := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_PROFILE_CHANGED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfProfile\":{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\",\"nfServiceList\":{\"s1\":{\"serviceInstanceId\":\"s1\",\"nfServiceStatus\":\"CANARY_RELEASE\"}}}}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1, .known "service instance that becomes a canary" "s1"]) (sender := anNrf) (to := aConsumer), told := [(.serviceBecomesCanary, true), (.subscriberSupportsCanary, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def canaryServiceIsRemoved.watch : Watch canaryServiceIsRemoved where read := nrfMessages "service instance that becomes a canary"

/-- The names of authorization attributes in a notification: as members of the profile, or in the paths of the changes. -/
def authorizationAttributes (j : Json) : List String :=
  (namesIn j ++ (elementsAt j "profileChanges").flatMap fun c => match textAt c "path" with | some p => Http.pieces '/' p.toList [] | none => []).filter (startsWithText · "allowed")

/-- A notification on an NF instance has no authorization attributes of its profile, nor their changes, unless the subscriber asked for the complete profile and the NRF granted this. -/
abbrev authorizationAttributesAreNotShown : Rule (NrfSent "authorization attributes in a notification") where
  sources := [⟨"29.510", "5.2.2.6.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.notifyStatus] = true ∧ x.isNot .completeProfileGranted = true
  demands x := authorizationAttributes x.json = []
  respected := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_REGISTERED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfProfile\":{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\"}}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1]) (sender := anNrf) (to := aConsumer), told := [(.completeProfileGranted, false)] }
  broken := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_REGISTERED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfProfile\":{\"nfInstanceId\":\"4947a69a-f61b-4bc1-b9da-47c9c5d14b64\",\"nfType\":\"UDM\",\"nfStatus\":\"REGISTERED\",\"allowedNfTypes\":[\"AMF\"]}}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1]) (sender := anNrf) (to := aConsumer), told := [(.completeProfileGranted, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorizationAttributesAreNotShown.watch : Watch authorizationAttributesAreNotShown where read := nrfMessages "authorization attributes in a notification"

/-- When the subscription came through the NRF of the serving PLMN, or through an intermediate NRF, the NRF that holds it sends the notification to the consumer itself, and not through that NRF. -/
abbrev notificationIsDirect : Rule (NrfSent "way of a notification") where
  sources := [⟨"29.510", "5.2.2.6.3"⟩, ⟨"29.510", "5.2.2.6.4"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.asksFor [.notifyStatus] = true ∧ x.is .subscribedThroughAnotherNrf = true
  demands x := x.relays = none ∧ ∀ n ∈ x.sent.next, n.nfType ≠ "NRF"
  respected := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_DEREGISTERED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1]) (sender := anNrf) (to := aConsumer), told := [(.subscribedThroughAnotherNrf, true)] }
  broken := { sent := nrfAsk .notifyStatus "{\"event\":\"NF_DEREGISTERED\",\"nfInstanceUri\":\"https://nrf1.example.com/nnrf-nfm/v1/nf-instances/4947a69a-f61b-4bc1-b9da-47c9c5d14b64\"}" (facts := [.callback "Nnrf_NFManagement_NFStatusNotify" 1]) (sender := anNrf) (to := nrfTwo), told := [(.subscribedThroughAnotherNrf, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationIsDirect.watch : Watch notificationIsDirect where read := nrfMessages "way of a notification"

/-! ## Whether there is a notification -/

/-- Something forbids the notification: the subscription is over; the subscriber may not have access to the NF instance, which did not just change; only authorization attributes changed, without effect on this access; or the NF instance registers with a status that the subscriber does not know. -/
def isNoOccasion (x : NrfDecided .notifies) : Bool :=
  x.is .subscriptionExpired || (x.isNot .accessAuthorized && !x.is .stopsMatching) || (x.is .onlyAuthorizationChanged && !x.is .startsMatching && !x.is .stopsMatching) || (x.is .newlyRegistered && x.is .becomesCanary && x.isNot .subscriberSupportsCanary)
/-- Something happened that subscribers have to know, and nothing forbids to tell this one. -/
def isOccasion (x : NrfDecided .notifies) : Bool := !isNoOccasion x && [.newlyRegistered, .deregistered, .profileChanged, .statusChanged, .startsMatching, .stopsMatching, .serviceBecomesCanary].any x.is

/-- The NRF notifies its subscribers when an NF instance registers or deregisters, when the attributes that they monitor change, when its status changes, to SUSPENDED for a missing heart-beat too, and when it begins or ceases to match the condition of their subscription, or to be accessible to them because its authorization attributes changed. -/
abbrev changesAreNotified : Rule (NrfDecided .notifies) where
  sources := [⟨"29.510", "5.2.2.3.2"⟩, ⟨"29.510", "5.2.2.6.1"⟩, ⟨"29.510", "5.2.2.6.2"⟩, ⟨"29.510", "5.2.2.6.3"⟩, ⟨"29.510", "5.2.2.6.4"⟩, ⟨"29.510", "D"⟩, ⟨"29.510", "6.1.5.2.1"⟩, ⟨"23.527", "6.2.2"⟩, ⟨"23.527", "6.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ isOccasion x = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.statusChanged, true)], done := true }
  broken := { nfType := "NRF", told := [(.statusChanged, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changesAreNotified.watch : Watch changesAreNotified where read := nrfDecided .notifies

/-- All that forbids a notification at once. -/
def everythingAgainst : List (NrfCondition × Bool) := [(.subscriptionExpired, true), (.accessAuthorized, false), (.stopsMatching, false), (.startsMatching, false), (.onlyAuthorizationChanged, true), (.newlyRegistered, true), (.becomesCanary, true), (.subscriberSupportsCanary, false)]

/-- A subscription is invalid after its validity time: the NRF no longer notifies this subscriber. -/
abbrev expiredSubscriptionsAreNotServed : Rule (NrfDecided .notifies) where
  sources := [⟨"29.510", "5.2.2.5.2"⟩, ⟨"29.510", "5.2.2.5.6"⟩, ⟨"29.510", "5.3.2.4"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .subscriptionExpired = true
  demands x := x.done = false
  respected := { nfType := "NRF", told := everythingAgainst, done := false }
  broken := { nfType := "NRF", told := everythingAgainst, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiredSubscriptionsAreNotServed.watch : Watch expiredSubscriptionsAreNotServed where read := nrfDecided .notifies

/-- An NF instance that belongs to the NFs of a subscription, but whose authorization attributes do not allow access to the subscriber, causes no notification to it. The change by which the access ends is notified. -/
abbrev inaccessibleInstancesAreNotNotified : Rule (NrfDecided .notifies) where
  sources := [⟨"29.510", "5.2.2.5.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.isNot .accessAuthorized = true ∧ x.is .stopsMatching = false
  demands x := x.done = false
  respected := { nfType := "NRF", told := everythingAgainst, done := false }
  broken := { nfType := "NRF", told := everythingAgainst, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inaccessibleInstancesAreNotNotified.watch : Watch inaccessibleInstancesAreNotNotified where read := nrfDecided .notifies

/-- A change of authorization attributes that neither opens nor closes the access of the subscriber to the NF instance causes no notification. -/
abbrev otherAuthorizationChangesAreNotNotified : Rule (NrfDecided .notifies) where
  sources := [⟨"29.510", "5.2.2.6.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .onlyAuthorizationChanged = true ∧ x.isNot .startsMatching = true ∧ x.isNot .stopsMatching = true
  demands x := x.done = false
  respected := { nfType := "NRF", told := everythingAgainst, done := false }
  broken := { nfType := "NRF", told := everythingAgainst, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherAuthorizationChangesAreNotNotified.watch : Watch otherAuthorizationChangesAreNotNotified where read := nrfDecided .notifies

/-- The registration of an NF instance with the status CANARY_RELEASE is not notified to a subscriber that does not support the feature "Canary-Release". -/
abbrev canaryRegistrationIsNotNotified : Rule (NrfDecided .notifies) where
  sources := [⟨"29.510", "5.2.2.6.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .newlyRegistered = true ∧ x.is .becomesCanary = true ∧ x.isNot .subscriberSupportsCanary = true
  demands x := x.done = false
  respected := { nfType := "NRF", told := everythingAgainst, done := false }
  broken := { nfType := "NRF", told := everythingAgainst, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def canaryRegistrationIsNotNotified.watch : Watch canaryRegistrationIsNotNotified where read := nrfDecided .notifies

/-! ## What the consumer does with changes -/

/-- A consumer ignores a change of a service instance that it had not discovered, unless the change adds this service instance. -/
abbrev changesOfUnknownServicesAreIgnored : Rule (NrfDecided .appliesChange) where
  sources := [⟨"29.510", "5.2.2.6.2"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.about = "service instance" ∧ x.isNot .serviceDiscovered = true ∧ x.isNot .serviceAdded = true
  demands x := x.done = false
  respected := { nfType := "AMF", about := "service instance", told := [(.serviceDiscovered, false), (.serviceAdded, false)], done := false }
  broken := { nfType := "AMF", about := "service instance", told := [(.serviceDiscovered, false), (.serviceAdded, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changesOfUnknownServicesAreIgnored.watch : Watch changesOfUnknownServicesAreIgnored where read := nrfDecided .appliesChange

/-- A consumer applies the changes of the service instances that it had discovered, and those that add a service instance. -/
abbrev otherChangesAreApplied : Rule (NrfDecided .appliesChange) where
  sources := [⟨"29.510", "5.2.2.6.2"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.about = "service instance" ∧ (x.is .serviceDiscovered = true ∨ x.is .serviceAdded = true)
  demands x := x.done = true
  respected := { nfType := "AMF", about := "service instance", told := [(.serviceAdded, true)], done := true }
  broken := { nfType := "AMF", about := "service instance", told := [(.serviceAdded, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherChangesAreApplied.watch : Watch otherChangesAreApplied where read := nrfDecided .appliesChange

end FiveG.Nrf
