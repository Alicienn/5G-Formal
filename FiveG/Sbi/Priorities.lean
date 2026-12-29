import FiveG.Sbi.Decisions

/-! The priority of messages (29.500 6.8). -/
namespace FiveG.Sbi
open FiveG.Http (lower)

/-! ## 3gpp-Sbi-Message-Priority in messages -/

def withPriority (priority : String) : List (String × String) := if priority == "" then [] else [("3gpp-sbi-message-priority", priority)]
/-- A request, an answer to a request with this priority, and a message that a SEPP carries on. An empty text: without the header. -/
def asking (priority : String) (facts : List SbiFact := []) : SbiSent := { sender := anAmf, next := some aUdm, request := aGet (withPriority priority), asked := facts, facts := facts }
def replying (requested priority : String) (facts : List SbiFact := []) : SbiSent := { sender := aUdm, next := some anAmf, request := aGet (withPriority requested), response := some (aResponse 204 (withPriority priority)), facts := facts }
def carrying (received priority : String) (facts : List SbiFact := []) : SbiSent := { asking priority facts with sender := aSepp, carried := some (withPriority received) }

/-- The client that sends a request gives its priority in 3gpp-Sbi-Message-Priority: the one that it determined for it. -/
abbrev requestHasItsPriority : Rule (About "3gpp-sbi-message-priority") where
  sources := [⟨"29.500", "6.8.2"⟩, ⟨"29.500", "6.8.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sent.isRequest = true ∧ x.sent.originates = true
  demands x := x.value.isSome = true ∧ (x.known "message priority" ≠ [] → ∃ p ∈ x.known "message priority", x.value = some p)
  respected := { sent := asking "5" [.known "message priority" "5"] }
  broken := { sent := asking "" [.known "message priority" "5"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestHasItsPriority.watch : Watch requestHasItsPriority where read := about "3gpp-sbi-message-priority"

/-- When the response has to have another priority than the request, the server gives it in 3gpp-Sbi-Message-Priority. -/
abbrev otherPriorityIsInTheResponse : Rule (About "3gpp-sbi-message-priority") where
  sources := [⟨"29.500", "6.8.2"⟩, ⟨"29.500", "6.8.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sent.isRequest = false ∧ x.sent.originates = true ∧ x.is .responseNeedsOtherPriority = true
  demands x := x.value.isSome = true ∧ x.value ≠ x.asked
  respected := { sent := replying "5" "3" [.holds .responseNeedsOtherPriority true] }
  broken := { sent := replying "5" "" [.holds .responseNeedsOtherPriority true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherPriorityIsInTheResponse.watch : Watch otherPriorityIsInTheResponse where read := about "3gpp-sbi-message-priority"

/-- A proxy forwards requests and responses without removing 3gpp-Sbi-Message-Priority and without changing its value, except in exceptional circumstances. -/
abbrev relaysKeepThePriority : Rule (About "3gpp-sbi-message-priority") where
  sources := [⟨"29.500", "6.8.7"⟩]
  strength := .should
  actors := ["SCP", "SEPP", "HTTP proxy"]
  applies x := x.kind ≠ .nf ∧ x.received.isSome = true ∧ ¬ x.is .exceptionalCircumstances = true
  demands x := x.value = x.received
  respected := { sent := carrying "5" "5" }
  broken := { sent := carrying "5" "6" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaysKeepThePriority.watch : Watch relaysKeepThePriority where read := about "3gpp-sbi-message-priority"

/-- In exceptional circumstances, a proxy may change the value of 3gpp-Sbi-Message-Priority when it relays a request or a response, such as a SEPP for the priority that a roaming partner set. -/
abbrev relaysMayChangeThePriority : Rule (About "3gpp-sbi-message-priority") where
  sources := [⟨"29.500", "6.8.7"⟩]
  strength := .may
  actors := ["SCP", "SEPP", "HTTP proxy"]
  applies x := x.kind ≠ .nf ∧ x.received.isSome = true ∧ x.is .exceptionalCircumstances = true
  demands x := x.value.isSome = true ∧ x.value ≠ x.received
  respected := { sent := carrying "5" "20" [.holds .exceptionalCircumstances true] }
  broken := { sent := carrying "5" "5" [.holds .exceptionalCircumstances true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaysMayChangeThePriority.watch : Watch relaysMayChangeThePriority where read := about "3gpp-sbi-message-priority"

/-! ## The priority with which a message is treated -/

/-- A node treats a request, or the response to it (`ofResponse`), with the priority `taken`. `inRequest`, `inResponse`: the values of 3gpp-Sbi-Message-Priority in them.
From: 29.500 6.8.2, 29.500 6.8.4, 29.500 6.8.5 -/
structure PriorityTaken where
  ofResponse : Bool
  inRequest : Option Nat
  inResponse : Option Nat
  taken : Nat
deriving DecidableEq
def priorityIn (headers : List (String × String)) : Option Nat := (headerIn headers "3gpp-sbi-message-priority").bind fun v => decimalNumber v.toList
def prioritiesTaken (s : SbiStep) (a : SbiAct) : List PriorityTaken := match a with
  | .takesPriority e r p => match s.exchange? e with | some x => if r && x.response.isNone then [] else [⟨r, priorityIn x.request.headers, x.response.bind (priorityIn ·.headers), p⟩] | none => []
  | _ => []

/-- A message has the priority that its 3gpp-Sbi-Message-Priority gives. Without this header, a request has the default priority 24, and a response has the priority of its request. -/
abbrev priorityIsThatOfTheHeader : Rule PriorityTaken where
  sources := [⟨"29.500", "6.8.2"⟩, ⟨"29.500", "6.8.4"⟩, ⟨"29.500", "6.8.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP", "HTTP proxy"]
  applies _ := True
  demands x := x.taken = if x.ofResponse then x.inResponse.getD (x.inRequest.getD 24) else x.inRequest.getD 24
  respected := ⟨true, some 5, none, 5⟩
  broken := ⟨false, none, none, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityIsThatOfTheHeader.watch : Watch priorityIsThatOfTheHeader where read := inActs prioritiesTaken

/-! ## How priorities are defined -/

/-- Two classes of messages, and the priorities that they are given. `ranked`: the messages of priority services and of emergency calls are ranked by their own priority, which the application knows.
From: 29.500 6.8.4 -/
structure PrioritiesAssigned where
  first : SbiMessageClass
  p : Nat
  second : SbiMessageClass
  q : Nat
  ranked : Bool := false
deriving DecidableEq
def prioritiesAssigned (_ : SbiStep) (a : SbiAct) : List PrioritiesAssigned := match a with | .assignsPriorities a p b q r => [⟨a, p, b, q, r⟩] | _ => []
/-- The first class should have a higher priority than the second one. -/
def shouldComeBefore : List (SbiMessageClass × SbiMessageClass) := [
  (.priorityService, .emergencyCall), (.priorityService, .restOfMessages), (.emergencyCall, .restOfMessages), (.laterInProcedure, .earlierInProcedure),
  (.updatesOrEndsSession, .establishesSession), (.mandatoryProcedure, .optionalOrDelayTolerant)]
def isOfAService (c : SbiMessageClass) : Bool := c == .priorityService || c == .emergencyCall

/-- Messages have a higher priority, which is a lower value, in this order: MPS and MCX before emergency calls, and these before the rest, unless the messages of these services are ranked by their own priority; later requests and responses of a procedure before earlier ones; requests that update or end a session before those that establish one; mandatory procedures before optional ones and delay tolerant services (`shouldComeBefore`). -/
abbrev classesHaveTheirOrder : Rule PrioritiesAssigned where
  sources := [⟨"29.500", "6.8.4"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "operator"]
  applies x := (x.first, x.second) ∈ shouldComeBefore ∧ ¬ (x.ranked = true ∧ isOfAService x.first = true ∧ isOfAService x.second = true)
  demands x := x.p < x.q
  respected := ⟨.priorityService, 2, .emergencyCall, 3, false⟩
  broken := ⟨.updatesOrEndsSession, 20, .establishesSession, 10, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def classesHaveTheirOrder.watch : Watch classesHaveTheirOrder where read := inActs prioritiesAssigned

/-- Requests that result in deregistering the user if they fail have a higher priority, which is a lower value, than the requests of a user who is not registered. -/
abbrev requestsThatDeregisterComeBefore : Rule PrioritiesAssigned where
  sources := [⟨"29.500", "6.8.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "operator"]
  applies x := x.first = .failureDeregistersUser ∧ x.second = .ofNonRegisteredUser
  demands x := x.p < x.q
  respected := ⟨.failureDeregistersUser, 10, .ofNonRegisteredUser, 20, false⟩
  broken := ⟨.failureDeregistersUser, 20, .ofNonRegisteredUser, 20, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsThatDeregisterComeBefore.watch : Watch requestsThatDeregisterComeBefore where read := inActs prioritiesAssigned

/-! ## Decisions -/

/-- The message priority mechanism does not use the stream priority mechanism. -/
abbrev streamPriorityIsNotTheMechanism : Rule (Decided .usesStreamPriorityMechanism) where
  sources := [⟨"29.500", "6.8.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP", "HTTP proxy"]
  applies x := x.is .usesMessagePriority = true
  demands x := x.done = false
  respected := { circumstances := [(.usesMessagePriority, true)], done := false }
  broken := { circumstances := [(.usesMessagePriority, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def streamPriorityIsNotTheMechanism.watch : Watch streamPriorityIsNotTheMechanism where read := decided .usesStreamPriorityMechanism

/-- Clients, proxies and servers use the value of 3gpp-Sbi-Message-Priority when they set or evaluate the priority of a message. -/
abbrev headerDecidesThePriority : Rule (Decided .usesHeaderForPriority) where
  sources := [⟨"29.500", "6.8.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP", "HTTP proxy"]
  applies x := x.is .usesMessagePriority = true
  demands x := x.done = true
  respected := { circumstances := [(.usesMessagePriority, true)], done := true }
  broken := { circumstances := [(.usesMessagePriority, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerDecidesThePriority.watch : Watch headerDecidesThePriority where read := decided .usesHeaderForPriority

/-- Headers and frames with stream priority information are not rejected, but processed as if they had none. -/
abbrev streamPriorityIsIgnored : Rule (Decided .processesAsWithoutStreamPriority) where
  sources := [⟨"29.500", "6.8.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .streamPriorityReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.streamPriorityReceived, true)], done := true }
  broken := { circumstances := [(.streamPriorityReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def streamPriorityIsIgnored.watch : Watch streamPriorityIsIgnored where read := decided .processesAsWithoutStreamPriority

/-- The priorities of all messages on all service based interfaces of an HTTP/2 administrative domain are defined in a consistent and coordinated way, taking the default priority into account. -/
abbrev prioritiesAreCoordinated : Rule (Decided .definesThemConsistently) where
  sources := [⟨"29.500", "6.8.4"⟩]
  strength := .must
  actors := ["operator"]
  applies x := x.is .definesPriorities = true
  demands x := x.done = true
  respected := { circumstances := [(.definesPriorities, true)], done := true }
  broken := { circumstances := [(.definesPriorities, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prioritiesAreCoordinated.watch : Watch prioritiesAreCoordinated where read := decided .definesThemConsistently

/-- To prevent the starving of messages of lower priority, those of higher priority may be kept a relatively small part of the messages in normal conditions. -/
abbrev highPrioritiesMayBeKeptRare : Rule (Decided .keepsHighPrioritiesRare) where
  sources := [⟨"29.500", "6.8.4"⟩]
  strength := .may
  actors := ["operator"]
  applies x := x.is .definesPriorities = true
  demands x := x.done = true
  respected := { circumstances := [(.definesPriorities, true)], done := true }
  broken := { circumstances := [(.definesPriorities, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def highPrioritiesMayBeKeptRare.watch : Watch highPrioritiesMayBeKeptRare where read := decided .keepsHighPrioritiesRare

/-- For Multimedia Priority Service, Mission Critical Service and emergency calls, the same priority values are defined in the same order on all service based interfaces for the same service. -/
abbrev valuesAreTheSameEverywhere : Rule (Decided .usesSameValuesOnAllSbis) where
  sources := [⟨"29.500", "6.8.4"⟩]
  strength := .must
  actors := ["operator"]
  applies x := x.is .definesPriorities = true ∧ (x.is .mpsOrMcx = true ∨ x.is .emergencyService = true)
  demands x := x.done = true
  respected := { circumstances := [(.definesPriorities, true), (.mpsOrMcx, true)], done := true }
  broken := { circumstances := [(.definesPriorities, true), (.mpsOrMcx, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def valuesAreTheSameEverywhere.watch : Watch valuesAreTheSameEverywhere where read := decided .usesSameValuesOnAllSbis

/-- The Multimedia Priority Service and the Mission Critical Service require the blocking of services of lower priority. -/
abbrev priorityServicesBlockOthers : Rule (Decided .blocksLowerPriorities) where
  sources := [⟨"29.500", "6.8.4"⟩]
  strength := .must
  actors := ["operator"]
  applies x := x.is .definesPriorities = true ∧ x.is .mpsOrMcx = true
  demands x := x.done = true
  respected := { circumstances := [(.definesPriorities, true), (.mpsOrMcx, true)], done := true }
  broken := { circumstances := [(.definesPriorities, true), (.mpsOrMcx, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityServicesBlockOthers.watch : Watch priorityServicesBlockOthers where read := decided .blocksLowerPriorities

/-- A network entity that received an RRC establishment cause of a priority service, or determined that the UE has a priority subscription, selects a priority value appropriate for this service in requests and responses. -/
abbrev priorityServiceHasItsValue : Rule (Decided .selectsValueOfPriorityService) where
  sources := [⟨"29.500", "6.8.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .priorityEstablishmentCause = true ∨ x.is .prioritySubscription = true
  demands x := x.done = true
  respected := { circumstances := [(.priorityEstablishmentCause, true)], done := true }
  broken := { circumstances := [(.priorityEstablishmentCause, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityServiceHasItsValue.watch : Watch priorityServiceHasItsValue where read := decided .selectsValueOfPriorityService

/-- Messages of MPS, MCX and emergency calls may be ranked by their own priority when the application that sends them knows it, based on regulation and the policy of the operator. -/
abbrev priorityMessagesMayBeRanked : Rule (Decided .ranksByOwnPriority) where
  sources := [⟨"29.500", "6.8.4"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := (x.is .mpsOrMcx = true ∨ x.is .emergencyService = true) ∧ x.is .ownPriorityKnown = true ∧ x.is .regulationOrPolicyProtectsIt = true
  demands x := x.done = true
  respected := { circumstances := [(.mpsOrMcx, true), (.ownPriorityKnown, true), (.regulationOrPolicyProtectsIt, true)], done := true }
  broken := { circumstances := [(.mpsOrMcx, true), (.ownPriorityKnown, true), (.regulationOrPolicyProtectsIt, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityMessagesMayBeRanked.watch : Watch priorityMessagesMayBeRanked where read := decided .ranksByOwnPriority

/-- The client prioritises its requests by the priority level that they require. -/
abbrev requestsArePrioritised : Rule (Decided .prioritisesRequests) where
  sources := [⟨"29.500", "6.8.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .sendsRequests = true
  demands x := x.done = true
  respected := { circumstances := [(.sendsRequests, true)], done := true }
  broken := { circumstances := [(.sendsRequests, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsArePrioritised.watch : Watch requestsArePrioritised where read := decided .prioritisesRequests

/-- A client that also uses stream priority maps the value of the header to a Weight and includes it in the HEADERS of the request. -/
abbrev weightFollowsTheHeader : Rule (Decided .mapsValueToWeight) where
  sources := [⟨"29.500", "6.8.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .sendsRequests = true ∧ x.is .usesStreamPriority = true
  demands x := x.done = true
  respected := { circumstances := [(.sendsRequests, true), (.usesStreamPriority, true)], done := true }
  broken := { circumstances := [(.sendsRequests, true), (.usesStreamPriority, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def weightFollowsTheHeader.watch : Watch weightFollowsTheHeader where read := decided .mapsValueToWeight

/-- The client prioritises a received response by its priority level, which determines the order in which responses are handled and the resources applied to them. -/
abbrev responsesArePrioritised : Rule (Decided .handlesResponseByPriority) where
  sources := [⟨"29.500", "6.8.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .responseReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.responseReceived, true)], done := true }
  broken := { circumstances := [(.responseReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responsesArePrioritised.watch : Watch responsesArePrioritised where read := decided .handlesResponseByPriority

/-- The server uses 3gpp-Sbi-Message-Priority to determine how to handle a request: in which order, and with which resources. -/
abbrev requestsAreHandledByPriority : Rule (Decided .handlesRequestByPriority) where
  sources := [⟨"29.500", "6.8.6"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .requestReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.requestReceived, true)], done := true }
  broken := { circumstances := [(.requestReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsAreHandledByPriority.watch : Watch requestsAreHandledByPriority where read := decided .handlesRequestByPriority

/-- Servers and proxies use the priority value of the message when they decide what to throttle because of overload. -/
abbrev throttlingFollowsTheHeader : Rule (Decided .throttlesByMessagePriority) where
  sources := [⟨"29.500", "6.8.6"⟩, ⟨"29.500", "6.8.7"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP", "HTTP proxy"]
  applies x := x.is .throttlesForOverload = true
  demands x := x.done = true
  respected := { circumstances := [(.throttlesForOverload, true)], done := true }
  broken := { circumstances := [(.throttlesForOverload, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def throttlingFollowsTheHeader.watch : Watch throttlingFollowsTheHeader where read := decided .throttlesByMessagePriority

/-- Servers do not use stream priority information when they decide what to throttle because of overload. -/
abbrev throttlingIgnoresStreams : Rule (Decided .throttlesByStreamPriority) where
  sources := [⟨"29.500", "6.8.6"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .actsAsServer = true ∧ x.is .throttlesForOverload = true
  demands x := x.done = false
  respected := { circumstances := [(.actsAsServer, true), (.throttlesForOverload, true)], done := false }
  broken := { circumstances := [(.actsAsServer, true), (.throttlesForOverload, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def throttlingIgnoresStreams.watch : Watch throttlingIgnoresStreams where read := decided .throttlesByStreamPriority

/-- A server does not set the stream priority, in a HEADERS or in a PRIORITY frame. -/
abbrev serverSetsNoStreamPriority : Rule (Decided .setsStreamPriority) where
  sources := [⟨"29.500", "6.8.6"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .actsAsServer = true
  demands x := x.done = false
  respected := { circumstances := [(.actsAsServer, true)], done := false }
  broken := { circumstances := [(.actsAsServer, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serverSetsNoStreamPriority.watch : Watch serverSetsNoStreamPriority where read := decided .setsStreamPriority

/-- A proxy may use the priority of a request to select its route. -/
abbrev priorityMayChooseTheRoute : Rule (Decided .selectsRouteByPriority) where
  sources := [⟨"29.500", "6.8.1"⟩, ⟨"29.500", "6.8.7"⟩]
  strength := .may
  actors := ["SCP", "SEPP", "HTTP proxy"]
  applies x := x.kind ≠ .nf ∧ x.is .relaysRequest = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.relaysRequest, true)], done := true }
  broken := { kind := .scp, circumstances := [(.relaysRequest, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityMayChooseTheRoute.watch : Watch priorityMayChooseTheRoute where read := decided .selectsRouteByPriority

/-- The selection of routes by priority is only for requests. -/
abbrev responsesHaveNoChoiceOfRoute : Rule (Decided .selectsRouteByPriority) where
  sources := [⟨"29.500", "6.8.7"⟩]
  strength := .must
  actors := ["SCP", "SEPP", "HTTP proxy"]
  applies x := x.kind ≠ .nf ∧ x.is .relaysResponse = true ∧ ¬ x.is .relaysRequest = true
  demands x := x.done = false
  respected := { kind := .scp, circumstances := [(.relaysResponse, true)], done := false }
  broken := { kind := .scp, circumstances := [(.relaysResponse, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responsesHaveNoChoiceOfRoute.watch : Watch responsesHaveNoChoiceOfRoute where read := decided .selectsRouteByPriority

/-- A proxy may use the priority of requests and responses to order the messages that it relays. -/
abbrev priorityMayOrderTheRelay : Rule (Decided .ordersRelayedMessages) where
  sources := [⟨"29.500", "6.8.7"⟩]
  strength := .may
  actors := ["SCP", "SEPP", "HTTP proxy"]
  applies x := x.kind ≠ .nf ∧ (x.is .relaysRequest = true ∨ x.is .relaysResponse = true)
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.relaysResponse, true)], done := true }
  broken := { kind := .scp, circumstances := [(.relaysResponse, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityMayOrderTheRelay.watch : Watch priorityMayOrderTheRelay where read := decided .ordersRelayedMessages

/-- A client, proxy or server may prioritise traffic at IP level by marking its messages with a DSCP. -/
abbrev trafficMayBeMarked : Rule (Decided .marksMessages) where
  sources := [⟨"29.500", "6.8.8"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP", "HTTP proxy"]
  applies x := x.is .usesMessagePriority = true
  demands x := x.done = true
  respected := { circumstances := [(.usesMessagePriority, true)], done := true }
  broken := { circumstances := [(.usesMessagePriority, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficMayBeMarked.watch : Watch trafficMayBeMarked where read := decided .marksMessages

/-- With DSCP marking, there is one connection between two HTTP/2 end points for each DSCP value. -/
abbrev eachDscpHasItsConnection : Rule (Decided .hasConnectionPerDscp) where
  sources := [⟨"29.500", "6.8.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP", "HTTP proxy"]
  applies x := x.is .marksWithDscp = true
  demands x := x.done = true
  respected := { circumstances := [(.marksWithDscp, true)], done := true }
  broken := { circumstances := [(.marksWithDscp, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachDscpHasItsConnection.watch : Watch eachDscpHasItsConnection where read := decided .hasConnectionPerDscp

/-- All messages sent on one connection have the same traffic class and DSCP marking. -/
abbrev connectionHasOneDscp : Rule (Decided .keepsOneDscpOnConnection) where
  sources := [⟨"29.500", "6.8.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP", "HTTP proxy"]
  applies x := x.is .marksWithDscp = true
  demands x := x.done = true
  respected := { circumstances := [(.marksWithDscp, true)], done := true }
  broken := { circumstances := [(.marksWithDscp, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectionHasOneDscp.watch : Watch connectionHasOneDscp where read := decided .keepsOneDscpOnConnection

/-- 3gpp-Sbi-Message-Priority is considered in the choice of the connection on which a message is sent. -/
abbrev priorityChoosesTheConnection : Rule (Decided .choosesConnectionByPriority) where
  sources := [⟨"29.500", "6.8.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP", "HTTP proxy"]
  applies x := x.is .marksWithDscp = true
  demands x := x.done = true
  respected := { circumstances := [(.marksWithDscp, true)], done := true }
  broken := { circumstances := [(.marksWithDscp, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityChoosesTheConnection.watch : Watch priorityChoosesTheConnection where read := decided .choosesConnectionByPriority

end FiveG.Sbi
