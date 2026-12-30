import FiveG.Sbi.IndirectPlmns

/-! How bindings between consumers and resources are given and used (29.500 6.12), client-side throttling (annex A) and the types of callbacks (annex B). -/
namespace FiveG.Sbi

/-! ## Binding Indications in messages -/

/-- The Binding Indications of a message; its Routing Binding Indications. -/
def givenBindings (x : SbiSent) : List (List Parameter) := bindingsIn x.headers "3gpp-sbi-binding"
def routingBindings (x : SbiSent) : List (List Parameter) := bindingsIn x.headers "3gpp-sbi-routing-binding"
/-- The parameters that a Routing Binding Indication takes from a Binding Indication. -/
def forRouting (l : List Parameter) : List Parameter := l.filter fun p => ["bl", "nfinst", "nfset", "nfservinst", "nfserviceset", "backupamfinst", "backupnf"].contains p.1
/-- The scopes of a Binding Indication. Without the parameter, it is for notification and callback requests. -/
def bindingScopes (l : List Parameter) : List String := if has l "scope" then valuesOf l "scope" else ["callback"]

/-- The parameters of a Binding Indication beside its scope. -/
def besideScope (l : List Parameter) : List Parameter := l.filter fun p => p.1 != "scope"

/-- A Binding Indication and a Routing Binding Indication have the binding level, for an NF instance, an NF set, an NF service instance or an NF service set, and the identity of one or more binding entities. -/
abbrev bindingHasLevelAndEntity : Rule BindingSent where
  sources := [⟨"29.500", "6.12.1"⟩, ⟨"29.500", "6.12.2"⟩, ⟨"29.500", "6.12.3"⟩, ⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies _ := True
  demands x := x.level ∈ ["nf-instance", "nf-set", "nfservice-instance", "nfservice-set"] ∧ ∃ n ∈ ["nfservinst", "nfserviceset", "nfinst", "nfset"], x.gives n = true
  respected := { parameters := parsed "bl=nf-set; nfset=set1.amfset" }
  broken := { parameters := parsed "nfset=set1.amfset" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindingHasLevelAndEntity.watch : Watch bindingHasLevelAndEntity where read := inMessages bindingsSent

/-- The discovery headers that every SCP supports: those that identify a target set, the additional ones, and the target NF instance ID. -/
def scpFactors : List String := (["target-nf-set-id", "target-nf-service-set-id", "amf-region-id", "amf-set-id", "target-nf-type", "service-names", "snssais", "target-plmn-list", "requester-plmn-list", "target-nf-instance-id"]).map ("3gpp-sbi-discovery-" ++ ·)
/-- An SCP supports at least the discovery headers with which it selects an instance of the target set without delegated discovery, and reselects another one (`scpFactors`). -/
abbrev scpSupportsTheFactors : Rule CapabilityTold where
  sources := [⟨"29.500", "6.10.5.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.node = .scp ∧ ∃ h ∈ x.capability.header?, h.2 = true ∧ h.1 ∈ scpFactors
  demands x := x.has = true
  respected := ⟨.scp, .processesHeader "3gpp-sbi-discovery-snssais" true, true⟩
  broken := ⟨.scp, .processesHeader "3gpp-sbi-discovery-target-nf-set-id" true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpSupportsTheFactors.watch : Watch scpSupportsTheFactors where read := mandatoryHeadersAreProcessed.watch.read

/-- The message is of one of the cases in which a binding may be established or updated:
a service response that creates or modifies a resource; a service request whose sender can also be a producer for the receiver later; a service request that creates or modifies a subscription, or the response to a notification; a service response that creates or updates a subscription, or a notification request; a service request that creates another callback resource, or the response to a callback request; a callback request that updates the binding of the resource context.
A notification request whose updated binding indications are restricted is not one. -/
def mayEstablishBinding (x : SbiSent) : Bool :=
  x.from_ .nf && x.originates && !x.holds .onlyOneInstanceCanServe && !(x.isCallbackRequest && x.holds .notificationBindingRestricted) &&
  (x.isServiceResponse && (x.holds .changesResourceInResponse || x.holds .answersSubscription) || x.isServiceRequest && (x.holds .consumerCanAlsoProduce || x.holds .givesSubscription || x.holds .givesCallbackResource) ||
   !x.isRequest && !x.isServiceResponse && (x.holds .givesSubscription || x.holds .givesCallbackResource) || x.isCallbackRequest && (x.holds .answersSubscription || x.holds .callbackUpdatesBinding))

/-- The NF types of the consumers and producers between which a request may have a Binding Indication for other services: an AMF or an SMF, as V-SMF or I-SMF, to an SMF; an AMF to a PCF, an SMSF, an I-SMF or a V-SMF; an SMF to a NEF. -/
def otherServicePairs : List (String × String) := [("AMF", "SMF"), ("SMF", "SMF"), ("AMF", "PCF"), ("AMF", "SMSF"), ("SMF", "NEF")]

def smf : SbiNode := { nfType := "SMF", instanceId := instanceB, fqdn := "smf1.example.com", network := "123-45" }
def setBinding (more : String := "") : List (String × String) := [("3gpp-sbi-binding", "bl=nf-set; nfset=set1.amfset" ++ more)]
/-- A service request of an AMF to an SMF. -/
def bindingAsked (headers : List (String × String)) (facts : List SbiFact) : SbiSent := { sender := anAmf, next := some smf, request := aPost headers, asked := facts, facts := facts }
/-- The response of an SMF to it. -/
def bindingAnswered (headers : List (String × String)) (facts : List SbiFact) : SbiSent := { sender := smf, next := some anAmf, request := aPost, response := some (aResponse 201 headers "{}"), facts := facts }

/-! ## Another entity than the preferred one -/

/-- An NF takes another instance than the preferred one of a binding. `signalled`: the names of the parameters signalled. `available`: the choices for which an instance is available. `chosen`: the one that it takes.
From: 29.500 6.12.1 -/
structure FallbackTaken where
  signalled : List String
  available : List SbiFallback
  chosen : SbiFallback
deriving DecidableEq
/-- The parameters that have to be signalled for each choice. The order of the choices is that of the text, the first one having the highest priority. -/
def fallbackOrder : List (SbiFallback × List String) := [
  (.backupInstance, ["backupnf"]), (.sameServiceSet, ["nfserviceset"]), (.sameInstance, ["nfinst"]), (.serviceSetOfBackupAmf, ["nfserviceset", "backupamfinst"]), (.backupAmf, ["backupamfinst"]),
  (.serviceSetInTheSet, ["nfserviceset", "nfset"]), (.otherInstanceOfTheSet, ["nfset"])]
/-- The choices that are signalled and available, in order. -/
def FallbackTaken.candidates (x : FallbackTaken) : List SbiFallback := (fallbackOrder.filter fun f => f.2.all x.signalled.contains && x.available.contains f.1).map (·.1)

/-- If the binding entity of the binding level cannot be selected, the request goes to an NF service instance of another entity signalled, in this order of priority: the backup NF or service instance; the same NF service set; the same NF instance; an equivalent NF service set of the backup AMF; the backup AMF; an equivalent NF service set in another NF instance of the NF set; another NF instance of the NF set. -/
abbrev fallbackFollowsTheOrder : Rule FallbackTaken where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.candidates ≠ []
  demands x := x.candidates.head? = some x.chosen
  respected := ⟨["bl", "nfinst", "nfset"], [.otherInstanceOfTheSet, .sameInstance, .sameServiceSet], .sameInstance⟩
  broken := ⟨["bl", "nfinst", "nfset"], [.otherInstanceOfTheSet, .sameInstance], .otherInstanceOfTheSet⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackFollowsTheOrder.watch : Watch fallbackFollowsTheOrder where read := inActs fun _ a => match a with | .fallsBack g l c => [⟨g, l, c⟩] | _ => []

/-! ## Client-side adaptive throttling (annex A) -/

/-- What an NF service consumer counts in a time window, and what it does then. `k`: the parameter K, in hundredths. `requests`: the requests that it had to handle. `answers`: the status codes of the responses received. `accepts`: how many it counted as accepted. `perThousand`: the probability with which it then rejects a request locally, in thousandths.
From: 29.500 A
Also: adaptive throttling -/
structure ThrottlingWindow where
  k : Nat
  requests : Nat
  answers : List Nat
  accepts : Nat
  perThousand : Nat
deriving DecidableEq
/-- The accepted requests are fewer than K allows: K times them is less than all the requests. -/
def ThrottlingWindow.tooFew (x : ThrottlingWindow) : Bool := x.k * x.accepts < 100 * x.requests
def throttlingWindows : List Event → List (Nat × ThrottlingWindow) := inActs fun _ a => match a with | .throttles k r l n p => [⟨k, r, l, n, p⟩] | _ => []

/-- Accepts counts the requests for which a response was received with another status code than 503. -/
abbrev acceptsAreCounted : Rule ThrottlingWindow where
  sources := [⟨"29.500", "A"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies _ := True
  demands x := x.accepts = (x.answers.filter (· != 503)).length
  respected := ⟨150, 5, [200, 201, 503, 404, 503], 3, 84⟩
  broken := ⟨150, 5, [200, 201, 503, 404, 503], 5, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptsAreCounted.watch : Watch acceptsAreCounted where read := throttlingWindows

/-- When the part of the requests that are accepted falls below the point given by K, the client starts to reject some requests locally, and does not send them to the server. Above this point it takes no throttling action. -/
abbrev throttlingStartsAtItsPoint : Rule ThrottlingWindow where
  sources := [⟨"29.500", "A"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies _ := True
  demands x := 0 < x.perThousand ↔ x.tooFew = true
  respected := ⟨150, 5, [200, 201, 503, 404, 503], 3, 84⟩
  broken := ⟨150, 5, [200, 503, 503, 404, 503], 2, 0⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def throttlingStartsAtItsPoint.watch : Watch throttlingStartsAtItsPoint where read := throttlingWindows

/-- The probability of the local rejection may be max(0, (requests - K × accepts) / (requests + 1)), here in thousandths, rounded up. -/
abbrev rejectionMayFollowTheFormula : Rule ThrottlingWindow where
  sources := [⟨"29.500", "A"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies _ := True
  demands x := x.perThousand = ((100 * x.requests - x.k * x.accepts) * 10 + x.requests) / (x.requests + 1)
  respected := ⟨150, 5, [200, 201, 503, 404, 503], 3, 84⟩
  broken := ⟨150, 5, [200, 201, 503, 404, 503], 3, 400⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectionMayFollowTheFormula.watch : Watch rejectionMayFollowTheFormula where read := throttlingWindows

/-! ## The types of callbacks (annex B) -/

/-- Table B-1: the clauses that define each procedure, and its value in 3gpp-Sbi-Callback. -/
def callbackTable : List (String × String) := [
  ("29.502 5.2.2.8.3", "Nsmf_PDUSession_Update"), ("29.502 5.2.2.10", "Nsmf_PDUSession_StatusNotify"), ("29.503 6.1.5.2", "Nudm_SDM_Notification"), ("29.503 6.2.5.2", "Nudm_UECM_DeregistrationNotification"),
  ("29.503 6.2.5.3", "Nudm_UECM_PCSCFRestorationNotification"), ("29.510 6.1.5.2", "Nnrf_NFManagement_NFStatusNotify"), ("29.518 6.2.5.2", "Namf_EventExposure_Notify"),
  ("29.525 4.2.4", "Npcf_UEPolicyControl_UpdateNotify"), ("29.525 5.5.2", "Npcf_UEPolicyControl_UpdateNotify"), ("29.525 5.5.3", "Npcf_UEPolicyControl_UpdateNotify"),
  ("29.531 6.2.5.2", "Nnssf_NSSAIAvailability_Notification"), ("29.518 6.1.5.2", "Namf_Communication_AMFStatusChangeNotify"), ("29.515 6.1.4.2", "Ngmlc_Location_EventNotify"), ("32.291 6.1.5.2", "Nchf_ConvergedCharging_Notify"),
  ("29.526 6.1.5.2", "Nnssaaf_NSSAA_ReAuthentication"), ("29.526 6.1.5.3", "Nnssaaf_NSSAA_Revocation"), ("29.555 6.1.5.2", "N5g-ddnmf_Discovery_MonitorUpdateResult"), ("29.555 6.1.5.3", "N5g-ddnmf_Discovery_MatchInformation")]
/-- The values that the table gives for the procedure of this message. -/
def listedCallbacks (x : SbiSent) : List String := (callbackTable.filter fun r => (x.knows "clause of the callback").contains r.1).map (·.2)
/-- The type of the callback in the header, without its parameters. -/
def callbackType (x : SbiSent) : Option String := (x.parameters "3gpp-sbi-callback").head?.map (·.1)
def calling (value : String) (facts : List SbiFact) : SbiSent := callingBack [("3gpp-sbi-callback", value)] facts

/-! ## Rules on messages -/

/-- An NF may give a Binding Indication, new or updated, in each of the cases of 6.12.1 in which a binding may be established or updated (`mayEstablishBinding`). -/
abbrev bindingMayBeGiven : Rule (About "Binding Indication") where
  sources := [⟨"29.500", "6.12.1"⟩, ⟨"29.500", "6.12.2"⟩, ⟨"29.500", "6.12.4"⟩, ⟨"29.500", "6.12.5"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := mayEstablishBinding x.sent = true
  demands x := givenBindings x.sent ≠ []
  respected := { sent := bindingAnswered (setBinding) [.holds .changesResourceInResponse true] }
  broken := { sent := bindingAnswered [] [.holds .changesResourceInResponse true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindingMayBeGiven.watch : Watch bindingMayBeGiven where read := about "Binding Indication"

/-- An AMF, V-SMF or I-SMF in a request to an SMF, an AMF in a request to a PCF, an SMSF, an I-SMF or a V-SMF, and an SMF in a request to a NEF may give a Binding Indication with the scope "other-service" (`otherServicePairs`). -/
abbrev otherServiceBindingMayBeGiven : Rule (About "Binding Indication for other services") where
  sources := [⟨"29.500", "6.12.3"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.sent.isServiceRequest = true ∧ x.kind = .nf ∧ x.is .consumerCanAlsoProduce = true ∧ ∃ t ∈ x.known "NF type of the producer", (x.nfType, t) ∈ otherServicePairs
  demands x := ∃ b ∈ givenBindings x.sent, "other-service" ∈ valuesOf b "scope"
  respected := { sent := bindingAsked (setBinding "; scope=other-service") [.holds .consumerCanAlsoProduce true, .known "NF type of the producer" "SMF"] }
  broken := { sent := bindingAsked [] [.holds .consumerCanAlsoProduce true, .known "NF type of the producer" "SMF"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherServiceBindingMayBeGiven.watch : Watch otherServiceBindingMayBeGiven where read := about "Binding Indication for other services"

/-- A Binding Indication of a consumer may name the services for which it applies, or the service that will handle the notification; for notifications it may also have the prefix of the callback URI. -/
abbrev servicesMayBeNamed : Rule (About "services of a Binding Indication") where
  sources := [⟨"29.500", "6.12.3"⟩, ⟨"29.500", "6.12.4"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.sent.isCallbackRequest = false ∧ ∃ b ∈ givenBindings x.sent, has b "scope" = true ∨ x.is .bindingForNotifications = true
  demands x := ∃ b ∈ givenBindings x.sent, has b "servname" = true ∨ has b "callback-uri-prefix" = true
  respected := { sent := bindingAsked (setBinding "; scope=other-service; servname=namf-evts") [] }
  broken := { sent := bindingAsked (setBinding "; scope=other-service") [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servicesMayBeNamed.watch : Watch servicesMayBeNamed where read := about "services of a Binding Indication"

/-- The scope of a Binding Indication is "other-service" for other services, "subscription-events" for the notifications of a change of the subscription, and "callback", or absent, for notification and callback requests. -/
abbrev scopeTellsTheUse : Rule (About "scope of a Binding Indication") where
  sources := [⟨"29.500", "6.12.3"⟩, ⟨"29.500", "6.12.4"⟩, ⟨"29.500", "6.12.5"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := givenBindings x.sent ≠ [] ∧ (x.is .bindingForOtherServices = true ∨ x.is .bindingForSubscriptionChanges = true ∨ x.is .bindingForNotifications = true)
  demands x := (x.is .bindingForOtherServices = true → ∃ b ∈ givenBindings x.sent, "other-service" ∈ bindingScopes b) ∧ (x.is .bindingForSubscriptionChanges = true → ∃ b ∈ givenBindings x.sent, "subscription-events" ∈ bindingScopes b) ∧ (x.is .bindingForNotifications = true → ∃ b ∈ givenBindings x.sent, "callback" ∈ bindingScopes b)
  respected := { sent := bindingAsked (setBinding "; scope=subscription-events, bl=nf-set; nfset=set1.nefset") [.holds .bindingForSubscriptionChanges true, .holds .bindingForNotifications true] }
  broken := { sent := bindingAsked (setBinding) [.holds .bindingForSubscriptionChanges true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scopeTellsTheUse.watch : Watch scopeTellsTheUse where read := about "scope of a Binding Indication"

/-- A service request may have more than one Binding Indication, for example one for the changes of the subscription and one for the event notifications when it subscribes at an AMF on behalf of another NF. It may also have a Routing Binding Indication beside them. -/
abbrev severalBindingsMayBeGiven : Rule (About "several Binding Indications") where
  sources := [⟨"29.500", "6.12.1"⟩, ⟨"29.500", "6.12.4"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.sent.isServiceRequest = true ∧ givenBindings x.sent ≠ []
  demands x := 1 < (givenBindings x.sent).length ∨ routingBindings x.sent ≠ []
  respected := { sent := bindingAsked (setBinding "; scope=subscription-events, bl=nf-set; nfset=set1.nefset") [] }
  broken := { sent := bindingAsked (setBinding) [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalBindingsMayBeGiven.watch : Watch severalBindingsMayBeGiven where read := about "several Binding Indications"

/-- A Routing Binding Indication is contained only in requests. -/
abbrev routingBindingIsForRequests : Rule (About "Routing Binding Indication in a response") where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sent.isRequest = false
  demands x := x.sent.hasHeader "3gpp-sbi-routing-binding" = false
  respected := { sent := bindingAnswered (setBinding) [] }
  broken := { sent := bindingAnswered [("3gpp-sbi-routing-binding", "bl=nf-set; nfset=s")] [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingBindingIsForRequests.watch : Watch routingBindingIsForRequests where read := about "Routing Binding Indication in a response"

/-- A subscription request may have a Routing Binding Indication, with which the SCP routes it to the producer. -/
abbrev subscriptionMayBeRouted : Rule (About "Routing Binding Indication of a subscription") where
  sources := [⟨"29.500", "6.12.4"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.sent.isServiceRequest = true ∧ x.kind = .nf ∧ SbiFact.createsSubscription ∈ x.sent.facts
  demands x := routingBindings x.sent ≠ []
  respected := { sent := bindingAsked [("3gpp-sbi-routing-binding", "bl=nf-set; nfset=set1.smfset")] [.createsSubscription] }
  broken := { sent := bindingAsked [] [.createsSubscription] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionMayBeRouted.watch : Watch subscriptionMayBeRouted where read := about "Routing Binding Indication of a subscription"

/-- An NF includes the Binding Indication that it stores for a resource, a subscription, a callback or another service, received in a message or fetched from the NF profile, in 3gpp-Sbi-Routing-Binding in its next requests for it. -/
abbrev storedBindingRoutesTheRequest : Rule (About "stored Binding Indication") where
  sources := [⟨"29.500", "6.12.1"⟩, ⟨"29.500", "6.12.2"⟩, ⟨"29.500", "6.12.3"⟩, ⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.isRequest = true ∧ x.kind = .nf ∧ x.sent.originates = true ∧ x.known "stored Binding Indication" ≠ [] ∧ SbiFact.exclusive ∉ x.sent.facts
  demands x := ∃ s ∈ x.known "stored Binding Indication", ∃ b ∈ routingBindings x.sent, ∀ p ∈ forRouting (parsed s), p ∈ b
  respected := { sent := bindingAsked [("3gpp-sbi-routing-binding", "bl=nf-set; nfset=set1.smfset")] [.known "stored Binding Indication" "bl=nf-set; nfset=set1.smfset; recoverytime=1"] }
  broken := { sent := bindingAsked [] [.known "stored Binding Indication" "bl=nf-set; nfset=set1.smfset"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storedBindingRoutesTheRequest.watch : Watch storedBindingRoutesTheRequest where read := about "stored Binding Indication"

/-- An SCP that forwards a request with a Routing Binding Indication to a next hop SCP includes the indication; if it forwards the request to the target NF, it removes it. -/
abbrev scpHandlesTheRoutingBinding : Rule (About "Routing Binding Indication at an SCP") where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := (x.sent.toNextScp = true ∨ x.sent.scpToServer = true) ∧ (x.sent.receivedHeader "3gpp-sbi-routing-binding").isSome = true
  demands x := x.sent.header "3gpp-sbi-routing-binding" = if x.sent.nextIs .scp = true then x.sent.receivedHeader "3gpp-sbi-routing-binding" else none
  respected := { sent := middleHop [("3gpp-sbi-routing-binding", "bl=nf-set; nfset=s")] [] [("3gpp-sbi-routing-binding", "bl=nf-set; nfset=s")] }
  broken := { sent := middleHop [] [] [("3gpp-sbi-routing-binding", "bl=nf-set; nfset=s")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpHandlesTheRoutingBinding.watch : Watch scpHandlesTheRoutingBinding where read := about "Routing Binding Indication at an SCP"

/-- If only one NF service instance can serve a resource, no Binding Indication is given for it, unless the receiver indicated that it supports no-redundancy for this API. -/
abbrev oneInstanceHasNoBinding : Rule (About "binding to the only instance") where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.kind = .nf ∧ x.sent.originates = true ∧ x.is .onlyOneInstanceCanServe = true ∧ ¬ x.is .receiverSupportsNoRedundancy = true
  demands x := givenBindings x.sent = []
  respected := { sent := bindingAnswered [] [.holds .onlyOneInstanceCanServe true] }
  broken := { sent := bindingAnswered (setBinding) [.holds .onlyOneInstanceCanServe true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneInstanceHasNoBinding.watch : Watch oneInstanceHasNoBinding where read := about "binding to the only instance"

/-- A producer that supports different sets of NF service instances, for example for different slices, gives the NF Service Set ID in its Binding Indication. -/
abbrev differentSetsAreNamed : Rule (About "NF service set of a binding") where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.sent.isServiceResponse = true ∧ x.kind = .nf ∧ x.is .servesByDifferentSets = true ∧ givenBindings x.sent ≠ []
  demands x := ∀ b ∈ givenBindings x.sent, has b "nfserviceset" = true
  respected := { sent := bindingAnswered (setBinding "; nfserviceset=s1") [.holds .servesByDifferentSets true] }
  broken := { sent := bindingAnswered (setBinding) [.holds .servesByDifferentSets true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def differentSetsAreNamed.watch : Watch differentSetsAreNamed where read := about "NF service set of a binding"

/-- Where the features of the API say that one Binding Indication may serve several contexts, a Binding Indication for several contexts has the parameter group set to "true". Without this support, nothing is asked. -/
abbrev groupIsSaid : Rule (About "group of contexts") where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := givenBindings x.sent ≠ [] ∧ x.is .bindingForSeveralContexts = true ∧ x.is .groupBindingSupported = true
  demands x := ∃ b ∈ givenBindings x.sent, valuesOf b "group" = ["true"]
  respected := { sent := bindingAnswered (setBinding "; group=true") [.holds .bindingForSeveralContexts true, .holds .groupBindingSupported true] }
  broken := { sent := bindingAnswered (setBinding) [.holds .bindingForSeveralContexts true, .holds .groupBindingSupported true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupIsSaid.watch : Watch groupIsSaid where read := about "group of contexts"

/-- When a context is created, its Binding Indication may have the identifier of the group of contexts that share this indication. -/
abbrev groupMayHaveAnIdentifier : Rule (About "identifier of a group of contexts") where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := givenBindings x.sent ≠ [] ∧ x.is .bindingForSeveralContexts = true ∧ x.is .groupBindingSupported = true ∧ x.is .createsContext = true
  demands x := ∃ b ∈ givenBindings x.sent, has b "groupid" = true
  respected := { sent := bindingAnswered (setBinding ("; group=true; groupid=" ++ instanceB)) [.holds .bindingForSeveralContexts true, .holds .groupBindingSupported true, .holds .createsContext true] }
  broken := { sent := bindingAnswered (setBinding "; group=true") [.holds .bindingForSeveralContexts true, .holds .groupBindingSupported true, .holds .createsContext true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupMayHaveAnIdentifier.watch : Watch groupMayHaveAnIdentifier where read := about "identifier of a group of contexts"

/-- The Binding Indication of a group of contexts may be updated with oldgroupid, oldnfinst, oldservset, oldservinst, uribase or, for UE contexts, guami, which designate the contexts. -/
abbrev updateMayNameItsContexts : Rule (About "contexts of an updated binding") where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := givenBindings x.sent ≠ [] ∧ x.is .updatesGroupBinding = true ∧ x.is .groupBindingSupported = true
  demands x := ∃ b ∈ givenBindings x.sent, ∃ n ∈ ["oldgroupid", "oldnfinst", "oldservset", "oldservinst", "uribase", "guami"], has b n = true
  respected := { sent := bindingAnswered (setBinding ("; group=true; oldnfinst=" ++ instanceB)) [.holds .updatesGroupBinding true, .holds .groupBindingSupported true] }
  broken := { sent := bindingAnswered (setBinding "; group=true") [.holds .updatesGroupBinding true, .holds .groupBindingSupported true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateMayNameItsContexts.watch : Watch updateMayNameItsContexts where read := about "contexts of an updated binding"

/-- A subscription request of an intermediate NF may have 3gpp-Sbi-Binding-Indication-Notify-Restricted, to restrict updated Binding Indications in notification requests. -/
abbrev subscriptionMayRestrictUpdates : Rule (About "restriction of updated bindings") where
  sources := [⟨"29.500", "6.12.4"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.sent.isServiceRequest = true ∧ SbiFact.createsSubscription ∈ x.sent.facts ∧ SbiFact.intermediate ∈ x.sent.facts
  demands x := x.sent.hasHeader "3gpp-sbi-binding-indication-notify-restricted" = true
  respected := { sent := bindingAsked [("3gpp-sbi-binding-indication-notify-restricted", "true")] [.createsSubscription, .intermediate] }
  broken := { sent := bindingAsked [] [.createsSubscription, .intermediate] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def subscriptionMayRestrictUpdates.watch : Watch subscriptionMayRestrictUpdates where read := about "restriction of updated bindings"

/-- The Binding Indication for event notifications that an intermediate NF gives to the target NF has the scope "callback" or none, and the other binding parameters of the request of the source NF. -/
abbrev sourceBindingIsKept : Rule (About "binding of the source NF") where
  sources := [⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.sent.isServiceRequest = true ∧ SbiFact.intermediate ∈ x.sent.facts ∧ x.is .bindingForNotifications = true ∧ x.known "Binding Indication of the source NF" ≠ [] ∧ givenBindings x.sent ≠ []
  demands x := ∃ s ∈ x.known "Binding Indication of the source NF", ∃ b ∈ givenBindings x.sent, "callback" ∈ bindingScopes b ∧ (besideScope (parsed s)).all b.contains = true
  respected := { sent := bindingAsked (setBinding "; scope=subscription-events, bl=nf-set; nfset=set1.nefset") [.intermediate, .holds .bindingForNotifications true, .known "Binding Indication of the source NF" "bl=nf-set; nfset=set1.nefset; scope=callback"] }
  broken := { sent := bindingAsked (setBinding) [.intermediate, .holds .bindingForNotifications true, .known "Binding Indication of the source NF" "bl=nf-set; nfset=set1.nefset"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceBindingIsKept.watch : Watch sourceBindingIsKept where read := about "binding of the source NF"

/-- If the target NF is not an AMF, an intermediate NF that subscribes on behalf of a source NF forwards to it the Binding Indication that it received from the source NF for the event notifications. -/
abbrev sourceBindingIsForwarded : Rule (About "binding forwarded to the target NF") where
  sources := [⟨"29.500", "6.12.4"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.sent.isServiceRequest = true ∧ SbiFact.intermediate ∈ x.sent.facts ∧ SbiFact.createsSubscription ∈ x.sent.facts ∧ x.known "Binding Indication of the source NF" ≠ [] ∧ x.known "NF type of the producer" ≠ [] ∧ "AMF" ∉ x.known "NF type of the producer"
  demands x := ∃ b ∈ givenBindings x.sent, "callback" ∈ bindingScopes b
  respected := { sent := bindingAsked (setBinding) [.intermediate, .createsSubscription, .known "Binding Indication of the source NF" "bl=nf-set; nfset=set1.amfset", .known "NF type of the producer" "UPF"] }
  broken := { sent := bindingAsked [] [.intermediate, .createsSubscription, .known "Binding Indication of the source NF" "bl=nf-set; nfset=set1.amfset", .known "NF type of the producer" "UPF"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sourceBindingIsForwarded.watch : Watch sourceBindingIsForwarded where read := about "binding forwarded to the target NF"

/-- The Binding Indication for event notifications, of a source or an intermediate NF, may have nr with the notification URI that the target NF uses in them. -/
abbrev receiverMayBeGiven : Rule (About "notification receiver of a binding") where
  sources := [⟨"29.500", "6.12.4"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.sent.isServiceRequest = true ∧ x.is .bindingForNotifications = true ∧ givenBindings x.sent ≠ []
  demands x := ∃ b ∈ givenBindings x.sent, "callback" ∈ bindingScopes b ∧ has b "nr" = true
  respected := { sent := bindingAsked (setBinding "; nr=https://a.example/n") [.holds .bindingForNotifications true] }
  broken := { sent := bindingAsked (setBinding) [.holds .bindingForNotifications true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receiverMayBeGiven.watch : Watch receiverMayBeGiven where read := about "notification receiver of a binding"

/-- For a procedure of Table B-1, 3gpp-Sbi-Callback has the value of this table, also when it is not built as the other values are (`callbackTable`). -/
abbrev listedCallbackHasItsValue : Rule (About "callback of Table B-1") where
  sources := [⟨"29.500", "B"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := listedCallbacks x.sent ≠ [] ∧ (callbackType x.sent).isSome = true
  demands x := ∃ v ∈ callbackType x.sent, ∃ l ∈ listedCallbacks x.sent, sameText v l = true
  respected := { sent := calling "nudm_sdm_notification" [.known "clause of the callback" "29.503 6.1.5.2"] }
  broken := { sent := calling "Nudm_SDM_datachangeNotification" [.known "clause of the callback" "29.503 6.1.5.2", .known "name built for the callback" "Nudm_SDM_datachangeNotification"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def listedCallbackHasItsValue.watch : Watch listedCallbackHasItsValue where read := about "callback of Table B-1"

/-- For a callback that is not in Table B-1, the value of 3gpp-Sbi-Callback is the API name of the heading of its annex A.x, an underscore, and the name of the callback service operation in the OpenAPI file. -/
abbrev otherCallbackIsBuilt : Rule (About "callback outside Table B-1") where
  sources := [⟨"29.500", "B"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := listedCallbacks x.sent = [] ∧ x.known "clause of the callback" ≠ [] ∧ x.known "name built for the callback" ≠ [] ∧ (callbackType x.sent).isSome = true
  demands x := ∃ v ∈ callbackType x.sent, ∃ l ∈ x.known "name built for the callback", sameText v l = true
  respected := { sent := calling "Nsmf_PDUSession_smContextStatusNotification" [.known "clause of the callback" "29.502 6.1.5.2", .known "name built for the callback" "Nsmf_PDUSession_smContextStatusNotification"] }
  broken := { sent := calling "smContextStatusNotification" [.known "clause of the callback" "29.502 6.1.5.2", .known "name built for the callback" "Nsmf_PDUSession_smContextStatusNotification"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherCallbackIsBuilt.watch : Watch otherCallbackIsBuilt where read := about "callback outside Table B-1"

/-! ## Decisions -/

/-- An NF stores the Binding Indication that it receives. A new one replaces the earlier one for the same resource or scope. -/
abbrev bindingIsStored : Rule (Decided .storesBinding) where
  sources := [⟨"29.500", "6.12.1"⟩, ⟨"29.500", "6.12.2"⟩, ⟨"29.500", "6.12.3"⟩, ⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .bindingReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.bindingReceived, true)], done := true }
  broken := { circumstances := [(.bindingReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindingIsStored.watch : Watch bindingIsStored where read := decided .storesBinding

/-- A message without Binding Indication for a resource or scope means that the one received earlier has not changed, except after a change of producer or consumer, or of the AMF of an event subscription. -/
abbrev silenceKeepsTheBinding : Rule (Decided .keepsStoredBinding) where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .bindingStored = true ∧ x.isNot .newBindingReceived = true ∧ x.isNot .resourceOwnerChanged = true ∧ x.isNot .subscriptionIdChanged = true
  demands x := x.done = true
  respected := { circumstances := [(.bindingStored, true), (.newBindingReceived, false), (.resourceOwnerChanged, false), (.subscriptionIdChanged, false)], done := true }
  broken := { circumstances := [(.bindingStored, true), (.newBindingReceived, false), (.resourceOwnerChanged, false), (.subscriptionIdChanged, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def silenceKeepsTheBinding.watch : Watch silenceKeepsTheBinding where read := decided .keepsStoredBinding

/-- An NF deletes the Binding Indication received from the old producer, the old consumer or, for an AMF event subscription, the source AMF when another one takes its place, and replaces it by the new one, if any. -/
abbrev changedOwnerEndsTheBinding : Rule (Decided .deletesOldBinding) where
  sources := [⟨"29.500", "6.12.1"⟩, ⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .bindingStored = true ∧ (x.is .resourceOwnerChanged = true ∨ x.is .subscriptionIdChanged = true)
  demands x := x.done = true
  respected := { circumstances := [(.bindingStored, true), (.resourceOwnerChanged, true)], done := true }
  broken := { circumstances := [(.bindingStored, true), (.resourceOwnerChanged, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedOwnerEndsTheBinding.watch : Watch changedOwnerEndsTheBinding where read := decided .deletesOldBinding

/-- A request for a resource or session context goes first to the URI received in Location, or to the notification or callback URI, if it is available. -/
abbrev receivedUriComesFirst : Rule (Decided .addressesStoredUri) where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .storedUriAvailable = true ∧ x.isNot .storedUriUnreachable = true ∧ x.isNot .awareOfPeerChange = true ∧ x.isNot .alternativeInBoundEntity = true
  demands x := x.done = true
  respected := { circumstances := [(.storedUriAvailable, true), (.storedUriUnreachable, false), (.awareOfPeerChange, false), (.alternativeInBoundEntity, false)], done := true }
  broken := { circumstances := [(.storedUriAvailable, true), (.storedUriUnreachable, false), (.awareOfPeerChange, false), (.alternativeInBoundEntity, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def receivedUriComesFirst.watch : Watch receivedUriComesFirst where read := decided .addressesStoredUri

/-- If the binding level is NF service set, NF instance or NF set and the preferred binding entity has other NF service instances available, the request may go to one of them instead. -/
abbrev boundAlternativeMayBeTaken : Rule (Decided .addressesInstanceOfBoundEntity) where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .alternativeInBoundEntity = true
  demands x := x.done = true
  respected := { circumstances := [(.alternativeInBoundEntity, true)], done := true }
  broken := { circumstances := [(.alternativeInBoundEntity, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def boundAlternativeMayBeTaken.watch : Watch boundAlternativeMayBeTaken where read := decided .addressesInstanceOfBoundEntity

/-- When the URI received is not reachable, or the producer or consumer has changed, the binding entity of the binding level is selected whenever possible. -/
abbrev boundEntityIsPreferred : Rule (Decided .selectsBoundEntity) where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := (x.is .storedUriUnreachable = true ∨ x.is .awareOfPeerChange = true) ∧ x.is .boundEntityAvailable = true
  demands x := x.done = true
  respected := { circumstances := [(.storedUriUnreachable, true), (.boundEntityAvailable, true)], done := true }
  broken := { circumstances := [(.storedUriUnreachable, true), (.boundEntityAvailable, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def boundEntityIsPreferred.watch : Watch boundEntityIsPreferred where read := decided .selectsBoundEntity

/-- A resource without Binding Indication or Routing Binding Indication is considered bound exclusively to one NF service instance, unless its owner is in an NF set, an AMF set or an NF service set, or its NF profile says that it supports NF service persistence within the NF instance. -/
abbrev unboundResourceIsExclusive : Rule (Decided .considersExclusivelyBound) where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.isNot .bindingReceived = true ∧ (x.is .ownerIsInASet = true ∨ x.isNot .ownerIsInASet = true) ∧ (x.is .ownerHasServicePersistence = true ∨ x.isNot .ownerHasServicePersistence = true)
  demands x := x.done = !(x.is .ownerIsInASet || x.is .ownerHasServicePersistence)
  respected := { circumstances := [(.bindingReceived, false), (.ownerIsInASet, false), (.ownerHasServicePersistence, false)], done := true }
  broken := { circumstances := [(.bindingReceived, false), (.ownerIsInASet, false), (.ownerHasServicePersistence, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unboundResourceIsExclusive.watch : Watch unboundResourceIsExclusive where read := decided .considersExclusivelyBound

/-- Several resource contexts, or session contexts, that have the same resilience information may share a Binding Indication, if the features of the API include it. -/
abbrev contextsMayShareABinding : Rule (Decided .givesOneBindingForSeveral) where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .severalContextsShareIt = true ∧ x.is .groupBindingSupported = true
  demands x := x.done = true
  respected := { circumstances := [(.severalContextsShareIt, true), (.groupBindingSupported, true)], done := true }
  broken := { circumstances := [(.severalContextsShareIt, true), (.groupBindingSupported, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contextsMayShareABinding.watch : Watch contextsMayShareABinding where read := decided .givesOneBindingForSeveral

/-- The Binding Indication of a group of contexts may be updated towards each resource URI with another apiRoot, and each notification URI with another authority, or with the same authority and another callback-uri-prefix. -/
abbrev groupMayBeUpdatedEverywhere : Rule (Decided .updatesBindingAtEachRoot) where
  sources := [⟨"29.500", "6.12.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .updatesGroupBinding = true ∧ x.is .groupBindingSupported = true
  demands x := x.done = true
  respected := { circumstances := [(.updatesGroupBinding, true), (.groupBindingSupported, true)], done := true }
  broken := { circumstances := [(.updatesGroupBinding, true), (.groupBindingSupported, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupMayBeUpdatedEverywhere.watch : Watch groupMayBeUpdatedEverywhere where read := decided .updatesBindingAtEachRoot

/-- The consumer, the producer or the SCP uses the binding information to select or reselect an NF that has access to the context of the resource, as 23.501 6.3.1.0 says. -/
abbrev bindingGuidesTheSelection : Rule (Decided .selectsByBinding) where
  sources := [⟨"29.500", "6.12.2"⟩, ⟨"29.500", "6.12.3"⟩, ⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .bindingInfoAvailable = true ∧ x.is .selectionRequired = true
  demands x := x.done = true
  respected := { circumstances := [(.bindingInfoAvailable, true), (.selectionRequired, true)], done := true }
  broken := { circumstances := [(.bindingInfoAvailable, true), (.selectionRequired, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindingGuidesTheSelection.watch : Watch bindingGuidesTheSelection where read := decided .selectsByBinding

/-- An SMF (V-SMF, I-SMF or home SMF), SMSF, PCF or NEF that received a Binding Indication for other services uses it for its later requests to the original consumer that are related to the same PDU session, for a service of an SMF, or to the same UE, for a service of an AMF. -/
abbrev otherServiceUsesTheBinding : Rule (Decided .usesBindingForOtherService) where
  sources := [⟨"29.500", "6.12.3"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.nfType ∈ ["SMF", "SMSF", "PCF", "NEF"] ∧ x.is .bindingForOtherServices = true ∧ x.is .bindingStored = true ∧ (x.is .smfServiceOfSameSession = true ∨ x.is .amfServiceOfSameUe = true)
  demands x := x.done = true
  respected := { nfType := "SMF", circumstances := [(.bindingForOtherServices, true), (.bindingStored, true), (.smfServiceOfSameSession, true)], done := true }
  broken := { nfType := "SMF", circumstances := [(.bindingForOtherServices, true), (.bindingStored, true), (.smfServiceOfSameSession, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherServiceUsesTheBinding.watch : Watch otherServiceUsesTheBinding where read := decided .usesBindingForOtherService

/-- A consumer may give a Binding Indication for a default notification subscription in its NF profile in the NRF. -/
abbrev profileMayHaveTheBinding : Rule (Decided .registersBindingInProfile) where
  sources := [⟨"29.500", "6.12.4"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .registersDefaultSubscription = true
  demands x := x.done = true
  respected := { circumstances := [(.registersDefaultSubscription, true)], done := true }
  broken := { circumstances := [(.registersDefaultSubscription, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def profileMayHaveTheBinding.watch : Watch profileMayHaveTheBinding where read := decided .registersBindingInProfile

/-- For a default notification subscription, the producer fetches the Binding Indication from the NF profile of the consumer, if it is there. With delegated discovery, the SCP does it when the notification targets a specific NF instance or NF service instance. -/
abbrev profileBindingIsFetched : Rule (Decided .fetchesBindingFromProfile) where
  sources := [⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service producer", "SCP"]
  applies x := x.kind = .nf ∧ x.is .defaultNotification = true ∧ x.is .bindingInProfile = true ∧ x.isNot .delegatedDiscovery = true ∨ x.kind = .scp ∧ x.is .defaultNotification = true ∧ x.is .bindingInProfile = true ∧ x.is .delegatedDiscovery = true ∧ x.is .targetsSpecificInstance = true
  demands x := x.done = true
  respected := { circumstances := [(.defaultNotification, true), (.bindingInProfile, true), (.delegatedDiscovery, false)], done := true }
  broken := { circumstances := [(.defaultNotification, true), (.bindingInProfile, true), (.delegatedDiscovery, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def profileBindingIsFetched.watch : Watch profileBindingIsFetched where read := decided .fetchesBindingFromProfile

/-- A consumer updates the Binding Indication in its NF profile when the binding information of the default notification subscription has changed. -/
abbrev profileBindingIsKeptUpToDate : Rule (Decided .updatesBindingInProfile) where
  sources := [⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is .bindingInProfile = true ∧ x.is .bindingHasChanged = true
  demands x := x.done = true
  respected := { circumstances := [(.bindingInProfile, true), (.bindingHasChanged, true)], done := true }
  broken := { circumstances := [(.bindingInProfile, true), (.bindingHasChanged, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def profileBindingIsKeptUpToDate.watch : Watch profileBindingIsKeptUpToDate where read := decided .updatesBindingInProfile

/-- Notifications for which a Binding Indication applies are bound to the NF instance or NF set of the binding level, or to the service named in it if there is one, or to the NF service instance or NF service set of the binding level. -/
abbrev notificationsFollowTheBinding : Rule (Decided .sendsToBoundConsumer) where
  sources := [⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service producer", "SCP"]
  applies x := x.is .bindingForNotifications = true ∧ x.is .bindingStored = true ∧ x.is .boundEntityAvailable = true
  demands x := x.done = true
  respected := { circumstances := [(.bindingForNotifications, true), (.bindingStored, true), (.boundEntityAvailable, true)], done := true }
  broken := { circumstances := [(.bindingForNotifications, true), (.bindingStored, true), (.boundEntityAvailable, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationsFollowTheBinding.watch : Watch notificationsFollowTheBinding where read := decided .sendsToBoundConsumer

/-- If the notification endpoint is not reachable, the producer or the SCP looks for another one at the service level if the Binding Indication has a service name or binds to an NF service instance or an NF service set, and at the NF instance level otherwise. -/
abbrev endpointIsLookedUpAtItsLevel : Rule (Decided .looksUpEndpointAtServiceLevel) where
  sources := [⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service producer", "SCP"]
  applies x := x.is .storedUriUnreachable = true ∧ x.is .bindingStored = true ∧ (x.is .bindingNamesAService = true ∨ x.isNot .bindingNamesAService = true)
  demands x := x.done = x.is .bindingNamesAService
  respected := { circumstances := [(.storedUriUnreachable, true), (.bindingStored, true), (.bindingNamesAService, true)], done := true }
  broken := { circumstances := [(.storedUriUnreachable, true), (.bindingStored, true), (.bindingNamesAService, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endpointIsLookedUpAtItsLevel.watch : Watch endpointIsLookedUpAtItsLevel where read := decided .looksUpEndpointAtServiceLevel

/-- The producer or the SCP derives the other notification or callback URI as 6.5.2.2 and 6.5.3.2 say, and uses it in the next notifications. -/
abbrev otherUriIsDerivedAsUsual : Rule (Decided .derivesAlternativeUri) where
  sources := [⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service producer", "SCP"]
  applies x := x.is .peerReselected = true ∧ x.is .storedUriUnreachable = true
  demands x := x.done = true
  respected := { circumstances := [(.peerReselected, true), (.storedUriUnreachable, true)], done := true }
  broken := { circumstances := [(.peerReselected, true), (.storedUriUnreachable, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherUriIsDerivedAsUsual.watch : Watch otherUriIsDerivedAsUsual where read := decided .derivesAlternativeUri

/-- Once the producer or the SCP has derived the other notification or callback URI because the endpoint of the subscription could not be reached, it sends the later notifications to that URI. -/
abbrev alternativeUriIsKept : Rule (Decided .keepsUsingNewUri) where
  sources := [⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service producer", "SCP"]
  applies x := x.is .peerReselected = true ∧ x.is .storedUriUnreachable = true ∧ x.is .uriReplaced = true
  demands x := x.done = true
  respected := { circumstances := [(.peerReselected, true), (.storedUriUnreachable, true), (.uriReplaced, true)], done := true }
  broken := { circumstances := [(.peerReselected, true), (.storedUriUnreachable, true), (.uriReplaced, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeUriIsKept.watch : Watch alternativeUriIsKept where read := decided .keepsUsingNewUri

/-- If a request creates a resource and a subscription, the Binding Indication of the response applies to both: both are bound to the same set of producers or to the same producer. -/
abbrev oneBindingForResourceAndSubscription : Rule (Decided .bindsResourceAndSubscriptionAlike) where
  sources := [⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.is .createsResourceAndSubscription = true ∧ x.is .answersSubscription = true
  demands x := x.done = true
  respected := { circumstances := [(.createsResourceAndSubscription, true), (.answersSubscription, true)], done := true }
  broken := { circumstances := [(.createsResourceAndSubscription, true), (.answersSubscription, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneBindingForResourceAndSubscription.watch : Watch oneBindingForResourceAndSubscription where read := decided .bindsResourceAndSubscriptionAlike

/-- For a callback resource other than for notifications, the producer behaves as 6.12.4 says, with the callback endpoint and its prefix in the place of the notification endpoint. -/
abbrev callbacksAreBoundLikeNotifications : Rule (Decided .treatsCallbackAsNotification) where
  sources := [⟨"29.500", "6.12.5"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.is .givesCallbackResource = true ∧ x.is .bindingStored = true
  demands x := x.done = true
  respected := { circumstances := [(.givesCallbackResource, true), (.bindingStored, true)], done := true }
  broken := { circumstances := [(.givesCallbackResource, true), (.bindingStored, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbacksAreBoundLikeNotifications.watch : Watch callbacksAreBoundLikeNotifications where read := decided .treatsCallbackAsNotification

end FiveG.Sbi
