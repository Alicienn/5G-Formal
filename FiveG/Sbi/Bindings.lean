import FiveG.Sbi.Values

/-! Routing Binding Indications and Binding Indications (29.500 5.2.3.2.5, 5.2.3.2.6, 5.2.3.3.15). -/
namespace FiveG.Sbi

/-! ## What one indication contains -/

/-- One Binding Indication, or a Routing Binding Indication (`routing`), that an NF sends. `inCallback`: in a notification or callback request. `updatesSeveral`: it updates the indication of several contexts. `supported`: the receiver is known to support `no-redundancy`, or not; `none` when this was not told.
`inSet`: the NF service instance is part of an NF service set. `correlation`: the correlationID of the notification endpoint, if there is one.
From: 29.500 5.2.3.2.5, 29.500 5.2.3.2.6
Also: 3gpp-Sbi-Binding header, 3gpp-Sbi-Routing-Binding header -/
structure BindingSent where
  routing : Bool := false
  parameters : List Parameter
  inCallback : Bool := false
  updatesSeveral : Bool := false
  supported : Option Bool := none
  inSet : Bool := false
  correlation : Option String := none
deriving DecidableEq
def BindingSent.level (x : BindingSent) : String := (valuesOf x.parameters "bl").headD ""
def BindingSent.gives (x : BindingSent) (name : String) : Bool := has x.parameters name
def BindingSent.values (x : BindingSent) (name : String) : List String := valuesOf x.parameters name

def bindingsIn (headers : List (String × String)) (name : String) : List (List Parameter) := match headerIn headers name with | some v => elementsOf v | none => []
def bindingsSent (x : SbiSent) : List BindingSent := ["3gpp-sbi-routing-binding", "3gpp-sbi-binding"].flatMap fun h => (bindingsIn x.headers h).map fun ps =>
  { routing := h == "3gpp-sbi-routing-binding", parameters := ps, inCallback := x.isCallbackRequest, updatesSeveral := x.facts.contains .updatesSeveral, supported := x.facts.findSome? fun | .receiverKnowsNoRedundancy b => some b | _ => none,
    inSet := !(x.knows "bound NF service set").isEmpty, correlation := (x.knows "correlation ID").head? }

/-- The parameters that a text such as `"bl=nf-set; nfset=s"` gives. -/
def parsed (text : String) : List Parameter := (elementsOf text).flatten
def fullBinding : BindingSent :=
  { parameters := parsed ("bl=nfservice-instance; nfservinst=xyz; nfserviceset=setxyz; scope=callback; scope=other-service; servname=a; servname=b; nr=https://a.example/n#7; group=true; oldgroupid=g1; groupid=" ++ instanceB ++ "; uribase=http%3A%2F%2Fa; uribase=http%3A%2F%2Fb; no-redundancy=true"),
    updatesSeveral := true, supported := some true, inSet := true, correlation := some "7" }

/-- The entity of the binding level is there: nfinst for nf-instance, nfset for nf-set, nfserviceset for nfservice-set. For nfservice-instance, nfservinst is there, with nfserviceset or nfinst. -/
abbrev levelHasItsEntity : Rule BindingSent where
  sources := [⟨"29.500", "5.2.3.2.5"⟩, ⟨"29.500", "5.2.3.2.6"⟩, ⟨"29.500", "6.12.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.level ∈ ["nf-instance", "nf-set", "nfservice-set", "nfservice-instance"]
  demands x := (x.level = "nf-instance" → x.gives "nfinst" = true) ∧ (x.level = "nf-set" → x.gives "nfset" = true) ∧ (x.level = "nfservice-set" → x.gives "nfserviceset" = true) ∧
    (x.level = "nfservice-instance" → x.gives "nfservinst" = true ∧ (x.gives "nfserviceset" = true ∨ x.gives "nfinst" = true))
  respected := fullBinding
  broken := { parameters := parsed "bl=nfservice-instance; nfservinst=xyz" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def levelHasItsEntity.watch : Watch levelHasItsEntity where read := inMessages bindingsSent

/-- If the binding level is nfservice-instance and this instance is part of an NF service set, nfserviceset is there. -/
abbrev serviceSetOfTheInstance : Rule BindingSent where
  sources := [⟨"29.500", "5.2.3.2.5"⟩, ⟨"29.500", "5.2.3.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.level = "nfservice-instance" ∧ x.inSet = true
  demands x := x.gives "nfserviceset" = true
  respected := fullBinding
  broken := { parameters := parsed "bl=nfservice-instance; nfservinst=xyz; nfinst=a", inSet := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceSetOfTheInstance.watch : Watch serviceSetOfTheInstance where read := inMessages bindingsSent

/-- backupamfinst is there only if the binding level is nf-instance, nfservice-instance or nfservice-set, and never with an NF set. -/
abbrev backupAmfIsWithoutSet : Rule BindingSent where
  sources := [⟨"29.500", "5.2.3.2.5"⟩, ⟨"29.500", "5.2.3.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.gives "backupamfinst" = true
  demands x := x.level ∈ ["nf-instance", "nfservice-instance", "nfservice-set"] ∧ x.gives "nfset" = false
  respected := { fullBinding with parameters := fullBinding.parameters ++ parsed "backupamfinst=c" }
  broken := { parameters := parsed "bl=nf-instance; nfinst=a; nfset=s; backupamfinst=b" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def backupAmfIsWithoutSet.watch : Watch backupAmfIsWithoutSet where read := inMessages bindingsSent

/-- The scope of a Binding Indication is "other-service", "subscription-events" or "callback". Two scopes are there together only for callback and other services. -/
abbrev scopeHasDefinedValues : Rule BindingSent where
  sources := [⟨"29.500", "5.2.3.2.6"⟩, ⟨"29.500", "6.12.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.routing = false ∧ x.gives "scope" = true
  demands x := (∃ s ∈ ["other-service", "subscription-events", "callback"], x.values "scope" = [s]) ∨ x.values "scope" = ["callback", "other-service"] ∨ x.values "scope" = ["other-service", "callback"]
  respected := fullBinding
  broken := { parameters := parsed "bl=nf-set; nfset=s; scope=callback; scope=subscription-events" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scopeHasDefinedValues.watch : Watch scopeHasDefinedValues where read := inMessages bindingsSent

/-- If the path of the notification URI in nr does not contain the correlationID, this stands as a fragment at the end of the URI. -/
abbrev correlationIsInTheEndpoint : Rule BindingSent where
  sources := [⟨"29.500", "5.2.3.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.routing = false ∧ x.gives "nr" = true ∧ x.correlation.isSome = true
  demands x := ∀ c ∈ x.correlation, ∀ u ∈ x.values "nr", mentions (String.ofList (u.toList.takeWhile (· != '#'))) c = true ∨ String.ofList (u.toList.dropWhile (· != '#')) = "#" ++ c
  respected := fullBinding
  broken := { parameters := parsed "bl=nf-set; nfset=s; nr=https://a.example/n", correlation := some "7" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def correlationIsInTheEndpoint.watch : Watch correlationIsInTheEndpoint where read := inMessages bindingsSent

/-- oldgroupid is there only to update the Binding Indication of several contexts, and with groupid, which gives the new group identifier. -/
abbrev oldGroupHasItsSuccessor : Rule BindingSent where
  sources := [⟨"29.500", "5.2.3.2.6"⟩, ⟨"29.500", "6.12.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.routing = false ∧ x.gives "oldgroupid" = true
  demands x := x.updatesSeveral = true ∧ x.gives "groupid" = true
  respected := fullBinding
  broken := { parameters := parsed "bl=nf-set; nfset=s; group=true; oldgroupid=g1", updatesSeveral := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldGroupHasItsSuccessor.watch : Watch oldGroupHasItsSuccessor where read := inMessages bindingsSent

/-- uribase is there only to update the Binding Indication of several contexts, and with group set to true. -/
abbrev uriBaseIsForGroups : Rule BindingSent where
  sources := [⟨"29.500", "5.2.3.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.routing = false ∧ x.gives "uribase" = true
  demands x := x.updatesSeveral = true ∧ x.values "group" = ["true"]
  respected := fullBinding
  broken := { parameters := parsed "bl=nf-set; nfset=s; uribase=http%3A%2F%2Fa", updatesSeveral := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uriBaseIsForGroups.watch : Watch uriBaseIsForGroups where read := inMessages bindingsSent

/-- With no-redundancy, the binding level is nfservice-instance, and nfservinst is there with nfserviceset or nfinst. -/
abbrev exclusiveBindingIsToAnInstance : Rule BindingSent where
  sources := [⟨"29.500", "5.2.3.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.routing = false ∧ x.gives "no-redundancy" = true
  demands x := x.level = "nfservice-instance" ∧ x.gives "nfservinst" = true ∧ (x.gives "nfserviceset" = true ∨ x.gives "nfinst" = true)
  respected := fullBinding
  broken := { parameters := parsed "bl=nf-instance; nfinst=a; no-redundancy=true" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exclusiveBindingIsToAnInstance.watch : Watch exclusiveBindingIsToAnInstance where read := inMessages bindingsSent

/-- no-redundancy is signalled only if the receiver is known to support it: neither to a receiver known not to support it, nor to one whose support is unknown. -/
abbrev exclusiveBindingIsUnderstood : Rule BindingSent where
  sources := [⟨"29.500", "5.2.3.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.routing = false ∧ x.gives "no-redundancy" = true
  demands x := x.supported = some true
  respected := fullBinding
  broken := { parameters := parsed "bl=nfservice-instance; nfservinst=a; nfinst=b; no-redundancy=true" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exclusiveBindingIsUnderstood.watch : Watch exclusiveBindingIsUnderstood where read := inMessages bindingsSent

/-- What the text allows beside the parameters of the binding level: nfset at the other levels, backupamfinst at three levels, servname in the routing binding of a notification or callback request, two scopes, several services for the scope "other-service", several uribase, and no-redundancy with any scope or none. -/
def allowedInBinding (x : BindingSent) : List Bool := [
  x.level != "nf-set" && x.gives "nfset",
  ["nf-instance", "nfservice-instance", "nfservice-set"].contains x.level && x.gives "backupamfinst",
  x.routing && x.inCallback && x.gives "servname",
  !x.routing && 1 < (x.values "scope").length,
  !x.routing && (x.values "scope").contains "other-service" && 1 < (x.values "servname").length,
  !x.routing && x.updatesSeveral && x.values "group" == ["true"] && x.gives "uribase",
  !x.routing && x.updatesSeveral && x.values "group" == ["true"] && 1 < (x.values "uribase").length,
  !x.routing && x.gives "no-redundancy"]
/-- An indication may have these other parameters (`allowedInBinding`). -/
abbrev bindingsMayHaveMore : Rule BindingSent where
  sources := [⟨"29.500", "5.2.3.2.5"⟩, ⟨"29.500", "5.2.3.2.6"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies _ := True
  demands x := ∃ b ∈ allowedInBinding x, b = true
  respected := fullBinding
  broken := { parameters := parsed "bl=nf-set; nfset=s" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindingsMayHaveMore.watch : Watch bindingsMayHaveMore where read := inMessages bindingsSent

/-- groupid is optional, and may be written as an NF Instance ID is. -/
abbrev groupIdMayBeAUuid : Rule BindingSent where
  sources := [⟨"29.500", "5.2.3.2.6"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.routing = false
  demands x := ∃ g ∈ x.values "groupid", uuid.accepts g = true
  respected := fullBinding
  broken := { parameters := parsed "bl=nf-set; nfset=s; groupid=7" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupIdMayBeAUuid.watch : Watch groupIdMayBeAUuid where read := inMessages bindingsSent

/-! ## The prefix of the callback URI -/

/-- The parameter callback-uri-prefix in a header that an NF sends, and the callback URIs that it concerns: those that the NF service consumer gives in the same request, or the target of a notification or callback request.
From: 29.500 5.2.3.2.6, 29.500 5.2.3.3.7, 29.500 5.2.3.3.12 -/
structure CallbackPrefix where
  value : String
  uris : List String
deriving DecidableEq
def callbackPrefixes (x : SbiSent) : List CallbackPrefix :=
  let uris := if x.isCallbackRequest then ["https://" ++ ((Http.header x.request.headers "host").getD "") ++ x.request.path.foldl (fun a s => a ++ "/" ++ s) ""] else x.facts.filterMap fun | .givesCallback u => some u | _ => none
  if !x.isRequest || uris.isEmpty then [] else (if x.isCallbackRequest then ["3gpp-sbi-routing-binding", "3gpp-sbi-request-info"] else ["3gpp-sbi-binding", "3gpp-sbi-consumer-info"]).flatMap fun h => (valuesOf (x.parameters h) "callback-uri-prefix").map (⟨·, uris⟩)
/-- What follows the authority in a URI. -/
def afterAuthority (u : String) : String := match cutScheme u.toList with | some r => String.ofList (r.dropWhile (· != '/')) | none => "" where
  cutScheme : List Char → Option (List Char)
    | ':' :: '/' :: '/' :: r => some r
    | _ :: r => cutScheme r
    | [] => none
/-- The path begins with these segments. -/
def beginsPath (path segments : String) : Bool := (path.toList.take segments.toList.length == segments.toList) && ["", "/", "?", "#"].contains (String.ofList ((path.toList.drop segments.toList.length).take 1))

/-- A callback URI is given that has a path after its authority. -/
def callbackHasPrefix (facts : List SbiFact) : Bool := facts.any fun | .givesCallback u => afterAuthority u != "" && afterAuthority u != "/" | _ => false

/-- callback-uri-prefix is a path-absolute, the first path segments after the authority of the callback URI. -/
abbrev prefixIsInTheCallbackUri : Rule CallbackPrefix where
  sources := [⟨"29.500", "5.2.3.2.6"⟩, ⟨"29.500", "5.2.3.3.7"⟩, ⟨"29.500", "5.2.3.3.12"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies _ := True
  demands x := pathAbsolute.accepts x.value = true ∧ ∃ u ∈ x.uris, beginsPath (afterAuthority u) x.value = true
  respected := ⟨"/servinst123", ["https://amf45.operator.com/servinst123/pdusession"]⟩
  broken := ⟨"/servinst1", ["https://amf45.operator.com/servinst123/pdusession"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prefixIsInTheCallbackUri.watch : Watch prefixIsInTheCallbackUri where read := inMessages callbackPrefixes

/-- When a callback URI has a prefix, the NF service consumer that gives it may include callback-uri-prefix in the Binding Indication or in 3gpp-Sbi-Consumer-Info. -/
abbrev prefixMayBeGiven : Rule SbiSent where
  sources := [⟨"29.500", "5.2.3.2.6"⟩, ⟨"29.500", "5.2.3.3.7"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.isServiceRequest = true ∧ callbackHasPrefix x.facts = true
  demands x := ∃ h ∈ ["3gpp-sbi-binding", "3gpp-sbi-consumer-info"], has (x.parameters h) "callback-uri-prefix" = true
  respected := fullSubscription
  broken := { sender := anAmf, request := aPost, facts := [.givesCallback "https://a.example/abc/n"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prefixMayBeGiven.watch : Watch prefixMayBeGiven where read := inMessages fun x => [x]

/-- A choice that an NF makes for a whole system: whether it is unlike all that was there before it.
From: 29.500 5.2.3.2.6, 29.500 5.2.3.3.7 -/
structure IdentityGiven where
  unique : Bool
deriving DecidableEq
/-- The authority of a callback URI and callback-uri-prefix identify one consumer service instance. -/
abbrev prefixIdentifiesOneInstance : Rule IdentityGiven where
  sources := [⟨"29.500", "5.2.3.2.6"⟩, ⟨"29.500", "5.2.3.3.7"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies _ := True
  demands x := x.unique = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prefixIdentifiesOneInstance.watch : Watch prefixIdentifiesOneInstance where read := inActs fun _ a => match a with | .callbackPrefix _ b => [⟨b⟩] | _ => []

/-- A group identifier that an NF allocates was not allocated before, by any NF. -/
abbrev groupIdIsUnique : Rule IdentityGiven where
  sources := [⟨"29.500", "5.2.3.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies _ := True
  demands x := x.unique = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupIdIsUnique.watch : Watch groupIdIsUnique where read := inActs fun s a => match a with | .allocatesGroup g => [⟨(s.before.groups.get? (textKey [g])).isNone⟩] | _ => []

/-! ## How an indication is used -/

/-- The message of an exchange that a node received: the request if it is the server, otherwise the response, with what its sender knew. -/
def SbiStep.received (s : SbiStep) (e : Nat) : Option (List (String × String)) := (s.exchange? e).bind fun x => if x.client == s.node then x.response.map (·.headers) else some x.request.headers

/-- A resource or session context of an NF that has received a Binding Indication: whether it now uses this indication for the context.
From: 29.500 5.2.3.2.6 -/
structure Rebinding where
  parameters : List Parameter
  context : SbiContext
  uses : Bool
deriving DecidableEq
/-- One of the parameters that designate contexts designates this one. -/
def Rebinding.concerned (x : Rebinding) : Bool :=
  let named (name value : String) := value != "" && ((valuesOf x.parameters name).map percentDecode).any (sameText value)
  ((valuesOf x.parameters "uribase").map percentDecode).any (startsWith x.context.uri) || named "oldnfinst" x.context.servedBy.nfInstance || named "oldservset" x.context.servedBy.serviceSet
    || named "oldservinst" x.context.servedBy.serviceInstance || named "guami" x.context.guami || named "oldgroupid" x.context.group

/-- An updated Binding Indication is used from then on for all the contexts that it designates: by uribase, the common beginning of their URIs; by oldnfinst, oldservset or oldservinst, what serves them now; by guami; by oldgroupid, their group. -/
abbrev updateAppliesToAllContexts : Rule Rebinding where
  sources := [⟨"29.500", "5.2.3.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.concerned = true
  demands x := x.uses = true
  respected := ⟨parsed "bl=nf-instance; nfinst=b; group=true; oldnfinst=a", { servedBy := { nfInstance := "a" } }, true⟩
  broken := ⟨parsed "bl=nf-instance; nfinst=b; group=true; uribase=http%3A%2F%2Fa%2Fx", { uri := "http://a/x/1" }, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateAppliesToAllContexts.watch : Watch updateAppliesToAllContexts where read := inActs fun s a => match a with | .rebinds e c b => (((s.received e).map (bindingsIn · "3gpp-sbi-binding")).getD []).map (⟨·, c, b⟩) | _ => []

/-- Another entity that an NF takes when the preferred one of a Binding Indication is not reachable.
From: 29.500 5.2.3.2.6 -/
structure Reselection where
  parameters : List Parameter
  chosen : String
  within : List String
  supportsBackup : Bool
deriving DecidableEq

/-- When the preferred binding entity is not reachable, the NF or NF service instance of backupnf is used, if this parameter is supported. -/
abbrev backupNfIsUsed : Rule Reselection where
  sources := [⟨"29.500", "5.2.3.2.5"⟩, ⟨"29.500", "5.2.3.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := has x.parameters "backupnf" = true ∧ x.supportsBackup = true
  demands x := x.chosen ∈ valuesOf x.parameters "backupnf"
  respected := ⟨parsed "bl=nfservice-instance; nfservinst=xyz; nfinst=a; no-redundancy=true; backupnf=b", "b", [], true⟩
  broken := ⟨parsed "bl=nf-instance; nfinst=a; backupnf=b", "c", [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def backupNfIsUsed.watch : Watch backupNfIsUsed where read := inActs fun s a => match a with | .reselects e c w b => (((s.received e).map (bindingsIn · "3gpp-sbi-binding")).getD []).map (⟨·, c, w, b⟩) | _ => []

/-- With no-redundancy, nfserviceset and nfinst only identify the NF service instance: no other instance is looked for in this set or this NF. -/
abbrev exclusiveBindingIsNoChoice : Rule Reselection where
  sources := [⟨"29.500", "5.2.3.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := has x.parameters "no-redundancy" = true
  demands x := ∀ i ∈ x.within, i ∉ valuesOf x.parameters "nfserviceset" ++ valuesOf x.parameters "nfinst"
  respected := ⟨parsed "bl=nfservice-instance; nfservinst=xyz; nfinst=a; no-redundancy=true; backupnf=b", "b", [], true⟩
  broken := ⟨parsed "bl=nfservice-instance; nfservinst=xyz; nfinst=a; no-redundancy=true", "abc", ["a"], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exclusiveBindingIsNoChoice.watch : Watch exclusiveBindingIsNoChoice where read := inActs fun s a => match a with | .reselects e c w b => (((s.received e).map (bindingsIn · "3gpp-sbi-binding")).getD []).map (⟨·, c, w, b⟩) | _ => []

/-- A request that targets a resource given with no-redundancy has no Routing Binding Indication. -/
abbrev exclusiveTargetHasNoRoutingBinding : Rule SbiSent where
  sources := [⟨"29.500", "5.2.3.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.isRequest = true ∧ SbiFact.exclusive ∈ x.facts
  demands x := x.hasHeader "3gpp-sbi-routing-binding" = false
  respected := fullSubscription
  broken := { sender := anAmf, request := aGet [("3gpp-sbi-routing-binding", "bl=nf-set; nfset=s")], facts := [.exclusive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exclusiveTargetHasNoRoutingBinding.watch : Watch exclusiveTargetHasNoRoutingBinding where read := inMessages fun x => [x]

/-! ## Notifications without updated indication (29.500 5.2.3.3.15) -/

/-- A notification request for a subscription. `created`: the headers of the request that created the subscription. `target`: the callback URI to which it goes. `delegates`: the producer leaves the reselection of the consumer to the SCP.
From: 29.500 5.2.3.3.15, 29.500 5.2.3.2.1 -/
structure NotificationSent where
  created : List (String × String)
  target : String
  updated : Bool
  delegates : Bool
  headers : List (String × String)
deriving DecidableEq
def notificationsSent (s : SbiStep) : List NotificationSent := match s.message? with
  | none => []
  | some x => if !x.isCallbackRequest then [] else x.facts.filterMap fun
    | .forSubscription e => (s.exchange? e).map fun c =>
      { created := c.request.headers, target := "https://" ++ ((Http.header x.request.headers "host").getD "") ++ x.request.path.foldl (fun a s => a ++ "/" ++ s) "", updated := x.facts.contains .updatedBinding,
        delegates := routeOf x.facts == some .delegated && x.facts.contains .selectionAtScp, headers := x.headers }
    | _ => none
/-- 3gpp-Sbi-Binding-Indication-Notify-Restricted concerns this callback URI: all of them when it has no parameter. -/
def NotificationSent.restricted (x : NotificationSent) : Bool :=
  let ps := parametersIn x.created "3gpp-sbi-binding-indication-notify-restricted"
  !ps.isEmpty && (valuesOf ps "callback-root").all (fun r => startsWith x.target r) && (valuesOf ps "callback-uri-prefix").all fun p => beginsPath (afterAuthority x.target) p

def fullNotificationSent : NotificationSent :=
  ⟨[("3gpp-sbi-binding-indication-notify-restricted", "true"), ("3gpp-sbi-nrf-uri-callback", "nnrf-disc: \"https://nrf1/disc\"")], "https://a.example/n", true, true, [("3gpp-sbi-nrf-uri", "nnrf-disc: \"https://nrf1/disc\"")]⟩
/-- If the request that created the subscription had 3gpp-Sbi-Binding-Indication-Notify-Restricted, no updated Binding Indication is sent in its notifications: in those to the callback URI that callback-root and callback-uri-prefix identify, or in all if neither is there. -/
abbrev restrictedNotificationHasNoBinding : Rule NotificationSent where
  sources := [⟨"29.500", "5.2.3.3.1"⟩, ⟨"29.500", "5.2.3.3.15"⟩, ⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.restricted = true ∧ x.updated = true
  demands x := (headerIn x.headers "3gpp-sbi-binding").isNone = true
  respected := fullNotificationSent
  broken := ⟨[("3gpp-sbi-binding-indication-notify-restricted", "true;callback-root=\"https://a.example\"")], "https://a.example/n", true, false, [("3gpp-sbi-binding", "bl=nf-set; nfset=s")]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictedNotificationHasNoBinding.watch : Watch restrictedNotificationHasNoBinding where read := observe notificationsSent

/-- The same notification requests, with indirect communication of both kinds: a producer also leaves the reselection of the consumer to the SCP without delegated discovery. -/
def notificationsLeftToTheScp (s : SbiStep) : List NotificationSent := match s.message? with
  | none => []
  | some x => (notificationsSent s).map fun n => { n with delegates := isIndirect x.facts && (x.facts.contains .selectionAtScp || x.facts.contains (.holds .delegatesReselection true)) }

/-- If the NF service producer delegates the reselection of the NF service consumer to the SCP, with or without delegated discovery, its notification requests have 3gpp-Sbi-Nrf-Uri with the NRF URI received in 3gpp-Sbi-Nrf-Uri-Callback. -/
abbrev producerGivesTheNrfOfTheConsumer : Rule NotificationSent where
  sources := [⟨"29.500", "5.2.3.2.1"⟩, ⟨"29.500", "6.10.7"⟩]
  strength := .should
  actors := ["NF service producer"]
  applies x := x.delegates = true ∧ (headerIn x.created "3gpp-sbi-nrf-uri-callback").isSome = true
  demands x := ∀ p ∈ parametersIn x.created "3gpp-sbi-nrf-uri-callback", p ∈ parametersIn x.headers "3gpp-sbi-nrf-uri"
  respected := fullNotificationSent
  broken := ⟨[("3gpp-sbi-nrf-uri-callback", "nnrf-disc: \"https://nrf1/disc\"")], "https://a.example/n", false, true, []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerGivesTheNrfOfTheConsumer.watch : Watch producerGivesTheNrfOfTheConsumer where read := observe notificationsLeftToTheScp

/-- When a subscription gives several callback URIs, 3gpp-Sbi-Binding-Indication-Notify-Restricted may have callback-root or callback-uri-prefix to identify the one that is restricted. -/
abbrev restrictionMayNameTheCallback : Rule SbiSent where
  sources := [⟨"29.500", "5.2.3.3.15"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.isServiceRequest = true ∧ SbiFact.createsSubscription ∈ x.facts ∧ 1 < (x.facts.filter fun | .givesCallback _ => true | _ => false).length ∧ x.hasHeader "3gpp-sbi-binding-indication-notify-restricted" = true
  demands x := ∃ p ∈ x.parameters "3gpp-sbi-binding-indication-notify-restricted", p.1 ∈ ["callback-root", "callback-uri-prefix"]
  respected := fullSubscription
  broken := { sender := anAmf, request := aPost [("3gpp-sbi-binding-indication-notify-restricted", "true")], facts := [.createsSubscription, .givesCallback "https://a.example/abc", .givesCallback "https://b.example"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictionMayNameTheCallback.watch : Watch restrictionMayNameTheCallback where read := inMessages fun x => [x]

/-! ## What the absence of a parameter means -/

/-- A parameter that a header does not have, beside those that it has, and what the receiver understands. `all`: everything of that kind. `onlyWhereScoped`: the meaning holds only in the messages where a Binding Indication may carry a scope (`HeaderRead.scopeDefined`).
From: 29.500 5.2.3.2.6, 29.500 5.2.3.2.12, 29.500 5.2.3.3.10, 29.500 5.2.3.3.15 -/
structure AbsenceMeaning where
  header : String
  present : List Parameter
  missing : List String
  thing : String
  means : List String
  onlyWhereScoped : Bool := false
deriving DecidableEq
/-- * No scope in a Binding Indication: "callback", but only in a request that is not a notification or callback request, and in the response to a notification or a callback. No servname with the scope "other-service": all the services of the consumer.
* No oauth2-requested-services: nothing is said about authorization.
* No reselection in 3gpp-Sbi-Selection-Info: "false".
* Neither callback-root nor callback-uri-prefix in the restriction: all the notifications of the subscription. -/
def absences : List AbsenceMeaning := [
  { header := "3gpp-sbi-binding", present := [], missing := ["scope"], thing := "binding scope", means := ["callback"], onlyWhereScoped := true },
  { header := "3gpp-sbi-binding", present := [("scope", "other-service")], missing := ["servname"], thing := "bound service", means := ["all"] },
  { header := "3gpp-sbi-nrf-uri", present := [], missing := ["oauth2-requested-services"], thing := "NRF service that requires authorization", means := [] },
  { header := "3gpp-sbi-selection-info", present := [], missing := ["reselection"], thing := "reselection asked", means := ["false"] },
  { header := "3gpp-sbi-binding-indication-notify-restricted", present := [], missing := ["callback-root", "callback-uri-prefix"], thing := "restricted notifications", means := ["all"] }]
/-- What a node takes a header with one element to say about one thing. `scopeDefined`: the header came in a request that is not a notification or callback request, or in the response to a notification or a callback; elsewhere the text gives no meaning to a missing scope.
From: 29.500 5.2.3.2.6, 29.500 5.2.3.2.12, 29.500 5.2.3.3.10, 29.500 5.2.3.3.15 -/
structure HeaderRead where
  headers : List (String × String)
  thing : String
  understood : List String
  scopeDefined : Bool := true
deriving DecidableEq
def HeaderRead.absent (x : HeaderRead) : List AbsenceMeaning := absences.filter fun a => a.thing == x.thing && (!a.onlyWhereScoped || x.scopeDefined) && match (headerIn x.headers a.header).map elementsOf with
  | some [ps] => a.present.all ps.contains && a.missing.all fun n => !has ps n
  | _ => false
/-- The receiver understands the absence of these parameters as the text says (`absences`). -/
abbrev absencesAreUnderstood : Rule HeaderRead where
  sources := [⟨"29.500", "5.2.3.2.6"⟩, ⟨"29.500", "5.2.3.2.12"⟩, ⟨"29.500", "5.2.3.3.10"⟩, ⟨"29.500", "5.2.3.3.15"⟩, ⟨"29.500", "6.12.1"⟩, ⟨"29.500", "6.12.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.absent ≠ []
  demands x := ∀ a ∈ x.absent, x.understood = a.means
  respected := { headers := [("3gpp-sbi-binding", "bl=nf-set; nfset=s")], thing := "binding scope", understood := ["callback"] }
  broken := { headers := [("3gpp-sbi-binding", "bl=nf-set; nfset=s; scope=other-service")], thing := "bound service", understood := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
/-- Whether a header received in this exchange came where a missing scope has a meaning: in a request that is not for a notification or a callback, or in the response to one. -/
def SbiStep.receivedScoped (s : SbiStep) (e : Nat) : Bool := (s.exchange? e).any fun x => if x.client == s.node then isCallback x.facts else !isCallback x.facts
def absencesAreUnderstood.watch : Watch absencesAreUnderstood where read := inActs fun s a => match a with | .understands e t v => ((s.received e).map fun h => { headers := h, thing := t, understood := v, scopeDefined := s.receivedScoped e }).toList | _ => []

end FiveG.Sbi
