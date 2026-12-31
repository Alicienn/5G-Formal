import FiveG.Nssf.Types

/-! What a consumer asks of the NSSelection service: which parameters and attributes the request has in each procedure, and what they say (29.531 5.2.2.2, 6.1.3.2.3.1, 6.1.6.2). -/
namespace FiveG.Nssf
open FiveG.Sbi
open FiveG.Nrf (textAt elementsAt isTrue)

/-! ## Reading the request -/

def registrationInfo {a : String} (x : NssfSent a) : Json := sliceRequest x.query "slice-info-request-for-registration"
def updateInfo {a : String} (x : NssfSent a) : Json := sliceRequest x.query "slice-info-request-for-ue-cu"
def sessionInfo {a : String} (x : NssfSent a) : Json := sliceRequest x.query "slice-info-request-for-pdu-session"
/-- What is asked for a registration, a handover or a UE configuration update: these have the same attributes in part. -/
def selectionInfo {a : String} (x : NssfSent a) : Json := if x.query.has "slice-info-request-for-ue-cu" then updateInfo x else registrationInfo x
/-- A registration in progress, of whatever kind. -/
def isRegistering {a : String} (x : NssfSent a) : Bool := [NssfCondition.duringInitialRegistration, .duringMobilityRegistration, .duringIdleMobilityFromEps].any x.is
def isHandover {a : String} (x : NssfSent a) : Bool := x.is .duringHandoverFromEps || x.is .duringHandoverIn5gs
/-- One of these circumstances holds; `some false` if it is known that none does. -/
def oneHolds {a : String} (x : NssfSent a) (l : List NssfCondition) : Option Bool := if l.any x.is then some true else if l.all x.isNot then some false else none
def networkOf (j : Json) : String := (textAt j "mcc").getD "" ++ "-" ++ (textAt j "mnc").getD ""

/-! ## Who asks -/

/-- The NF type and the NF instance that a request gives as its consumer, each with what it is in truth. In the request for slice information: the parameters `nf-type` and `nf-id`. In a request on availability information: the identity in the URI. In the creation of a subscription: `amfId`, and `nfType` and `nfId` for the replacement of slices. -/
def consumerNamed {a : String} (x : NssfSent a) : List (String × String) :=
  let me := x.sent.sender; let given (j : Json) (n v : String) : List (String × String) := (j.values n).map fun t => ((t.string?).getD "", v)
  match x.op with
  | some .getSliceInformation => given x.query "nf-type" me.nfType ++ given x.query "nf-id" me.instanceId
  | some .putAvailability | some .patchAvailability | some .deleteAvailability => [(x.request.path.getLast?.getD "", me.instanceId)]
  | some .subscribeToEvents => given x.json "amfId" me.instanceId ++ (x.json.values "nsrpSubscribeInfo").flatMap fun j => given j "nfType" me.nfType ++ given j "nfId" me.instanceId
  | _ => []

/-- Where a request says who the consumer is, it gives the NF type and the NF instance ID of its sender (`consumerNamed`): as parameters of a request for slice information, as the NF whose availability information is written or deleted, as creator of a subscription, and as consumer of the replacement of slices. -/
abbrev requestNamesItsConsumer : Rule (NssfSent "consumer named in a request") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "5.2.2.2.4"⟩, ⟨"29.531", "5.2.2.2.5"⟩, ⟨"29.531", "5.2.2.2.6"⟩, ⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "5.3.2.6.1"⟩,
    ⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.2.3.2.2"⟩, ⟨"29.531", "6.2.6.2.8"⟩, ⟨"29.531", "6.2.6.2.11"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest = true ∧ x.byNf = true ∧ x.sent.originates = true ∧ x.sent.sender.instanceId ≠ "" ∧ consumerNamed x ≠ []
  demands x := ∀ p ∈ consumerNamed x, sameText p.1 p.2 = true
  respected := { sent := sliceAsk [] }
  broken := { sent := { sliceAsk [] with sender := homeNssf } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestNamesItsConsumer.watch : Watch requestNamesItsConsumer where read := nssfMessages "consumer named in a request"

/-! ## Parameters of the query -/

/-- The parameters that the request for slice information has to have in its procedure. -/
def dueParameters {a : String} (x : NssfSent a) : List String :=
  (if x.is .toServingNssf && (isRegistering x || x.is .duringHandoverFromEps || x.is .indirectSharing) then ["slice-info-request-for-registration"] else []) ++
  (if x.is .duringPduSession then ["slice-info-request-for-pdu-session"] else []) ++
  (if x.is .duringConfigurationUpdate then ["slice-info-request-for-ue-cu"] else []) ++
  (if x.is .duringPdnConnection then ["slice-info-request-for-pdn-connection", "home-plmn-id"] else []) ++
  (if x.is .forOtherPurpose then ["slice-info-request-for-other-purpose"] else []) ++
  (if x.is .toServingNssf then ["tai"] else []) ++ (if x.is .toServingNssf && (x.is .roaming || x.is .indirectSharing) then ["home-plmn-id"] else [])

/-- A request for slice information has the parameter of the procedure in which it is sent (`dueParameters`): for a registration, also one that comes from EPS or one with Indirect Network Sharing, and for a handover from EPS over N26, towards an NSSF of the serving PLMN; for the establishment of a PDU session; for a UE configuration update; for the establishment of a PDN connection; for another purpose. Towards an NSSF of the serving PLMN it has the TAI, and the home PLMN if the UE is roaming or in the case of Indirect Network Sharing; for a PDN connection it has the home PLMN too. -/
abbrev procedureDecidesTheParameters : Rule (NssfSent "parameters of the procedure") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "5.2.2.2.4"⟩, ⟨"29.531", "5.2.2.2.5"⟩, ⟨"29.531", "5.2.2.2.6"⟩, ⟨"29.531", "6.1.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getSliceInformation] = true ∧ dueParameters x ≠ []
  demands x := ∀ p ∈ dueParameters x, x.query.has p = true
  respected := { sent := sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":2}}]}"), ("tai", "{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}"), ("home-plmn-id", "{\"mcc\":\"999\",\"mnc\":\"01\"}")], told := [(.duringInitialRegistration, true), (.toServingNssf, true), (.roaming, true)] }
  broken := { sent := sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")], told := [(.duringPduSession, true), (.toServingNssf, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def procedureDecidesTheParameters.watch : Watch procedureDecidesTheParameters where read := nssfMessages "parameters of the procedure"

/-! ## Attributes that a condition asks for -/

/-- The attributes that the slice information in the request has to have, with the value that holds them. -/
def dueInRequest {a : String} (x : NssfSent a) : List (Json × String) :=
  let registration := registrationInfo x; let update := updateInfo x
  let native := x.is .duringInitialRegistration || (x.is .duringMobilityRegistration && x.is .nativeGuti)
  let capabilities (j : Json) : List (Json × String) := (if x.is .ueSupportsNssrg && x.is .toServingNssf then [(j, "ueSupNssrgInd")] else []) ++ if x.is .ueSupportsNsag then [(j, "nsagSupported")] else []
  (if !x.query.has "slice-info-request-for-registration" then [] else
    (if x.is .duringInitialRegistration || x.is .duringMobilityRegistration then [(registration, "subscribedNssai")] else []) ++
    (if native && x.is .allowedKnownHere then [(registration, "allowedNssaiCurrentAccess")] else []) ++
    (if native && x.is .registeredThere && x.is .allowedKnownThere then [(registration, "allowedNssaiOtherAccess")] else []) ++
    (if isTrue registration "requestMapping" then [(registration, "sNssaiForMapping")] else []) ++
    (if x.is .defaultConfiguredIndicated || x.is .subscriptionChanged then [(registration, "defaultConfiguredSnssaiInd")] else []) ++ capabilities registration) ++
  (if !x.query.has "slice-info-request-for-ue-cu" then [] else
    [(update, "subscribedNssai")] ++ capabilities update ++ (if x.is .allSlicesAsked && isFalse update "ueSupNssrgInd" then [(update, "suppressNssrgInd")] else []) ++
    (if x.is .redirectionNeeded && !(x.known "S-NSSAI rejected in the registration area").isEmpty then [(update, "rejectedNssaiRa")] else [])) ++
  (if x.query.has "slice-info-request-for-pdu-session" && x.is .homeRouted && x.is .toServingNssf then [(sessionInfo x, "homeSnssai")] else [])

/-- The slice information in a request has its conditional attributes when their condition holds (`dueInRequest`). For a registration: the subscribed S-NSSAIs, in an initial or mobility registration in 5GS; the Allowed NSSAI of the access in use if the AMF has one, and that of the other access if the UE was registered over it and the AMF has one, both only in an initial registration or in a mobility registration with a native 5G-GUTI; the S-NSSAIs to map if a mapping is requested; the indication for a default Configured NSSAI if the UE gave it or if the subscription to slices changed. For a UE configuration update: the subscribed S-NSSAIs; the rejected S-NSSAIs of the registration area when the UE is to be redirected; the request of the UDM for all slices when the UE does not support NSSRG. For both: that the UE supports NSSRG, towards an NSSF of the serving PLMN, or NSAG. For a home routed PDU session, towards the NSSF of the serving PLMN: the S-NSSAI of the HPLMN. -/
abbrev conditionalSliceAttributesAreGiven : Rule (NssfSent "conditional attributes of a request") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "5.2.2.2.4"⟩, ⟨"29.531", "6.1.6.2.10"⟩, ⟨"29.531", "6.1.6.2.11"⟩, ⟨"29.531", "6.1.6.2.13"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getSliceInformation] = true ∧ dueInRequest x ≠ []
  demands x := ∀ p ∈ dueInRequest x, p.1.has p.2 = true
  respected := { sent := sliceAsk [("slice-info-request-for-registration", "{\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}],\"requestedNssai\":[{\"sst\":1}],\"nsagSupported\":true}")], told := [(.duringInitialRegistration, true), (.ueSupportsNsag, true)] }
  broken := { sent := sliceAsk [("slice-info-request-for-registration", "{\"requestMapping\":true}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionalSliceAttributesAreGiven.watch : Watch conditionalSliceAttributesAreGiven where read := nssfMessages "conditional attributes of a request"

/-- An AMF that wants slice selection information in a registration gives in the parameter for registrations at least one of these: the Requested NSSAI with the subscribed S-NSSAIs, whether the UE supports NSSRG, the request of the UDM for all slices, whether the UE supports NSAG. -/
abbrev selectionRequestSaysSomething : Rule (NssfSent "content of a slice selection request") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.asksFor [.getSliceInformation] = true ∧ x.is .wantsSliceSelection = true ∧ x.is .duringConfigurationUpdate = false
  demands x := let j := registrationInfo x; (j.has "requestedNssai" && j.has "subscribedNssai") = true ∨ ["ueSupNssrgInd", "suppressNssrgInd", "nsagSupported"].any j.has = true
  respected := { sent := sliceAsk [("slice-info-request-for-registration", "{\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}],\"requestedNssai\":[{\"sst\":1}]}")], told := [(.wantsSliceSelection, true)] }
  broken := { sent := sliceAsk [("slice-info-request-for-registration", "{\"defaultConfiguredSnssaiInd\":true}")], told := [(.wantsSliceSelection, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionRequestSaysSomething.watch : Watch selectionRequestSaysSomething where read := nssfMessages "content of a slice selection request"

/-- An AMF that wants the mapping of S-NSSAIs gives in the parameter for registrations the S-NSSAIs to map and `requestMapping` set to true. -/
abbrev mappingRequestHasBothParts : Rule (NssfSent "content of a slice mapping request") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "6.1.6.2.10"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.asksFor [.getSliceInformation] = true ∧ x.is .wantsSliceMapping = true
  demands x := (elementsAt (registrationInfo x) "sNssaiForMapping").isEmpty = false ∧ isTrue (registrationInfo x) "requestMapping" = true
  respected := { sent := sliceAsk [("slice-info-request-for-registration", "{\"sNssaiForMapping\":[{\"sst\":2}],\"requestMapping\":true}")], told := [(.wantsSliceMapping, true)] }
  broken := { sent := sliceAsk [("slice-info-request-for-registration", "{\"sNssaiForMapping\":[{\"sst\":2}]}")], told := [(.wantsSliceMapping, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingRequestHasBothParts.watch : Watch mappingRequestHasBothParts where read := nssfMessages "content of a slice mapping request"

/-! ## Attributes that a condition allows -/

/-- An optional attribute of the slice information in a request: whether it is there, and whether its condition holds, `none` if this is not known. -/
def optionalInRequest {a : String} (x : NssfSent a) : List (Bool × Option Bool) :=
  let registration := registrationInfo x; let update := updateInfo x
  let allSlices (j : Json) : Bool × Option Bool := (isTrue j "suppressNssrgInd", some (isFalse j "ueSupNssrgInd"))
  let mapping : Option Bool := if isHandover x then some true else if x.is .indirectSharing then none else if isRegistering x then nssfSays x.told .roaming else none
  (if !x.query.has "slice-info-request-for-registration" then [] else [
    (registration.has "subscribedNssai", if isHandover x || x.is .duringIdleMobilityFromEps then some true else none), (registration.has "mappingOfNssai", mapping), (registration.has "requestedNssai", some true), allSlices registration,
    (registration.has "requestMapping", oneHolds x [.duringIdleMobilityFromEps, .duringHandoverFromEps, .duringMobilityRegistration, .duringHandoverIn5gs, .indirectSharing])]) ++
  (if !x.query.has "slice-info-request-for-ue-cu" then [] else [
    (update.has "allowedNssaiCurrentAccess", some true), (update.has "allowedNssaiOtherAccess", some true), (update.has "requestedNssai", some true), allSlices update, (update.has "mappingOfNssai", nssfSays x.told .roaming),
    (update.has "defaultConfiguredSnssaiInd", oneHolds x [.defaultConfiguredIndicated, .subscriptionChanged]), (update.has "rejectedNssaiRa", nssfSays x.told .redirectionNeeded)])

/-- The slice information in a request may have its optional attributes (`optionalInRequest`). For a registration or a handover: the subscribed S-NSSAIs also in a handover or in a mobility registration from EPS; the mapping of S-NSSAIs, in a registration of a roaming UE or in a handover; the Requested NSSAI; `requestMapping`, in a mobility registration, in a handover, or with Indirect Network Sharing. For a UE configuration update: the Allowed NSSAI of either access; the Requested NSSAI of the last registration; the mapping, for a roaming UE; the indication for a default Configured NSSAI, if the UE gave it or if the subscription to slices changed; the rejected S-NSSAIs of the registration area, when the UE is to be redirected. For both: `suppressNssrgInd` set to true, with `ueSupNssrgInd` set to false. -/
abbrev optionalSliceAttributesMayBeGiven : Rule (NssfSent "optional attributes of a request") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.4"⟩, ⟨"29.531", "6.1.6.2.10"⟩, ⟨"29.531", "6.1.6.2.13"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getSliceInformation] = true ∧ ∃ p ∈ optionalInRequest x, p.2 = some true
  demands x := ∃ p ∈ optionalInRequest x, p.2 = some true ∧ p.1 = true
  respected := { sent := sliceAsk [("slice-info-request-for-ue-cu", "{\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}],\"ueSupNssrgInd\":false,\"suppressNssrgInd\":true}")] }
  broken := { sent := sliceAsk [("slice-info-request-for-ue-cu", "{\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}]}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalSliceAttributesMayBeGiven.watch : Watch optionalSliceAttributesMayBeGiven where read := nssfMessages "optional attributes of a request"

/-- The slice information in a request does not have an optional attribute whose condition does not hold (`optionalInRequest`): no mapping of S-NSSAIs in the registration or the configuration update of a UE that does not roam; no `requestMapping` outside mobility registrations, handovers and Indirect Network Sharing; no `suppressNssrgInd` set to true unless `ueSupNssrgInd` is false; in a UE configuration update, no indication for a default Configured NSSAI without the indication of the UE or a change of the subscription, and no rejected S-NSSAIs if the UE is not to be redirected. -/
abbrev optionalSliceAttributesStayInTheirCase : Rule (NssfSent "optional attributes out of their case") where
  sources := [⟨"29.531", "6.1.6.2.10"⟩, ⟨"29.531", "6.1.6.2.13"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getSliceInformation] = true ∧ ∃ p ∈ optionalInRequest x, p.2 = some false
  demands x := ∀ p ∈ optionalInRequest x, p.2 = some false → p.1 = false
  respected := { sent := sliceAsk [("slice-info-request-for-ue-cu", "{\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}]}")], told := [(.roaming, false)] }
  broken := { sent := sliceAsk [("slice-info-request-for-ue-cu", "{\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}}],\"ueSupNssrgInd\":true,\"suppressNssrgInd\":true}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalSliceAttributesStayInTheirCase.watch : Watch optionalSliceAttributesStayInTheirCase where read := nssfMessages "optional attributes out of their case"

/-! ## What the attributes say -/

/-- The attributes of the request with slices, networks, areas and access types: the texts that each has, if it is there, and what the consumer knows them to be (the things of `FiveG/Nssf/Events.lean`). -/
def sliceRequestTexts {a : String} (x : NssfSent a) : List (Option (List String) × String) :=
  let info := selectionInfo x; let subscribed := elementsAt info "subscribedNssai"
  let slice (j : Json) (n : String) : List String := (j.values n).map snssaiKey
  let given (j : Json) (n : String) (l : List String) : Option (List String) := if j.has n then some l else none
  let allowed (n : String) : List String := (elementsAt (sliceRequest info n) "allowedSnssaiList").flatMap (slice · "allowedSnssai")
  let access (n : String) : List String := (textAt (sliceRequest info n) "accessType").toList
  [(given info "subscribedNssai" (subscribed.flatMap (slice · "subscribedSnssai")), "subscribed S-NSSAI"), (given info "subscribedNssai" ((subscribed.filter (isTrue · "defaultIndication")).flatMap (slice · "subscribedSnssai")), "default subscribed S-NSSAI"),
    (given info "subscribedNssai" (subscribed.flatMap fun s => ((elementsAt s "subscribedNsSrgList").filterMap Json.string?).flatMap fun g => (slice s "subscribedSnssai").map (· ++ " in " ++ g)), "NSSRG of a subscribed S-NSSAI"),
    (given info "allowedNssaiCurrentAccess" (allowed "allowedNssaiCurrentAccess"), "S-NSSAI allowed over the current access"), (given info "allowedNssaiOtherAccess" (allowed "allowedNssaiOtherAccess"), "S-NSSAI allowed over the other access"),
    (given info "allowedNssaiCurrentAccess" (access "allowedNssaiCurrentAccess"), "current access type"), (given info "allowedNssaiOtherAccess" (access "allowedNssaiOtherAccess"), "other access type"),
    (given info "sNssaiForMapping" (snssaisAt info "sNssaiForMapping"), "S-NSSAI to map"), (given info "requestedNssai" (snssaisAt info "requestedNssai"), "S-NSSAI requested by the UE"),
    (given info "rejectedNssaiRa" (snssaisAt info "rejectedNssaiRa"), "S-NSSAI rejected in the registration area"),
    (given x.query "slice-info-request-for-pdn-connection" (snssaisAt x.query "slice-info-request-for-pdn-connection"), "subscribed S-NSSAI"),
    (given (sessionInfo x) "sNssai" (slice (sessionInfo x) "sNssai"), if x.is .toHomeNssf then "home S-NSSAI of the PDU session" else "S-NSSAI of the PDU session"),
    (given (sessionInfo x) "homeSnssai" (slice (sessionInfo x) "homeSnssai"), "home S-NSSAI of the PDU session"),
    (given x.query "home-plmn-id" ((x.query.values "home-plmn-id").map networkOf), "PLMN of the SUPI"), (given x.query "tai" ((x.query.values "tai").filterMap (textAt · "tac")), "TAC of the UE")]
/-- Those that can be compared: the attribute is there and the sender told what is true. -/
def comparable {a : String} (x : NssfSent a) (l : List (Option (List String) × String)) : List (List String × List String) := l.filterMap fun (g, t) => match g with
  | some v => if (x.known t).isEmpty then none else some (v, x.known t)
  | none => none

/-- What a request for slice information says is what the consumer knows (`sliceRequestTexts`), all of it and nothing else: the subscribed S-NSSAIs, those marked as default and their NSSRGs, also the list for a PDN connection; the Allowed NSSAI and the access type for the access in use and for the other one; the S-NSSAIs to map; those that the UE requested, as the serving PLMN uses them; the rejected ones of the registration area; the S-NSSAI of the PDU session, which towards the home NSSF is that of the HPLMN; the S-NSSAI of the HPLMN to which it maps; the PLMN of the SUPI and the tracking area where the UE is. -/
abbrev sliceRequestIsTrue : Rule (NssfSent "truth of a request for slice information") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "5.2.2.2.4"⟩, ⟨"29.531", "5.2.2.2.5"⟩, ⟨"29.531", "6.1.3.2.3.1"⟩, ⟨"29.531", "6.1.6.2.3"⟩, ⟨"29.531", "6.1.6.2.5"⟩,
    ⟨"29.531", "6.1.6.2.6"⟩, ⟨"29.531", "6.1.6.2.10"⟩, ⟨"29.531", "6.1.6.2.11"⟩, ⟨"29.531", "6.1.6.2.13"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getSliceInformation] = true ∧ comparable x (sliceRequestTexts x) ≠ []
  demands x := ∀ p ∈ comparable x (sliceRequestTexts x), sameSet p.1 p.2 = true
  respected := { sent := sliceAsk [("slice-info-request-for-registration", "{\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1},\"defaultIndication\":true},{\"subscribedSnssai\":{\"sst\":2,\"sd\":\"0000AB\"}}]}"), ("tai", "{\"plmnId\":{\"mcc\":\"123\",\"mnc\":\"45\"},\"tac\":\"0000a1\"}")] [.known "subscribed S-NSSAI" "1", .known "subscribed S-NSSAI" "2-0000ab", .known "default subscribed S-NSSAI" "1", .known "TAC of the UE" "0000a1"] }
  broken := { sent := sliceAsk [("slice-info-request-for-registration", "{\"subscribedNssai\":[{\"subscribedSnssai\":{\"sst\":1}},{\"subscribedSnssai\":{\"sst\":2}}]}")] [.known "default subscribed S-NSSAI" "1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceRequestIsTrue.watch : Watch sliceRequestIsTrue where read := nssfMessages "truth of a request for slice information"

/-- The roaming indication that suits the PDU session, when the sender knows it. -/
def roamingValue {a : String} (x : NssfSent a) : Option String := if x.isNot .roaming then some "NON_ROAMING" else if x.is .localBreakout then some "LOCAL_BREAKOUT" else if x.is .homeRouted then some "HOME_ROUTED_ROAMING" else none

/-- `roamingIndication` in the request for a PDU session says whether the UE does not roam, roams with a local breakout session, or roams with a home routed session. -/
abbrev roamingIsIndicated : Rule (NssfSent "roaming indication") where
  sources := [⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "6.1.6.2.11"⟩, ⟨"29.531", "6.1.6.3.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getSliceInformation] = true ∧ x.query.has "slice-info-request-for-pdu-session" = true ∧ roamingValue x ≠ none
  demands x := textAt (sessionInfo x) "roamingIndication" = roamingValue x
  respected := { sent := sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"HOME_ROUTED_ROAMING\",\"homeSnssai\":{\"sst\":2}}")], told := [(.roaming, true), (.homeRouted, true)] }
  broken := { sent := sliceAsk [("slice-info-request-for-pdu-session", "{\"sNssai\":{\"sst\":1},\"roamingIndication\":\"NON_ROAMING\"}")], told := [(.roaming, true), (.localBreakout, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def roamingIsIndicated.watch : Watch roamingIsIndicated where read := nssfMessages "roaming indication"

/-- The indications in the slice information, each with what the consumer knows. -/
def indicationsGiven {a : String} (x : NssfSent a) : List (Bool × Bool) := [("ueSupNssrgInd", NssfCondition.ueSupportsNssrg), ("suppressNssrgInd", .allSlicesAsked), ("nsagSupported", .ueSupportsNsag)].filterMap fun (n, c) =>
  match (selectionInfo x).values n, nssfSays x.told c with | [.bool b], some k => some (b, k) | _, _ => none

/-- For a registration or a UE configuration update, the indications have the value of what they indicate: `ueSupNssrgInd` is true if the UE supports NSSRG and false if it does not, `suppressNssrgInd` is true if the UDM asks for all the subscribed S-NSSAIs and false if it does not, `nsagSupported` is true if the UE supports NSAG and false if it does not. -/
abbrev indicationsAreTrue : Rule (NssfSent "indications on the UE") where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.4"⟩, ⟨"29.531", "6.1.6.2.10"⟩, ⟨"29.531", "6.1.6.2.13"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getSliceInformation] = true ∧ indicationsGiven x ≠ []
  demands x := ∀ p ∈ indicationsGiven x, p.1 = p.2
  respected := { sent := sliceAsk [("slice-info-request-for-registration", "{\"ueSupNssrgInd\":true,\"nsagSupported\":false}")], told := [(.ueSupportsNssrg, true), (.ueSupportsNsag, false)] }
  broken := { sent := sliceAsk [("slice-info-request-for-registration", "{\"nsagSupported\":true}")], told := [(.ueSupportsNsag, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicationsAreTrue.watch : Watch indicationsAreTrue where read := nssfMessages "indications on the UE"

/-- The S-NSSAIs of the request for which its `mappingOfNssai` has to give the mapping: the requested ones and, in a registration or a configuration update, the allowed ones of both accesses. -/
def slicesToMap {a : String} (x : NssfSent a) : List String :=
  let info := selectionInfo x; let allowed (n : String) : List String := (elementsAt (sliceRequest info n) "allowedSnssaiList").flatMap fun s => (s.values "allowedSnssai").map snssaiKey
  snssaisAt info "requestedNssai" ++ if isRegistering x || x.query.has "slice-info-request-for-ue-cu" then allowed "allowedNssaiCurrentAccess" ++ allowed "allowedNssaiOtherAccess" else []

/-- When a request has `mappingOfNssai`, it gives the S-NSSAI of the HPLMN for each S-NSSAI of the Requested NSSAI and, in a registration or in a UE configuration update, for each one of the Allowed NSSAIs of both accesses. -/
abbrev mappingCoversTheSlicesOfTheRequest : Rule (NssfSent "mapping in a request") where
  sources := [⟨"29.531", "6.1.6.2.10"⟩, ⟨"29.531", "6.1.6.2.13"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.getSliceInformation] = true ∧ (selectionInfo x).has "mappingOfNssai" = true
  demands x := ∀ s ∈ slicesToMap x, s ∈ (elementsAt (selectionInfo x) "mappingOfNssai").flatMap fun m => (m.values "servingSnssai").map snssaiKey
  respected := { sent := sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1}],\"mappingOfNssai\":[{\"servingSnssai\":{\"sst\":1},\"homeSnssai\":{\"sst\":2}}]}")] }
  broken := { sent := sliceAsk [("slice-info-request-for-registration", "{\"requestedNssai\":[{\"sst\":1},{\"sst\":3}],\"mappingOfNssai\":[{\"servingSnssai\":{\"sst\":1},\"homeSnssai\":{\"sst\":2}}]}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mappingCoversTheSlicesOfTheRequest.watch : Watch mappingCoversTheSlicesOfTheRequest where read := nssfMessages "mapping in a request"

end FiveG.Nssf
