import FiveG.Sbi.Load

/-! Credentials, NRF URIs, scopes, discovery factors, and the information that a request, a selection or a response carries (29.500 5.2.3.2.7, 5.2.3.2.11, 5.2.3.2.12, 5.2.3.2.16, 5.2.3.2.22, 5.2.3.3.8 to 5.2.3.3.14). -/
namespace FiveG.Sbi

/-- A token whose header names a certificate and whose claims are those of an AMF. -/
def anAssertion : String := "eyJhbGciOiJFUzI1NiIsIng1dSI6Imh0dHBzOi8vYS5leGFtcGxlL2MifQ.eyJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJpYXQiOjE3MDAwMDAwMDAsImV4cCI6MTcwMDAwMDYwMCwiYXVkIjpbIk5SRiIsIlVETSJdfQ.c2ln"
/-- The same one without x5u or x5c. -/
def assertionWithoutCertificate : String := "eyJhbGciOiJFUzI1NiJ9.eyJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJpYXQiOjE3MDAwMDAwMDAsImV4cCI6MTcwMDAwMDYwMCwiYXVkIjpbIk5SRiIsIlVETSJdfQ.c2ln"

/-! ## Client credentials assertions -/

/-- A client credentials assertion that an NF sends. `forSource`: in 3gpp-Sbi-Source-NF-Client-Credentials. The other fields are what the sender knew: the NF that the assertion is about, when it was issued, when it expires, and to which NF types it applies.
From: 29.500 5.2.3.2.11, 29.500 5.2.3.2.22
Also: CCA, ClientCredentialsAssertion -/
structure AssertionSent where
  token : String
  forSource : Bool := false
  subject : List String := []
  issued : List String := []
  expires : List String := []
  audience : List String := []
deriving DecidableEq
/-- The JSON value written by one of the three parts of the token. -/
def AssertionSent.part (x : AssertionSent) (i : Nat) : Json := (Json.read (unbase64 (((Http.pieces '.' x.token.toList [])[i]?).getD "").toList)).getD .null
def AssertionSent.head (x : AssertionSent) : Json := x.part 0
def AssertionSent.claims (x : AssertionSent) : Json := x.part 1
def assertionsSent (x : SbiSent) : List AssertionSent := if !x.originates then [] else [("3gpp-sbi-client-credentials", false), ("3gpp-sbi-source-nf-client-credentials", true)].filterMap fun (h, source) =>
  (x.header h).map (⟨·, source, if source then x.knows "represented NF instance" else [x.sender.instanceId].filter (· != ""), x.knows (if source then "issue of the source assertion" else "issue of the assertion"), x.knows (if source then "expiration of the source assertion" else "expiration of the assertion"), x.knows (if source then "audience of the source assertion" else "audience of the assertion")⟩)
/-- A claim, as a text. -/
def claimText : Json → String
  | .string s => s
  | .integer n => toString n
  | _ => ""

/-- A client credentials assertion is a signed JSON Web Token in the compact serialization: a JOSE header with x5u or x5c, the claims, and a signature. The claims are a JSON object with sub, an NF instance ID; iat and exp, integers; and aud, a list of at least one NF type. -/
abbrev assertionHasItsClaims : Rule AssertionSent where
  sources := [⟨"29.500", "5.2.3.2.11"⟩, ⟨"29.500", "5.2.3.2.22"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies _ := True
  demands x := jwt.accepts x.token = true ∧ (x.head.has "x5u" = true ∨ x.head.has "x5c" = true) ∧ x.claims.one "sub" (fun j => j.string?.any uuid.accepts) = true ∧ x.claims.one "iat" Json.isInteger = true ∧ x.claims.one "exp" Json.isInteger = true ∧
    x.claims.one "aud" (fun j => !j.items.isEmpty && j.items.all Json.isString) = true
  respected := { token := anAssertion, subject := [instanceA], issued := ["1700000000"], expires := ["1700000600"], audience := ["NRF", "UDM"] }
  broken := { token := assertionWithoutCertificate }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionHasItsClaims.watch : Watch assertionHasItsClaims where read := inMessages assertionsSent

/-- sub is the NF instance ID of the NF service consumer, or of the source NF in 3gpp-Sbi-Source-NF-Client-Credentials. iat is the time at which the token was issued, exp the time at which it expires. aud contains the NF type of the NF service producer, "NRF", or both, those to which the claims apply. -/
abbrev assertionTellsTheTruth : Rule AssertionSent where
  sources := [⟨"29.500", "5.2.3.2.11"⟩, ⟨"29.500", "5.2.3.2.22"⟩, ⟨"29.500", "6.7.5.1"⟩, ⟨"29.500", "6.7.5.2"⟩, ⟨"29.500", "6.7.5.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.subject ≠ [] ∨ x.issued ≠ [] ∨ x.expires ≠ [] ∨ x.audience ≠ []
  demands x := (∀ p ∈ [("sub", x.subject), ("iat", x.issued), ("exp", x.expires)], p.2 = [] ∨ ∀ v ∈ x.claims.values p.1, p.2.any (sameText (claimText v)) = true) ∧ (x.audience = [] ∨ ∀ l ∈ x.claims.values "aud", ∀ v ∈ l.items, claimText v ∈ x.audience)
  respected := { token := anAssertion, subject := [instanceA], issued := ["1700000000"], expires := ["1700000600"], audience := ["NRF", "UDM"] }
  broken := { token := anAssertion, subject := [instanceB] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionTellsTheTruth.watch : Watch assertionTellsTheTruth where read := inMessages assertionsSent

/-! ## NRF URIs -/

/-- The parameters of 3gpp-Sbi-Nrf-Uri in a message.
From: 29.500 5.2.3.2.12
Also: 3gpp-Sbi-Nrf-Uri header -/
structure NrfUrisSent where
  parameters : List Parameter
deriving DecidableEq
/-- If OAuth2 based authorization is required for NRF services, nnrf-oauth2 is there. -/
abbrev tokenServiceIsGiven : Rule NrfUrisSent where
  sources := [⟨"29.500", "5.2.3.2.12"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ∃ v ∈ valuesOf x.parameters "oauth2-requested-services", ampersands v ≠ []
  demands x := has x.parameters "nnrf-oauth2" = true
  respected := ⟨parsed "nnrf-disc: \"https://nrf1/nnrf-disc/v1\"; nnrf-oauth2: \"https://nrf1/oauth2\"; oauth2-requested-services: nnrf-disc"⟩
  broken := ⟨parsed "nnrf-disc: \"https://nrf1/nnrf-disc/v1\"; oauth2-requested-services: nnrf-disc"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenServiceIsGiven.watch : Watch tokenServiceIsGiven where read := inMessages fun x => if x.hasHeader "3gpp-sbi-nrf-uri" then [⟨x.parameters "3gpp-sbi-nrf-uri"⟩] else []

/-- A node requests an access token for NRF services at this URI, after a message with 3gpp-Sbi-Nrf-Uri.
From: 29.500 5.2.3.2.12 -/
structure TokenAsked where
  parameters : List Parameter
  uri : String
deriving DecidableEq
/-- When OAuth2 based authorization is required for NRF services, the access token is requested at the URI of nnrf-oauth2. -/
abbrev tokenIsAskedThere : Rule TokenAsked where
  sources := [⟨"29.500", "5.2.3.2.12"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := has x.parameters "oauth2-requested-services" = true ∧ has x.parameters "nnrf-oauth2" = true
  demands x := x.uri ∈ valuesOf x.parameters "nnrf-oauth2"
  respected := ⟨parsed "nnrf-oauth2: \"https://nrf1/oauth2\"; oauth2-requested-services: nnrf-disc", "https://nrf1/oauth2"⟩
  broken := ⟨parsed "nnrf-oauth2: \"https://nrf1/oauth2\"; oauth2-requested-services: nnrf-disc", "https://nrf2/oauth2"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tokenIsAskedThere.watch : Watch tokenIsAskedThere where read := inActs fun s a => match a with | .requestsToken e u => ((s.received e).map fun h => ⟨parametersIn h "3gpp-sbi-nrf-uri", u⟩).toList | _ => []

/-- The parameters of 3gpp-Sbi-Nrf-Uri-Callback in a request.
From: 29.500 5.2.3.2.20
Also: 3gpp-Sbi-Nrf-Uri-Callback header
Differs: FiveG.Sbi.NrfUrisSent, that is about the NRF to use for a request, and has other demands -/
structure ConsumerNrfSent where
  parameters : List Parameter
deriving DecidableEq
/-- 3gpp-Sbi-Nrf-Uri-Callback contains the URI of the NF discovery service of the NRF, nnrf-disc. -/
abbrev consumerNrfHasDiscovery : Rule ConsumerNrfSent where
  sources := [⟨"29.500", "5.2.3.2.20"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies _ := True
  demands x := has x.parameters "nnrf-disc" = true
  respected := ⟨parsed "nnrf-disc: \"https://nrf1/nnrf-disc/v1\"; nnrf-nfm: \"https://nrf1/nnrf-nfm/v1\""⟩
  broken := ⟨parsed "nnrf-nfm: \"https://nrf1/nnrf-nfm/v1\""⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerNrfHasDiscovery.watch : Watch consumerNrfHasDiscovery where read := inMessages fun x => if x.isRequest && x.hasHeader "3gpp-sbi-nrf-uri-callback" then [⟨x.parameters "3gpp-sbi-nrf-uri-callback"⟩] else []

/-- 3gpp-Sbi-Nrf-Uri-Callback may contain the URI of the NF management service of the NRF, nnrf-nfm, if it is available. -/
abbrev consumerNrfMayHaveManagement : Rule ConsumerNrfSent where
  sources := [⟨"29.500", "5.2.3.2.1"⟩, ⟨"29.500", "5.2.3.2.20"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies _ := True
  demands x := has x.parameters "nnrf-nfm" = true
  respected := ⟨parsed "nnrf-disc: \"https://nrf1/nnrf-disc/v1\"; nnrf-nfm: \"https://nrf1/nnrf-nfm/v1\""⟩
  broken := ⟨parsed "nnrf-disc: \"https://nrf1/nnrf-disc/v1\""⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerNrfMayHaveManagement.watch : Watch consumerNrfMayHaveManagement where read := inMessages fun x => if x.isRequest && x.hasHeader "3gpp-sbi-nrf-uri-callback" then [⟨x.parameters "3gpp-sbi-nrf-uri-callback"⟩] else []

/-! ## Information on the consumer -/

/-- One element of 3gpp-Sbi-Consumer-Info in a request.
From: 29.500 5.2.3.3.7
Also: 3gpp-Sbi-Consumer-Info header
Differs: FiveG.Sbi.NrfUrisSent, FiveG.Sbi.ConsumerNrfSent, that are about other headers -/
structure ConsumerInfoSent where
  element : List Parameter
deriving DecidableEq
/-- Beside the service and its major versions, 3gpp-Sbi-Consumer-Info may give for the service the supported features, the accepted content encodings for notifications, the callback roots inside the PLMN and between PLMNs, callback-uri-prefix, and that its sender is an intermediate NF. -/
abbrev consumerInfoMayHaveMore : Rule ConsumerInfoSent where
  sources := [⟨"29.500", "5.2.3.3.7"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies _ := True
  demands x := ∃ n ∈ ["supportedfeatures", "acceptencoding", "intraplmncallbackroot", "interplmncallbackroot", "callback-uri-prefix", "intermediate-nf"], has x.element n = true
  respected := ⟨parsed "service=namf-evts; apiversion=(1); supportedfeatures=1"⟩
  broken := ⟨parsed "service=namf-evts; apiversion=(1)"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerInfoMayHaveMore.watch : Watch consumerInfoMayHaveMore where read := inMessages fun x => if x.isRequest then (bindingsIn x.headers "3gpp-sbi-consumer-info").map (⟨·⟩) else []

/-! ## Scopes -/

/-- The scopes that a request indicates. `service`: the name of the service of the producer to which the request belongs. `resource`: the scope that the API defines for this resource and operation, if it does.
From: 29.500 5.2.3.2.16, 29.500 5.2.3.3.14 -/
structure ScopesSent where
  access : Option String
  other : Option String
  service : List String
  resource : List String
deriving DecidableEq
def scopeList (s : Option String) : List String := match s with | some s => Http.pieces ' ' s.toList [] | none => []

/-- 3gpp-Sbi-Access-Scope contains the name of the NF service to which the request belongs and, if the API defines one for this resource or operation, the additional scope. Case matters. -/
abbrev scopeNamesTheService : Rule ScopesSent where
  sources := [⟨"29.500", "5.2.3.2.16"⟩, ⟨"29.500", "6.10.11.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.access.isSome = true ∧ x.service ≠ []
  demands x := ∀ s ∈ x.service ++ x.resource, s ∈ scopeList x.access
  respected := ⟨some "nudm-uecm nudm-uecm:amf-registration:write", some "nudm-sdm nudm-sdm:am-data:read", ["nudm-uecm"], ["nudm-uecm:amf-registration:write"]⟩
  broken := ⟨some "nudm-uecm", none, ["nudm-uecm"], ["nudm-uecm:amf-registration:write"]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scopeNamesTheService.watch : Watch scopeNamesTheService where read := inMessages fun x => if x.isRequest && x.originates && (x.hasHeader "3gpp-sbi-access-scope" || x.hasHeader "3gpp-sbi-other-access-scopes") then [⟨x.header "3gpp-sbi-access-scope", x.header "3gpp-sbi-other-access-scopes", x.knows "service of the request", x.knows "scope of the resource"⟩] else []

/-- 3gpp-Sbi-Other-Access-Scopes contains one or more scopes that 3gpp-Sbi-Access-Scope does not already contain, and no other. -/
abbrev otherScopesAreOthers : Rule ScopesSent where
  sources := [⟨"29.500", "5.2.3.3.1"⟩, ⟨"29.500", "5.2.3.3.14"⟩, ⟨"29.500", "6.10.11.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.other.isSome = true
  demands x := ∀ s ∈ scopeList x.other, s ∉ scopeList x.access
  respected := ⟨some "nudm-uecm nudm-uecm:amf-registration:write", some "nudm-sdm nudm-sdm:am-data:read", ["nudm-uecm"], ["nudm-uecm:amf-registration:write"]⟩
  broken := ⟨some "nudm-uecm", some "nudm-uecm nudm-sdm", [], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherScopesAreOthers.watch : Watch otherScopesAreOthers where read := inMessages fun x => if x.isRequest && x.originates && (x.hasHeader "3gpp-sbi-access-scope" || x.hasHeader "3gpp-sbi-other-access-scopes") then [⟨x.header "3gpp-sbi-access-scope", x.header "3gpp-sbi-other-access-scopes", x.knows "service of the request", x.knows "scope of the resource"⟩] else []

/-! ## Discovery headers -/

/-- The discovery headers of a request that goes to an SCP by indirect communication. `parameters`: what comes after 3gpp-Sbi-Discovery- in their names, and their values. `factors`: the discovery factors that the sender has to convey.
From: 29.500 5.2.3.2.7
Also: 3gpp-Sbi-Discovery header -/
structure FactorsSent where
  parameters : List (String × String)
  factors : List (String × String)
deriving DecidableEq
def discoveryIn (headers : List (String × String)) : List (String × String) := (headers.filter (isDiscovery ·.1)).map fun h => (String.ofList (h.1.toList.drop 19), h.2)
def fullFactors : FactorsSent :=
  ⟨[("target-nf-type", "SMF"), ("requester-nf-type", "AMF"), ("snssais", "[{\"sst\": 1, \"sd\": \"A08923\"}]"), ("pdu-session-types", "IPV6,IPV4V6")], [("target-nf-type", "SMF"), ("snssais", "[{\"sst\": 1, \"sd\": \"A08923\"}]")]⟩

/-- In indirect communication, each NF service discovery factor is conveyed to the SCP, or to the next SCP, in a header named "3gpp-Sbi-Discovery-" and the name of the discovery parameter, with the value of this parameter. -/
abbrev factorsAreConveyed : Rule FactorsSent where
  sources := [⟨"29.500", "5.2.3.2.7"⟩, ⟨"29.500", "6.10.3.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.factors ≠ []
  demands x := ∀ f ∈ x.factors, f ∈ x.parameters
  respected := fullFactors
  broken := ⟨[("target-nf-type", "SMF")], [("target-nf-type", "SMF"), ("dnn", "internet")]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def factorsAreConveyed.watch : Watch factorsAreConveyed where read := inMessages fun x => if x.isRequest && isIndirect x.facts && x.next.all (·.kind == .scp) then [⟨discoveryIn x.headers, x.facts.filterMap fun | .factor p v => some (p, v) | _ => none⟩] else []

/-- Discovery headers are for the parameters of 29.510 Table 6.2.3.2.3.1-1, and written as they are: as JSON for those defined with a content block, as values separated by commas for the lists that are not exploded, and otherwise as the simple type (`discoveryParameters`). -/
abbrev factorsAreWrittenAsParameters : Rule FactorsSent where
  sources := [⟨"29.500", "5.2.3.2.7"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.parameters ≠ []
  demands x := ∀ p ∈ x.parameters, ∃ f ∈ discoveryForm p.1, f.accepts p.2 = true
  respected := fullFactors
  broken := ⟨[("target-nf-type", "SMF"), ("requester-nf-type", "AMF"), ("snssais", "1-A08923")], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def factorsAreWrittenAsParameters.watch : Watch factorsAreWrittenAsParameters where read := inMessages fun x => if x.isRequest && isIndirect x.facts && x.next.all (·.kind == .scp) then [⟨discoveryIn x.headers, x.facts.filterMap fun | .factor p v => some (p, v) | _ => none⟩] else []

/-- Discovery headers follow the conditions of presence of 29.510 Table 6.2.3.2.3.1-1: those of its mandatory parameters, target-nf-type and requester-nf-type, are there. -/
abbrev mandatoryFactorsAreThere : Rule FactorsSent where
  sources := [⟨"29.500", "5.2.3.2.7"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.parameters ≠ []
  demands x := ∀ n ∈ ["target-nf-type", "requester-nf-type"], n ∈ x.parameters.map (·.1)
  respected := fullFactors
  broken := ⟨[("target-nf-type", "SMF")], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mandatoryFactorsAreThere.watch : Watch mandatoryFactorsAreThere where read := inMessages fun x => if x.isRequest && isIndirect x.facts && x.next.all (·.kind == .scp) then [⟨discoveryIn x.headers, x.facts.filterMap fun | .factor p v => some (p, v) | _ => none⟩] else []

/-! ## Selection by the SCP -/

/-- An SCP chooses the target of a request that it received with these headers.
From: 29.500 5.2.3.2.7, 29.500 5.2.3.3.10 -/
structure TargetChosen where
  headers : List (String × String)
  selection : SbiSelection
deriving DecidableEq
def TargetChosen.criteria (x : TargetChosen) : List (List Parameter) := bindingsIn x.headers "3gpp-sbi-selection-info"
/-- The target is one that these parameters exclude. An excluded service instance is identified by its NF service set or by its NF instance. -/
def excludesTarget (t : SbiTarget) (ps : List Parameter) : Bool :=
  let named (name value : String) := (valuesOf ps name).any fun v => value != "" && sameText (percentDecode v) value
  let whole := named "not-select-nfserviceset" t.serviceSet || named "not-select-nfinst" t.nfInstance
  named "not-select-nfset" t.nfSet || if has ps "not-select-nfservinst" then named "not-select-nfservinst" t.serviceInstance && whole else whole
def aSelection : TargetChosen :=
  ⟨[("3gpp-sbi-selection-info", "reselection=true; not-select-nfservinst=xyz; not-select-nfinst=" ++ instanceA), ("3gpp-sbi-routing-binding", "bl=nf-set; nfset=s"), ("3gpp-sbi-discovery-target-nf-type", "SMF")],
    ⟨{ nfInstance := instanceA, serviceInstance := "abc" }, true, ["3gpp-sbi-selection-info", "3gpp-sbi-routing-binding", "3gpp-sbi-discovery-target-nf-type"], true⟩⟩

/-- An SCP that supports 3gpp-Sbi-Selection-Info performs a reselection if reselection is "true": it does not forward the request to the target that 3gpp-Sbi-Target-apiRoot or the URI designates. -/
abbrev scpReselectsWhenAsked : Rule TargetChosen where
  sources := [⟨"29.500", "5.2.3.3.10"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.selection.readsSelectionInfo = true ∧ ∃ e ∈ x.criteria, "true" ∈ valuesOf e "reselection"
  demands x := x.selection.reselected = true
  respected := aSelection
  broken := ⟨[("3gpp-sbi-selection-info", "reselection=true")], ⟨{}, false, [], true⟩⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpReselectsWhenAsked.watch : Watch scpReselectsWhenAsked where read := inActs fun s a => match a with | .selects e c => ((s.exchange? e).map fun x => ⟨x.request.headers, c⟩).toList | _ => []

/-- When it selects or reselects, an SCP that supports 3gpp-Sbi-Selection-Info does not take what the header excludes: an NF service instance of the named NF instance or NF service set, an NF service set, an NF instance or an NF set. -/
abbrev scpAvoidsTheExcluded : Rule TargetChosen where
  sources := [⟨"29.500", "5.2.3.3.10"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.selection.readsSelectionInfo = true ∧ x.criteria ≠ [] ∧ x.selection.reselected = true
  demands x := ∀ e ∈ x.criteria, excludesTarget x.selection.chosen e = false
  respected := aSelection
  broken := ⟨[("3gpp-sbi-selection-info", "not-select-nfinst=" ++ instanceA)], ⟨{ nfInstance := instanceA }, true, [], true⟩⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpAvoidsTheExcluded.watch : Watch scpAvoidsTheExcluded where read := inActs fun s a => match a with | .selects e c => ((s.exchange? e).map fun x => ⟨x.request.headers, c⟩).toList | _ => []

/-- The SCP uses the discovery headers to select or reselect the target. If it supports 3gpp-Sbi-Selection-Info and received it, it uses it together with 3gpp-Sbi-Routing-Binding or the discovery headers, whichever are there. -/
abbrev scpCombinesTheCriteria : Rule TargetChosen where
  sources := [⟨"29.500", "5.2.3.2.7"⟩, ⟨"29.500", "5.2.3.3.10"⟩, ⟨"29.500", "6.10.3.2"⟩, ⟨"29.500", "6.10.5.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := (x.headers.any fun h => isDiscovery h.1 || h.1 == "3gpp-sbi-selection-info" && x.selection.readsSelectionInfo) = true
  demands x := ∀ h ∈ x.headers, isDiscovery h.1 = true ∨ x.selection.readsSelectionInfo = true ∧ x.criteria ≠ [] ∧ h.1 ∈ ["3gpp-sbi-selection-info", "3gpp-sbi-routing-binding"] → h.1 ∈ x.selection.used
  respected := aSelection
  broken := ⟨[("3gpp-sbi-discovery-target-nf-type", "SMF")], ⟨{}, true, [], true⟩⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpCombinesTheCriteria.watch : Watch scpCombinesTheCriteria where read := inActs fun s a => match a with | .selects e c => ((s.exchange? e).map fun x => ⟨x.request.headers, c⟩).toList | _ => []

/-- 3gpp-Sbi-Selection-Info in a request. `excluded`: what the sender knows that shall not be selected, as the end of the name of a parameter and an identifier.
From: 29.500 5.2.3.3.10
Also: 3gpp-Sbi-Selection-Info header -/
structure CriteriaSent where
  elements : List (List Parameter)
  excluded : List (String × String) := []
deriving DecidableEq
def fullCriteria : CriteriaSent := ⟨elementsOf "reselection=true; not-select-nfservinst=xyz1; not-select-nfinst=a, reselection=true; not-select-nfinst=b; not-select-nfset=s", [("nfservinst", "xyz1"), ("nfinst", "b"), ("nfset", "s")]⟩

/-- If reselection occurs several times, it has the same value each time. -/
abbrev reselectionIsTheSameEverywhere : Rule CriteriaSent where
  sources := [⟨"29.500", "5.2.3.3.10"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := 1 < (valuesOf x.elements.flatten "reselection").length
  demands x := ∀ v ∈ valuesOf x.elements.flatten "reselection", some v = (valuesOf x.elements.flatten "reselection").head?
  respected := fullCriteria
  broken := ⟨elementsOf "reselection=true; not-select-nfinst=a, reselection=false; not-select-nfinst=b", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reselectionIsTheSameEverywhere.watch : Watch reselectionIsTheSameEverywhere where read := inMessages fun x => if x.isRequest && x.hasHeader "3gpp-sbi-selection-info" then [⟨bindingsIn x.headers "3gpp-sbi-selection-info", x.facts.filterMap fun | .excludes l i => some (l, i) | _ => none⟩] else []

/-- With not-select-nfservinst, not-select-nfserviceset or not-select-nfinst is there, so that the SCP can identify the service instance. -/
abbrev excludedInstanceIsIdentified : Rule CriteriaSent where
  sources := [⟨"29.500", "5.2.3.3.10"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ∃ e ∈ x.elements, has e "not-select-nfservinst" = true
  demands x := ∀ e ∈ x.elements, has e "not-select-nfservinst" = true → has e "not-select-nfserviceset" = true ∨ has e "not-select-nfinst" = true
  respected := fullCriteria
  broken := ⟨elementsOf "not-select-nfservinst=xyz1", []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludedInstanceIsIdentified.watch : Watch excludedInstanceIsIdentified where read := inMessages fun x => if x.isRequest && x.hasHeader "3gpp-sbi-selection-info" then [⟨bindingsIn x.headers "3gpp-sbi-selection-info", x.facts.filterMap fun | .excludes l i => some (l, i) | _ => none⟩] else []

/-- If the sender knows an NF service instance, a whole NF service set or a whole NF instance that shall not be selected, not-select-nfservinst, not-select-nfserviceset or not-select-nfinst names it; for a whole set or a whole NF instance, without not-select-nfservinst beside it. -/
abbrev excludedTargetsAreNamed : Rule CriteriaSent where
  sources := [⟨"29.500", "5.2.3.3.10"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := ∃ k ∈ x.excluded, k.1 ∈ ["nfservinst", "nfserviceset", "nfinst"]
  demands x := ∀ k ∈ x.excluded, k.1 ∈ ["nfservinst", "nfserviceset", "nfinst"] → ∃ e ∈ x.elements, k.2 ∈ (valuesOf e ("not-select-" ++ k.1)).map percentDecode ∧ (k.1 = "nfservinst" ∨ has e "not-select-nfservinst" = false)
  respected := fullCriteria
  broken := ⟨elementsOf "not-select-nfservinst=xyz1; not-select-nfinst=a", [("nfinst", "a")]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludedTargetsAreNamed.watch : Watch excludedTargetsAreNamed where read := inMessages fun x => if x.isRequest && x.hasHeader "3gpp-sbi-selection-info" then [⟨bindingsIn x.headers "3gpp-sbi-selection-info", x.facts.filterMap fun | .excludes l i => some (l, i) | _ => none⟩] else []

/-- If the sender knows an NF set that shall not be selected, not-select-nfset may name it. -/
abbrev excludedSetMayBeNamed : Rule CriteriaSent where
  sources := [⟨"29.500", "5.2.3.3.10"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := ∃ k ∈ x.excluded, k.1 = "nfset"
  demands x := ∃ k ∈ x.excluded, k.1 = "nfset" ∧ ∃ e ∈ x.elements, k.2 ∈ (valuesOf e "not-select-nfset").map percentDecode
  respected := fullCriteria
  broken := ⟨elementsOf "reselection=false", [("nfset", "s")]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludedSetMayBeNamed.watch : Watch excludedSetMayBeNamed where read := inMessages fun x => if x.isRequest && x.hasHeader "3gpp-sbi-selection-info" then [⟨bindingsIn x.headers "3gpp-sbi-selection-info", x.facts.filterMap fun | .excludes l i => some (l, i) | _ => none⟩] else []

/-! ## Information on a response -/

/-- 3gpp-Sbi-Response-Info in a response.
From: 29.500 5.2.3.3.8
Also: 3gpp-Sbi-Response-Info header -/
structure ResponseInfoSent where
  status : Nat
  parameters : List Parameter
deriving DecidableEq

/-- request-retransmitted, context-transferred and no-retry are "true" or "false". -/
abbrev responseInfoIsTrueOrFalse : Rule ResponseInfoSent where
  sources := [⟨"29.500", "5.2.3.3.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := ∃ n ∈ ["request-retransmitted", "context-transferred", "no-retry"], has x.parameters n = true
  demands x := ∀ n ∈ ["request-retransmitted", "context-transferred", "no-retry"], ∀ v ∈ valuesOf x.parameters n, v = "true" ∨ v = "false"
  respected := ⟨504, parsed "request-retransmitted=true; nfinst=a; no-retry=false"⟩
  broken := ⟨504, parsed "no-retry=yes"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseInfoIsTrueOrFalse.watch : Watch responseInfoIsTrueOrFalse where read := inMessages fun x => if !x.isRequest && x.hasHeader "3gpp-sbi-response-info" then [⟨x.status, x.parameters "3gpp-sbi-response-info"⟩] else []

/-- nfinst, nfset, nfservinst and nfserviceset are there only in an error response, with request-retransmitted set to "true". -/
abbrev triedServersNeedARetransmission : Rule ResponseInfoSent where
  sources := [⟨"29.500", "5.2.3.3.8"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := ∃ n ∈ ["nfinst", "nfset", "nfservinst", "nfserviceset"], has x.parameters n = true
  demands x := 400 ≤ x.status ∧ valuesOf x.parameters "request-retransmitted" = ["true"]
  respected := ⟨504, parsed "request-retransmitted=true; nfinst=a; no-retry=false"⟩
  broken := ⟨504, parsed "request-retransmitted=false; nfinst=a"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triedServersNeedARetransmission.watch : Watch triedServersNeedARetransmission where read := inMessages fun x => if !x.isRequest && x.hasHeader "3gpp-sbi-response-info" then [⟨x.status, x.parameters "3gpp-sbi-response-info"⟩] else []

/-- In an error response with request-retransmitted set to "true", one or more of nfinst, nfset, nfservinst and nfserviceset may name what was tried. -/
abbrev triedServersMayBeNamed : Rule ResponseInfoSent where
  sources := [⟨"29.500", "5.2.3.3.8"⟩, ⟨"29.500", "6.10.8.1"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := 400 ≤ x.status ∧ valuesOf x.parameters "request-retransmitted" = ["true"]
  demands x := ∃ n ∈ ["nfinst", "nfset", "nfservinst", "nfserviceset"], has x.parameters n = true
  respected := ⟨504, parsed "request-retransmitted=true; nfinst=a; no-retry=false"⟩
  broken := ⟨504, parsed "request-retransmitted=true"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triedServersMayBeNamed.watch : Watch triedServersMayBeNamed where read := inMessages fun x => if !x.isRequest && x.hasHeader "3gpp-sbi-response-info" then [⟨x.status, x.parameters "3gpp-sbi-response-info"⟩] else []

/-! ## Information on a request -/

/-- 3gpp-Sbi-Request-Info in a request. `again`: whether the request was sent before, `redirected`: whether it now goes to an alternative NF, if this was told.
From: 29.500 5.2.3.3.12
Also: 3gpp-Sbi-Request-Info header -/
structure RequestInfoSent where
  parameters : List Parameter
  again : Option Bool := none
  redirected : Option Bool := none
deriving DecidableEq
def RequestInfoSent.gives (x : RequestInfoSent) (name : String) : Bool := has x.parameters name
def RequestInfoSent.values (x : RequestInfoSent) (name : String) : List String := valuesOf x.parameters name
/-- What the sender knew about a thing that is `"true"` or `"false"`. -/
def SbiSent.truth (x : SbiSent) (thing : String) : Option Bool := (x.knows thing).head?.map (· == "true")
def fullRequestInfo : RequestInfoSent :=
  { parameters := parsed ("retrans=true; redirect=true; reason=temporary-rejection-cause; receivedrejectioncause=INSUFFICIENT_RESOURCES; nfinst=a; idempotency-key=" ++ instanceB), again := some true, redirected := some true }

/-- reason is "unreachable", "overloaded", "3xx-redirect" or "temporary-rejection-cause". -/
abbrev reasonIsDefined : Rule RequestInfoSent where
  sources := [⟨"29.500", "5.2.3.3.12"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.gives "reason" = true
  demands x := ∀ v ∈ x.values "reason", v ∈ ["unreachable", "overloaded", "3xx-redirect", "temporary-rejection-cause"]
  respected := fullRequestInfo
  broken := { parameters := parsed "retrans=true; reason=timeout" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reasonIsDefined.watch : Watch reasonIsDefined where read := inMessages fun x => if x.isRequest && x.hasHeader "3gpp-sbi-request-info" then [⟨x.parameters "3gpp-sbi-request-info", x.truth "retransmission", x.truth "redirected to an alternative NF"⟩] else []

/-- retrans is "true" when the request has been retransmitted; otherwise it is not there. -/
abbrev retransmissionIsSaid : Rule RequestInfoSent where
  sources := [⟨"29.500", "5.2.3.3.12"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.gives "retrans" = true ∨ x.again = some true
  demands x := x.values "retrans" = ["true"] ∧ x.again ≠ some false
  respected := fullRequestInfo
  broken := { parameters := parsed "retrans=false; reason=unreachable", again := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retransmissionIsSaid.watch : Watch retransmissionIsSaid where read := inMessages fun x => if x.isRequest && x.hasHeader "3gpp-sbi-request-info" then [⟨x.parameters "3gpp-sbi-request-info", x.truth "retransmission", x.truth "redirected to an alternative NF"⟩] else []

/-- redirect is "true" to indicate that the request has been redirected to an alternative NF. -/
abbrev redirectionIsSaid : Rule RequestInfoSent where
  sources := [⟨"29.500", "5.2.3.3.12"⟩, ⟨"29.500", "6.4.3.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.gives "redirect" = true ∨ x.redirected = some true
  demands x := x.values "redirect" = ["true"] ∧ x.redirected ≠ some false
  respected := fullRequestInfo
  broken := { parameters := parsed "redirect=true; reason=unreachable", redirected := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redirectionIsSaid.watch : Watch redirectionIsSaid where read := inMessages fun x => if x.isRequest && x.hasHeader "3gpp-sbi-request-info" then [⟨x.parameters "3gpp-sbi-request-info", x.truth "retransmission", x.truth "redirected to an alternative NF"⟩] else []

/-- receivedrejectioncause is there only with retrans set to "true" and the reason "temporary-rejection-cause"; redirection-cause only with the reason "3xx-redirect"; nfinst and nfservinst only with a reason. -/
abbrev causesFollowTheReason : Rule RequestInfoSent where
  sources := [⟨"29.500", "5.2.3.3.12"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := ∃ n ∈ ["receivedrejectioncause", "redirection-cause", "nfinst", "nfservinst"], x.gives n = true
  demands x := (x.gives "receivedrejectioncause" = true → x.values "retrans" = ["true"] ∧ x.values "reason" = ["temporary-rejection-cause"]) ∧ (x.gives "redirection-cause" = true → x.values "reason" = ["3xx-redirect"]) ∧
    (x.gives "nfinst" = true ∨ x.gives "nfservinst" = true → x.gives "reason" = true)
  respected := fullRequestInfo
  broken := { parameters := parsed "redirect=true; reason=unreachable; receivedrejectioncause=NF_CONGESTION" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causesFollowTheReason.watch : Watch causesFollowTheReason where read := inMessages fun x => if x.isRequest && x.hasHeader "3gpp-sbi-request-info" then [⟨x.parameters "3gpp-sbi-request-info", x.truth "retransmission", x.truth "redirected to an alternative NF"⟩] else []

/-- With a reason, nfinst and nfservinst may name the NF instance and the NF service instance to which the request was sent before. -/
abbrev previousNfMayBeNamed : Rule RequestInfoSent where
  sources := [⟨"29.500", "5.2.3.3.12"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.gives "reason" = true
  demands x := x.gives "nfinst" = true ∨ x.gives "nfservinst" = true
  respected := fullRequestInfo
  broken := { parameters := parsed "redirect=true; reason=unreachable" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def previousNfMayBeNamed.watch : Watch previousNfMayBeNamed where read := inMessages fun x => if x.isRequest && x.hasHeader "3gpp-sbi-request-info" then [⟨x.parameters "3gpp-sbi-request-info", x.truth "retransmission", x.truth "redirected to an alternative NF"⟩] else []

/-- idempotency-key may be a UUID. -/
abbrev idempotencyKeyMayBeAUuid : Rule RequestInfoSent where
  sources := [⟨"29.500", "5.2.3.3.12"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.gives "idempotency-key" = true
  demands x := ∃ v ∈ x.values "idempotency-key", uuid.accepts v = true
  respected := fullRequestInfo
  broken := { parameters := parsed "idempotency-key=7" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idempotencyKeyMayBeAUuid.watch : Watch idempotencyKeyMayBeAUuid where read := inMessages fun x => if x.isRequest && x.hasHeader "3gpp-sbi-request-info" then [⟨x.parameters "3gpp-sbi-request-info", x.truth "retransmission", x.truth "redirected to an alternative NF"⟩] else []

/-- Whether a node uses a header of a request that it received for a purpose that the text names.
From: 29.500 5.2.3.3.1, 29.500 5.2.3.3.12 -/
structure HeaderUsed where
  uses : Bool
deriving DecidableEq
/-- The receiving NF may use 3gpp-Sbi-Request-Info, for example to determine whether it accepts the request. -/
abbrev requestInfoMayBeUsed : Rule HeaderUsed where
  sources := [⟨"29.500", "5.2.3.3.12"⟩, ⟨"29.500", "6.4.3.5.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies _ := True
  demands x := x.uses = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestInfoMayBeUsed.watch : Watch requestInfoMayBeUsed where read := inActs fun s a => match a with | .does e .usesRequestInfo b => if (s.received e).any fun h => (headerIn h "3gpp-sbi-request-info").isSome then [⟨b⟩] else [] | _ => []

/-- The node received the request of this exchange, from its peer SEPP or from a node of its network that sends it to another network. -/
def crossesAtSepp (s : SbiStep) (e : Nat) : Bool := match s.exchange? e with
  | some x => x.server == s.node && (((s.before.node? x.client).any fun c => c.kind == .sepp && c.network != s.config.network) || (truths x.facts "target network").any (· != s.config.network))
  | none => false
/-- A SEPP evaluates the intended purpose of a request that it receives from its network for another one, or from its peer SEPP: from the source and the target network, and from 3gpp-Sbi-Interplmn-Purpose when the request has it, against its local policy; then it continues or rejects the request. -/
abbrev seppEvaluatesThePurpose : Rule HeaderUsed where
  sources := [⟨"29.500", "6.14.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies _ := True
  demands x := x.uses = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppEvaluatesThePurpose.watch : Watch seppEvaluatesThePurpose where read := inActs fun s a => match a with | .does e .evaluatesPurpose b => if s.config.kind == .sepp && crossesAtSepp s e then [⟨b⟩] else [] | _ => []

/-- A SEPP that receives 3gpp-Sbi-Interplmn-Purpose in a request evaluates its value against its local policy, and then continues or rejects the request. Without the header, Table 5.2.3.3-1 asks nothing of it; 6.14.3 does (`seppEvaluatesThePurpose`). -/
abbrev seppEvaluatesAReceivedPurpose : Rule HeaderUsed where
  sources := [⟨"29.500", "5.2.3.3.1"⟩, ⟨"29.500", "6.14.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies _ := True
  demands x := x.uses = true
  respected := ⟨true⟩
  broken := ⟨false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppEvaluatesAReceivedPurpose.watch : Watch seppEvaluatesAReceivedPurpose where read := inActs fun s a => match a with
  | .does e .evaluatesPurpose b => if s.config.kind == .sepp && crossesAtSepp s e && (s.received e).any (fun h => (headerIn h "3gpp-sbi-interplmn-purpose").isSome) then [⟨b⟩] else []
  | _ => []

end FiveG.Sbi
