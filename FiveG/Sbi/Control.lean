import FiveG.Sbi.Notifications

/-! Load control and overload control, with status codes and with headers (29.500 6.3, 6.4). -/
namespace FiveG.Sbi
open FiveG.Http (lower)

/-! ## The parameters of load and overload control information -/

/-- The parameters that can be the scope of information about an NF or its services. -/
def nfScopes : List String := ["nf-instance", "nf-set", "nf-service-instance", "nf-service-set"]
def scopeNames : List String := nfScopes ++ ["callback-uri", "scp-fqdn", "sepp-fqdn"]
def smfLoad (rest : String) : ControlInfoSent := ⟨false, parsed ("Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Load-Metric: 25%; NF-Instance: " ++ instanceA ++ rest), .nf, "SMF", true⟩

/-- Load control information always has its Timestamp, its Load-Metric and its scope; overload control information its Timestamp, its Overload-Reduction-Metric, its Period-of-Validity and its scope. -/
abbrev controlInfoIsComplete : Rule ControlInfoSent where
  sources := [⟨"29.500", "6.3.3.4.1"⟩, ⟨"29.500", "6.4.3.4.1"⟩, ⟨"29.500", "6.4.3.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sender ≠ .httpProxy
  demands x := (∀ p ∈ if x.overload then ["timestamp", "overload-reduction-metric", "period-of-validity"] else ["timestamp", "load-metric"], x.gives p = true) ∧ ∃ s ∈ scopeNames, x.gives s = true
  respected := fullControlInfo
  broken := ⟨true, parsed "Timestamp: \"Tue, 04 Feb 2020 08:49:37 GMT\"; Overload-Reduction-Metric: 50%; NF-Set: a", .nf, "UDM", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlInfoIsComplete.watch : Watch controlInfoIsComplete where read := inMessages controlInfoSent

/-- Overload control information that an NF service producer, an NF service consumer or an SCP sends has one and only one of the parameters that define its scope. -/
abbrev overloadInfoHasOneScope : Rule ControlInfoSent where
  sources := [⟨"29.500", "6.4.3.4.5.2.1"⟩, ⟨"29.500", "6.4.3.4.5.3"⟩, ⟨"29.500", "6.4.3.4.5.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.overload = true ∧ (x.sender = .nf ∨ x.sender = .scp)
  demands x := (scopeNames.filter x.gives).length = 1
  respected := fullControlInfo
  broken := ⟨true, parsed ("NF-Set: a; NF-Instance: " ++ instanceA), .nf, "UDM", true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overloadInfoHasOneScope.watch : Watch overloadInfoHasOneScope where read := inMessages controlInfoSent

/-- Only an SMF, as NF service producer, gives load or overload information for S-NSSAIs and DNNs. -/
abbrev onlySmfControlsBySlice : Rule ControlInfoSent where
  sources := [⟨"29.500", "6.3.3.4.4.2.2"⟩, ⟨"29.500", "6.4.3.4.5.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.gives "s-nssai" = true ∨ x.gives "dnn" = true
  demands x := x.sender = .nf ∧ x.nfType = "SMF" ∧ x.asProducer = true
  respected := fullControlInfo
  broken := { fullControlInfo with nfType := "UDM" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlySmfControlsBySlice.watch : Watch onlySmfControlsBySlice where read := inMessages controlInfoSent

/-- Load or overload control information by S-NSSAI and DNN has both parameters, S-NSSAI and DNN, together with NF-Instance, NF-Set, NF-Service-Instance or NF-Service-Set. -/
abbrev sliceComesWithDnnAndNf : Rule ControlInfoSent where
  sources := [⟨"29.500", "6.3.3.4.4.2.2"⟩, ⟨"29.500", "6.4.3.4.5.2.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.gives "s-nssai" = true ∨ x.gives "dnn" = true
  demands x := x.gives "s-nssai" = true ∧ x.gives "dnn" = true ∧ ∃ s ∈ nfScopes, x.gives s = true
  respected := fullControlInfo
  broken := smfLoad "; DNN: internet; Relative-Capacity: 20%"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceComesWithDnnAndNf.watch : Watch sliceComesWithDnnAndNf where read := inMessages controlInfoSent

/-- Load control information by S-NSSAI and DNN has the relative capacity of the S-NSSAIs and DNNs. -/
abbrev sliceLoadHasItsCapacity : Rule ControlInfoSent where
  sources := [⟨"29.500", "6.3.3.4.5"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.overload = false ∧ x.gives "s-nssai" = true
  demands x := x.gives "relative-capacity" = true
  respected := smfLoad "; S-NSSAI: %7B%22sst%22%3A%201%7D; DNN: internet; Relative-Capacity: 20%"
  broken := smfLoad "; S-NSSAI: %7B%22sst%22%3A%201%7D; DNN: internet"
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceLoadHasItsCapacity.watch : Watch sliceLoadHasItsCapacity where read := inMessages controlInfoSent

/-! ## All that a message says of load, or of overload -/

/-- All the elements of 3gpp-Sbi-Oci (`overload`) or of 3gpp-Sbi-Lci that a node puts in a message, without those that it only carries on. `asProducer`: an NF sends it as an NF service producer, in a service response or in a notification or callback request.
From: 29.500 6.3.3.4.1, 29.500 6.4.3.4.1 -/
structure ControlMessage where
  overload : Bool
  sender : SbiNodeKind := .nf
  nfType : String := ""
  asProducer : Bool := true
  elements : List (List Parameter)
deriving DecidableEq
def controlMessages (x : SbiSent) : List ControlMessage := [(true, "3gpp-sbi-oci"), (false, "3gpp-sbi-lci")].map fun (o, h) =>
  let received := bindingsIn (x.carried.getD []) h
  ⟨o, x.sender.kind, x.sender.nfType, x.isServiceResponse || x.isCallbackRequest, (bindingsIn x.headers h).filter fun e => !received.contains e⟩
/-- The elements that are for S-NSSAIs and DNNs. -/
def ControlMessage.slices (x : ControlMessage) : List (List Parameter) := x.elements.filter fun e => has e "s-nssai" && has e "dnn"
/-- The scope of an element, without the S-NSSAIs and DNNs. -/
def scopeOf (e : List Parameter) : List Parameter := e.filter fun p => scopeNames.contains p.1 || p.1 == "nf-inst"
def slicesOfAnSmf (times : List String) (dnns : List String) : ControlMessage :=
  { overload := false, nfType := "SMF", elements := (times.zip dnns).map fun (t, d) => [("timestamp", t), ("load-metric", "25%"), ("nf-set", "set1.smfset"), ("s-nssai", "%7B%22sst%22%3A%201%7D"), ("dnn", d), ("relative-capacity", "20%")] }

/-- An SMF gives load, or overload, information by S-NSSAI and DNN for at most 10 DNNs. -/
abbrev atMostTenDnns : Rule ControlMessage where
  sources := [⟨"29.500", "6.3.3.4.4.2.2"⟩, ⟨"29.500", "6.4.3.4.5.2.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.sender = .nf ∧ x.nfType = "SMF" ∧ x.slices ≠ []
  demands x := ((x.slices.flatMap fun e => (valuesOf e "dnn").flatMap ampersands).eraseDups).length ≤ 10
  respected := slicesOfAnSmf ["t"] ["a & b & c & d & e & f & g & h & i & j"]
  broken := slicesOfAnSmf ["t", "t"] ["a & b & c & d & e & f & g & h & i & j", "k"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atMostTenDnns.watch : Watch atMostTenDnns where read := inMessages controlMessages

/-- With control by S-NSSAI and DNN, all the load, or overload, information that a message of an SMF has for one SMF instance, service instance or set has the same Timestamp. -/
abbrev sliceInfosAreOfOneTime : Rule ControlMessage where
  sources := [⟨"29.500", "6.3.3.4.1"⟩, ⟨"29.500", "6.4.3.4.1"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.sender = .nf ∧ x.nfType = "SMF" ∧ x.slices ≠ []
  demands x := ∀ a ∈ x.elements, ∀ b ∈ x.elements, scopeOf a = scopeOf b → valuesOf a "timestamp" = valuesOf b "timestamp"
  respected := slicesOfAnSmf ["t", "t"] ["a", "b"]
  broken := slicesOfAnSmf ["t", "u"] ["a", "b"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceInfosAreOfOneTime.watch : Watch sliceInfosAreOfOneTime where read := inMessages controlMessages

/-- An SMF may give load, or overload, information for DNNs of one or more S-NSSAIs in one header if the same information applies to all, or in up to 10 headers if it differs. -/
abbrev slicesMayHaveSeveralHeaders : Rule ControlMessage where
  sources := [⟨"29.500", "6.3.3.4.4.2.2"⟩, ⟨"29.500", "6.4.3.4.5.2.2"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.sender = .nf ∧ x.nfType = "SMF" ∧ x.asProducer = true
  demands x := 1 ≤ x.slices.length ∧ x.slices.length ≤ 10
  respected := slicesOfAnSmf ["t", "t"] ["a", "b"]
  broken := slicesOfAnSmf [] []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slicesMayHaveSeveralHeaders.watch : Watch slicesMayHaveSeveralHeaders where read := inMessages controlMessages

/-- An NF service producer may put one or more headers with load, or overload, information, of different scopes, in a service response, whatever its status code, or in a notification or callback request. -/
abbrev producerMayGiveSeveral : Rule ControlMessage where
  sources := [⟨"29.500", "6.3.3.4.1"⟩, ⟨"29.500", "6.4.3.4.1"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.sender = .nf ∧ x.asProducer = true
  demands x := 1 ≤ x.elements.length
  respected := slicesOfAnSmf ["t", "t"] ["a", "b"]
  broken := { overload := true, nfType := "UDM", elements := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerMayGiveSeveral.watch : Watch producerMayGiveSeveral where read := inMessages controlMessages

/-- An NF service consumer may put one header with its overload information in a service request or in the response to a notification. An SCP or a SEPP may put one with its load information, and one with its overload information, in any request or response. -/
abbrev othersMayGiveOne : Rule ControlMessage where
  sources := [⟨"29.500", "6.3.3.1"⟩, ⟨"29.500", "6.3.3.4.1"⟩, ⟨"29.500", "6.4.3.1"⟩, ⟨"29.500", "6.4.3.4.1"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP", "SEPP"]
  applies x := x.sender = .nf ∧ x.asProducer = false ∧ x.overload = true ∨ x.sender = .scp ∨ x.sender = .sepp
  demands x := x.elements.length = 1
  respected := { overload := true, sender := .scp, asProducer := false, elements := [parsed "SCP-FQDN: scp1.example.com"] }
  broken := { overload := true, nfType := "AMF", asProducer := false, elements := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def othersMayGiveOne.watch : Watch othersMayGiveOne where read := inMessages controlMessages

/-! ## What relays do with this information -/

/-- Load or overload control information in a message that an SCP or a SEPP carries on. `received`: the elements in the message received. `kept`: those in the message sent on.
From: 29.500 6.3.3.1, 29.500 6.4.3.1 -/
structure ControlRelayed where
  overload : Bool
  received : List (List Parameter)
  kept : List (List Parameter)
deriving DecidableEq
/-- For load information, only service responses and notification or callback requests are looked at. -/
def controlRelayed (x : SbiSent) : List ControlRelayed := match x.carried with
  | some l => if !x.fromScpOrSepp then [] else [(true, "3gpp-sbi-oci"), (false, "3gpp-sbi-lci")].flatMap fun (o, h) =>
    if !o && !x.isServiceResponse && !x.isCallbackRequest || bindingsIn l h == [] then [] else [⟨o, bindingsIn l h, bindingsIn x.headers h⟩]
  | none => []
/-- Its scope is an SCP or a SEPP. -/
def isAboutARelay (e : List Parameter) : Bool := has e "scp-fqdn" || has e "sepp-fqdn"
def relayedInfo : ControlRelayed := ⟨true, [parsed "SCP-FQDN: scp1.example.com", parsed "NF-Set: a"], [parsed "NF-Set: a"]⟩

/-- An SCP or a SEPP removes from a message that it forwards the load or overload information that it received whose scope is an SCP or a SEPP. -/
abbrev relayInfoStopsAtTheNextHop : Rule ControlRelayed where
  sources := [⟨"29.500", "6.3.3.1"⟩, ⟨"29.500", "6.4.3.1"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := ∃ e ∈ x.received, isAboutARelay e = true
  demands x := ∀ e ∈ x.received, isAboutARelay e = true → e ∉ x.kept
  respected := relayedInfo
  broken := { relayedInfo with kept := relayedInfo.received }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayInfoStopsAtTheNextHop.watch : Watch relayInfoStopsAtTheNextHop where read := inMessages controlRelayed

/-- An SCP or a SEPP forwards to the next hop the load information received whose scope is an NF service producer, and the overload information received whose scope is an NF service producer or consumer. -/
abbrev nfInfoIsForwarded : Rule ControlRelayed where
  sources := [⟨"29.500", "6.3.3.1"⟩, ⟨"29.500", "6.4.3.1"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := ∃ e ∈ x.received, isAboutARelay e = false
  demands x := ∀ e ∈ x.received, isAboutARelay e = false → e ∈ x.kept
  respected := relayedInfo
  broken := { relayedInfo with kept := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nfInfoIsForwarded.watch : Watch nfInfoIsForwarded where read := inMessages controlRelayed

/-! ## What the information applies to -/

/-- A node applies load or overload control information to a request, or to an NF that it can select, or does not (`applied`). `ofProducer`: an NF service producer gave this information, in a service response or in a notification or callback request.
From: 29.500 6.3.3.4.4.1, 29.500 6.4.3.4.5.1 -/
structure ControlApplied where
  overload : Bool
  parameters : List Parameter
  ofProducer : Bool
  traffic : SbiTraffic
  applied : Bool
deriving DecidableEq
def controlApplied (s : SbiStep) (a : SbiAct) : List ControlApplied := match a with
  | .appliesControlInfoTo e o t b => match s.exchange? e, (s.received e).map (bindingsIn · (if o then "3gpp-sbi-oci" else "3gpp-sbi-lci")) with
    | some x, some [ps] => [⟨o, ps, (x.client == s.node) != isCallback x.facts, t, b⟩]
    | _, _ => []
  | _ => []
/-- The notification URI has the same scheme and authority, and its path begins with the path of the other one. -/
def matchesCallbackUri (uri value : String) : Bool :=
  sameText (String.ofList (uri.toList.takeWhile (· != ':'))) (String.ofList (value.toList.takeWhile (· != ':'))) && sameText (authorityInUri uri) (authorityInUri value) &&
  beginsPath (afterAuthority uri) (if afterAuthority value == "/" then "" else afterAuthority value)
def sliceIn (text : String) : Option Snssai := (Json.read (ascii (percentDecode text))).bind Snssai.ofJson
/-- The traffic is in the scope of the information, as the tables of the text say.
* SCP-FQDN, SEPP-FQDN: all that goes to this SCP or SEPP. Callback-Uri: the notifications whose URI matches one of these URIs.
* NF-Instance, NF-Set, NF-Service-Instance, NF-Service-Set: of a producer, the services that belong to it; of a consumer, only the notifications and callbacks that are bound to it. NF-Inst says of which NF instance a service instance is. Service-Name limits this to one service.
* S-NSSAI and DNN: limited to these DNNs of these S-NSSAIs. -/
def isInScope (x : ControlApplied) : Bool :=
  let all (name : String) := (valuesOf x.parameters name).flatMap ampersands
  let one (name : String) (value : String) := !has x.parameters name || (all name).contains value
  if has x.parameters "scp-fqdn" || has x.parameters "sepp-fqdn" then (all "scp-fqdn" ++ all "sepp-fqdn").any (sameText x.traffic.relay)
  else if has x.parameters "callback-uri" then x.traffic.notification && (all "callback-uri").any (matchesCallbackUri x.traffic.uri)
  else x.traffic.notification != x.ofProducer && nfScopes.any (fun n => (all n).any x.traffic.boundTo.contains) && one "nf-inst" x.traffic.boundInstance && one "service-name" x.traffic.boundService &&
    (!has x.parameters "s-nssai" || (all "s-nssai").any (fun s => sliceIn s == sliceIn x.traffic.slice) && (all "dnn").contains x.traffic.dnn)

/-- Load and overload control information is applied only to what its scope covers (`isInScope`). That of an NF service consumer covers only notifications and callback requests, and not the services that the same NF produces. -/
abbrev controlInfoStaysInItsScope : Rule ControlApplied where
  sources := [⟨"29.500", "6.3.3.4.4.2.1"⟩, ⟨"29.500", "6.3.3.4.4.2.2"⟩, ⟨"29.500", "6.3.3.4.4.3"⟩, ⟨"29.500", "6.3.3.4.4.4"⟩, ⟨"29.500", "6.4.1"⟩, ⟨"29.500", "6.4.3.4.5.2.1"⟩, ⟨"29.500", "6.4.3.4.5.2.2"⟩, ⟨"29.500", "6.4.3.4.5.3"⟩, ⟨"29.500", "6.4.3.4.5.4"⟩, ⟨"29.500", "6.4.3.4.5.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.applied = true
  demands x := isInScope x = true
  respected := ⟨true, parsed "Callback-Uri: \"https://pcf12.example.com/serviceY\"", false, { notification := true, uri := "https://pcf12.example.com/serviceY/abc" }, true⟩
  broken := ⟨true, parsed "NF-Set: set1.pcfset", false, { boundTo := ["set1.pcfset"] }, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlInfoStaysInItsScope.watch : Watch controlInfoStaysInItsScope where read := inActs controlApplied

/-! ## How much, and when -/

/-- Over some time, a node would have sent `expected` requests to an overloaded peer within the scope of overload control information with this reduction `metric`, and sent it `sent`.
From: 29.500 6.4.3.5.2 -/
structure ReductionMade where
  metric : Nat
  expected : Nat
  sent : Nat
deriving DecidableEq

/-- The receiver of an Overload-Reduction-Metric reduces by this percentage the number of requests that it would otherwise send to the overloaded peer. A difference of less than one request is not judged. -/
abbrev requestsAreReducedByThePercentage : Rule ReductionMade where
  sources := [⟨"29.500", "6.4.3.4.3"⟩, ⟨"29.500", "6.4.3.5.1"⟩, ⟨"29.500", "6.4.3.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.metric ≤ 100
  demands x := x.expected * (100 - x.metric) < x.sent * 100 + 100 ∧ x.sent * 100 < x.expected * (100 - x.metric) + 100
  respected := ⟨10, 200, 180⟩
  broken := ⟨10, 200, 200⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsAreReducedByThePercentage.watch : Watch requestsAreReducedByThePercentage where read := inActs fun _ a => match a with | .reducesRequests m e n => [⟨m, e, n⟩] | _ => []

/-- The load metric, or the overload reduction metric (`overload`), of a node has changed by so many units since it last told it, and it tells the new value or not.
From: 29.500 6.3.3.3, 29.500 6.4.3.4.3 -/
structure MetricChange where
  overload : Bool
  units : Nat
  advertised : Bool
deriving DecidableEq
def metricChanges (_ : SbiStep) (a : SbiAct) : List MetricChange := match a with | .metricChanges o n b => [⟨o, n, b⟩] | _ => []

/-- A node refrains from telling a small variation: of 1 or 2 units in its Load-Metric, of up to 5 units in its Overload-Reduction-Metric. -/
abbrev smallVariationsAreNotTold : Rule MetricChange where
  sources := [⟨"29.500", "6.3.3.3"⟩, ⟨"29.500", "6.4.3.4.3"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.units ≤ if x.overload then 5 else 2
  demands x := x.advertised = false
  respected := ⟨true, 5, false⟩
  broken := ⟨false, 2, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smallVariationsAreNotTold.watch : Watch smallVariationsAreNotTold where read := inActs metricChanges

/-- A larger variation, of 5 units or more in the Load-Metric or of more than 5 units in the Overload-Reduction-Metric, is reason enough to tell the new value. -/
abbrev largerVariationsMayBeTold : Rule MetricChange where
  sources := [⟨"29.500", "6.3.3.3"⟩, ⟨"29.500", "6.4.3.4.3"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := (if x.overload then 6 else 5) ≤ x.units
  demands x := x.advertised = true
  respected := ⟨false, 5, true⟩
  broken := ⟨true, 6, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def largerVariationsMayBeTold.watch : Watch largerVariationsMayBeTold where read := inActs metricChanges

/-- A node that redirects a request to an alternative NF because of overload may say so in 3gpp-Sbi-Request-Info. -/
abbrev overloadRedirectionMayBeSaid : Rule (About "3gpp-sbi-request-info") where
  sources := [⟨"29.500", "6.4.3.5.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.sent.isRequest = true ∧ "true" ∈ x.known "redirected to an alternative NF" ∧ x.is .overloadReported = true
  demands x := has (x.sent.parameters "3gpp-sbi-request-info") "redirect" = true
  respected := { sent := let facts : List SbiFact := [.known "redirected to an alternative NF" "true", .holds .overloadReported true]; { sender := anAmf, next := some aUdm, request := aGet [("3gpp-sbi-request-info", "redirect=true")], asked := facts, facts := facts } }
  broken := { sent := let facts : List SbiFact := [.known "redirected to an alternative NF" "true", .holds .overloadReported true]; { sender := anAmf, next := some aUdm, request := aGet, asked := facts, facts := facts } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overloadRedirectionMayBeSaid.watch : Watch overloadRedirectionMayBeSaid where read := about "3gpp-sbi-request-info"

/-! ## Status codes against overload -/

/-- An answer of an NF service producer to a service request. -/
def answering (status : Nat) (headers : List (String × String)) (body : String) (facts : List SbiFact) (sender : SbiNode := aUdm) : SbiSent := { sender := sender, next := some anAmf, request := aGet, response := some (aResponse status headers body), facts := facts }
def isProducerAnswer {h : String} (x : About h) : Bool := x.sent.isServiceResponse && x.kind == .nf && x.sent.originates

/-- An NF service producer may mitigate an overload, present or near, by answering 503, 429 or 307. -/
abbrev overloadMayBeMitigated : Rule (About "status of a server near overload") where
  sources := [⟨"29.500", "6.4.2.1"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := isProducerAnswer x = true ∧ x.is .mitigatesOverload = true
  demands x := x.sent.status ∈ [503, 429, 307]
  respected := { sent := answering 429 [] "" [.holds .mitigatesOverload true] }
  broken := { sent := answering 200 [] "{}" [.holds .mitigatesOverload true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overloadMayBeMitigated.watch : Watch overloadMayBeMitigated where read := about "status of a server near overload"

/-- An NF service producer that detects excessive traffic of the consumers, which may lead to an overload or increase it, may answer 429. -/
abbrev excessiveTrafficMayBeA429 : Rule (About "status for excessive traffic") where
  sources := [⟨"29.500", "6.4.2.3"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := isProducerAnswer x = true ∧ x.is .clientSendsTooMuch = true
  demands x := x.sent.status = 429
  respected := { sent := answering 429 [] "" [.holds .clientSendsTooMuch true] }
  broken := { sent := answering 200 [] "{}" [.holds .clientSendsTooMuch true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excessiveTrafficMayBeA429.watch : Watch excessiveTrafficMayBeA429 where read := about "status for excessive traffic"

/-- An NF service producer that undergoes an overload and needs to reject requests answers 503. -/
abbrev rejectionInOverloadIsA503 : Rule (About "rejection in overload") where
  sources := [⟨"29.500", "6.4.2.2"⟩]
  strength := .should
  actors := ["NF service producer"]
  applies x := isProducerAnswer x = true ∧ x.is .rejectsForOverload = true
  demands x := x.sent.status = 503
  respected := { sent := answering 503 [] "" [.holds .rejectsForOverload true] }
  broken := { sent := answering 500 [] "" [.holds .rejectsForOverload true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectionInOverloadIsA503.watch : Watch rejectionInOverloadIsA503 where read := about "rejection in overload"

/-- A response 503 may have detailed information about the status of the producer in a ProblemDetails. -/
abbrev statusMayBeDetailed : Rule (About "rejection in overload") where
  sources := [⟨"29.500", "6.4.2.2"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := isProducerAnswer x = true ∧ x.sent.status = 503
  demands x := x.sent.header "content-type" = some "application/problem+json" ∧ x.sent.body ≠ []
  respected := { sent := answering 503 [] "{\"cause\":\"NF_CONGESTION\"}" [] }
  broken := { sent := answering 503 [] "" [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusMayBeDetailed.watch : Watch statusMayBeDetailed where read := about "rejection in overload"

/-- A response 503 or 429 may have Retry-After: the seconds until the recovery of the service, or until a new request of the consumer. -/
abbrev retryTimeMayBeGiven : Rule (About "rejection in overload") where
  sources := [⟨"29.500", "6.4.2.2"⟩, ⟨"29.500", "6.4.2.3"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := isProducerAnswer x = true ∧ (x.sent.status = 503 ∨ x.sent.status = 429)
  demands x := x.sent.hasHeader "retry-after" = true
  respected := { sent := answering 503 [("retry-after", "10")] "" [] }
  broken := { sent := answering 429 [] "" [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retryTimeMayBeGiven.watch : Watch retryTimeMayBeGiven where read := about "rejection in overload"

/-- An NF service producer that decides to redirect requests to a less loaded server or HTTP/2 end point answers 307; so does an SCP or a SEPP that redirects them to another, less loaded one whose load status it knows. -/
abbrev lessLoadedServerGetsThe307 : Rule (About "redirection to a less loaded server") where
  sources := [⟨"29.500", "6.4.2.4"⟩]
  strength := .should
  actors := ["NF service producer", "SCP", "SEPP"]
  applies x := x.sent.isRequest = false ∧ x.sent.originates = true ∧ x.is .sendsToLessLoaded = true ∧ x.is .loadOfAlternativeKnown = true
  demands x := x.sent.status = 307
  respected := { sent := answering 307 [("location", "https://udm2.example.com/a")] "" [.holds .sendsToLessLoaded true, .holds .loadOfAlternativeKnown true] }
  broken := { sent := answering 308 [("location", "https://udm2.example.com/a")] "" [.holds .sendsToLessLoaded true, .holds .loadOfAlternativeKnown true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lessLoadedServerGetsThe307.watch : Watch lessLoadedServerGetsThe307 where read := about "redirection to a less loaded server"

/-- An NF service producer does not use 307 against overload if it does not know the load status of the alternative server. -/
abbrev unknownLoadGetsNo307 : Rule (About "redirection to a less loaded server") where
  sources := [⟨"29.500", "6.4.2.4"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := isProducerAnswer x = true ∧ x.is .sendsToLessLoaded = true ∧ x.isNot .loadOfAlternativeKnown = true
  demands x := x.sent.status ≠ 307
  respected := { sent := answering 503 [] "" [.holds .sendsToLessLoaded true, .holds .loadOfAlternativeKnown false] }
  broken := { sent := answering 307 [] "" [.holds .sendsToLessLoaded true, .holds .loadOfAlternativeKnown false] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownLoadGetsNo307.watch : Watch unknownLoadGetsNo307 where read := about "redirection to a less loaded server"

/-- The URI of a temporary redirection is in the Location header of the response 307. -/
abbrev temporaryRedirectionHasItsUri : Rule (About "temporary redirection") where
  sources := [⟨"29.500", "6.4.2.4"⟩]
  strength := .must
  actors := ["NF service producer", "SCP", "SEPP"]
  applies x := x.sent.status = 307 ∧ x.sent.originates = true
  demands x := x.sent.hasHeader "location" = true
  respected := { sent := answering 307 [("location", "https://udm2.example.com/a")] "" [] }
  broken := { sent := answering 307 [] "" [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def temporaryRedirectionHasItsUri.watch : Watch temporaryRedirectionHasItsUri where read := about "temporary redirection"

/-- A producer that cannot fulfil a request because it received 503 or 429 from another producer rejects it with 502 and the cause INBOUND_SERVER_ERROR. A V-SMF or an I-SMF between the AMF and the H-SMF or SMF is an exception. -/
abbrev upstreamOverloadIsA502 : Rule (About "overload of an upstream server") where
  sources := [⟨"29.500", "6.4.2.1"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := isProducerAnswer x = true ∧ x.is .upstreamIsOverloaded = true ∧ ¬ x.is .betweenAmfAndSmf = true
  demands x := x.sent.status = 502 ∧ x.cause = some "INBOUND_SERVER_ERROR"
  respected := { sent := answering 502 [] "{\"cause\":\"INBOUND_SERVER_ERROR\"}" [.holds .upstreamIsOverloaded true] }
  broken := { sent := answering 503 [] "{\"cause\":\"NF_CONGESTION\"}" [.holds .upstreamIsOverloaded true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upstreamOverloadIsA502.watch : Watch upstreamOverloadIsA502 where read := about "overload of an upstream server"

/-- A V-SMF or an I-SMF between the AMF and the H-SMF or SMF passes on the 503 or 429 that it received, with the attribute remoteError set to true. -/
abbrev smfPassesTheOverloadOn : Rule (About "overload of an upstream server") where
  sources := [⟨"29.500", "6.4.2.1"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := isProducerAnswer x = true ∧ x.is .upstreamIsOverloaded = true ∧ x.is .betweenAmfAndSmf = true
  demands x := (x.sent.status = 503 ∨ x.sent.status = 429) ∧ (∀ s ∈ x.known "status of the upstream response", s = toString x.sent.status) ∧ x.sent.response.any (fun r => r.json.one "remoteError" fun | .bool b => b | _ => false) = true
  respected := { sent := answering 503 [] "{\"remoteError\":true}" [.holds .upstreamIsOverloaded true, .holds .betweenAmfAndSmf true, .known "status of the upstream response" "503"] { aUdm with nfType := "SMF" } }
  broken := { sent := answering 503 [] "{}" [.holds .upstreamIsOverloaded true, .holds .betweenAmfAndSmf true, .known "status of the upstream response" "503"] { aUdm with nfType := "SMF" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfPassesTheOverloadOn.watch : Watch smfPassesTheOverloadOn where read := about "overload of an upstream server"

/-! ## Decisions -/

/-- A consumer that discovers a producer may use the load and capacity that the NRF gave to select the NF instance. -/
abbrev loadMayGuideSelection : Rule (Decided .selectsByLoadOrCapacity) where
  sources := [⟨"29.500", "6.3.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .nrfGaveLoadOrCapacity = true
  demands x := x.done = true
  respected := { circumstances := [(.nrfGaveLoadOrCapacity, true)], done := true }
  broken := { circumstances := [(.nrfGaveLoadOrCapacity, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def loadMayGuideSelection.watch : Watch loadMayGuideSelection where read := decided .selectsByLoadOrCapacity

/-- A node that supports LC-H includes 3gpp-Sbi-Lci in a message to its peer when the conditions to generate load control information are met; one that supports OLC-H includes 3gpp-Sbi-Oci when it detects that it is overloaded. -/
abbrev controlInfoIsSent : Rule (Decided .includesControlHeader) where
  sources := [⟨"29.500", "6.3.3.1"⟩, ⟨"29.500", "6.3.3.2"⟩, ⟨"29.500", "6.4.3.1"⟩, ⟨"29.500", "6.4.3.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ x.is .supportsFeature = true ∧ x.is .sendingConditionsMet = true
  demands x := x.done = true
  respected := { circumstances := [(.overloadControl, true), (.supportsFeature, true), (.sendingConditionsMet, true)], done := true }
  broken := { circumstances := [(.overloadControl, true), (.supportsFeature, true), (.sendingConditionsMet, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlInfoIsSent.watch : Watch controlInfoIsSent where read := decided .includesControlHeader

/-- 3gpp-Sbi-Lci and 3gpp-Sbi-Oci are sent whether or not the peer supports the feature. -/
abbrev peerSupportDoesNotMatter : Rule (Decided .leavesInfoOutForLackOfSupport) where
  sources := [⟨"29.500", "6.3.3.2"⟩, ⟨"29.500", "6.4.3.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ x.is .supportsFeature = true ∧ x.is .sendingConditionsMet = true ∧ x.isNot .peerSupportsFeature = true
  demands x := x.done = false
  respected := { circumstances := [(.loadControl, true), (.supportsFeature, true), (.sendingConditionsMet, true), (.peerSupportsFeature, false)], done := false }
  broken := { circumstances := [(.loadControl, true), (.supportsFeature, true), (.sendingConditionsMet, true), (.peerSupportsFeature, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def peerSupportDoesNotMatter.watch : Watch peerSupportDoesNotMatter where read := decided .leavesInfoOutForLackOfSupport

/-- Load and overload control information is piggybacked on a message that is sent to the peer anyway: it triggers no other signalling. -/
abbrev controlInfoIsPiggybacked : Rule (Decided .sendsMessageOnlyForInfo) where
  sources := [⟨"29.500", "6.3.3.2"⟩, ⟨"29.500", "6.4.3.1"⟩, ⟨"29.500", "6.4.3.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ x.is .sendingConditionsMet = true
  demands x := x.done = false
  respected := { circumstances := [(.overloadControl, true), (.sendingConditionsMet, true)], done := false }
  broken := { circumstances := [(.overloadControl, true), (.sendingConditionsMet, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlInfoIsPiggybacked.watch : Watch controlInfoIsPiggybacked where read := decided .sendsMessageOnlyForInfo

/-- A receiver that does not support LC-H, or OLC-H, ignores the header. -/
abbrev unsupportedInfoIsIgnored : Rule (Decided .ignoresControlHeader) where
  sources := [⟨"29.500", "6.3.3.2"⟩, ⟨"29.500", "6.4.3.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ x.isNot .supportsFeature = true
  demands x := x.done = true
  respected := { circumstances := [(.loadControl, true), (.supportsFeature, false)], done := true }
  broken := { circumstances := [(.loadControl, true), (.supportsFeature, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedInfoIsIgnored.watch : Watch unsupportedInfoIsIgnored where read := decided .ignoresControlHeader

/-- A node that supports LC-H balances its next requests by the load information with the most recent timestamp for each scope: a consumer among the candidate producers, with what the NRF or the producers gave; a client, an SCP or a SEPP among the SCPs or SEPPs that can be the next hop. -/
abbrev loadIsBalanced : Rule (Decided .balancesByMostRecentLoad) where
  sources := [⟨"29.500", "6.3.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .loadControl = true ∧ x.is .supportsFeature = true ∧ (x.is .aboutCandidateProducers = true ∨ x.is .aboutNextHops = true)
  demands x := x.done = true
  respected := { circumstances := [(.loadControl, true), (.supportsFeature, true), (.aboutNextHops, true)], done := true }
  broken := { circumstances := [(.loadControl, true), (.supportsFeature, true), (.aboutNextHops, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def loadIsBalanced.watch : Watch loadIsBalanced where read := decided .balancesByMostRecentLoad

/-- According to the policy of the operator, a SEPP may tell its own load or overload to a next hop NF or SCP in the same PLMN, to the peer SEPP, or to both. -/
abbrev seppMayTellItsState : Rule (Decided .advertisesOwnControlInfo) where
  sources := [⟨"29.500", "6.3.3.1"⟩, ⟨"29.500", "6.4.3.1"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.kind = .sepp ∧ (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ x.is .operatorPolicyAllows = true ∧ (x.is .toSamePlmnNextHop = true ∨ x.is .toPeerSepp = true)
  demands x := x.done = true
  respected := { kind := .sepp, circumstances := [(.loadControl, true), (.operatorPolicyAllows, true), (.toPeerSepp, true)], done := true }
  broken := { kind := .sepp, circumstances := [(.loadControl, true), (.operatorPolicyAllows, true), (.toPeerSepp, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppMayTellItsState.watch : Watch seppMayTellItsState where read := decided .advertisesOwnControlInfo

/-- With PRINS, the header with the load or overload of the SEPP itself is in the outer N32-f message, not within its content. -/
abbrev seppInfoIsInTheOuterMessage : Rule (Decided .putsInfoInOuterN32Message) where
  sources := [⟨"29.500", "6.3.3.1"⟩, ⟨"29.500", "6.4.3.1"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.kind = .sepp ∧ (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ x.is .prinsBetweenSepps = true ∧ x.is .toPeerSepp = true
  demands x := x.done = true
  respected := { kind := .sepp, circumstances := [(.overloadControl, true), (.prinsBetweenSepps, true), (.toPeerSepp, true)], done := true }
  broken := { kind := .sepp, circumstances := [(.overloadControl, true), (.prinsBetweenSepps, true), (.toPeerSepp, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppInfoIsInTheOuterMessage.watch : Watch seppInfoIsInTheOuterMessage where read := decided .putsInfoInOuterN32Message

/-- The sender ensures that new or updated load or overload control information reaches the receivers with a delay that lets it serve its purpose. -/
abbrev changesAreConveyedInTime : Rule (Decided .conveysChangeInTime) where
  sources := [⟨"29.500", "6.3.3.3"⟩, ⟨"29.500", "6.4.3.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ x.is .infoIsNewOrChanged = true
  demands x := x.done = true
  respected := { circumstances := [(.loadControl, true), (.infoIsNewOrChanged, true)], done := true }
  broken := { circumstances := [(.loadControl, true), (.infoIsNewOrChanged, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changesAreConveyedInTime.watch : Watch changesAreConveyedInTime where read := decided .conveysChangeInTime

/-- The sender may convey its overload control information when the receiver does not have the present value yet, periodically, or to restart the period of validity, or combine these approaches. -/
abbrev overloadInfoMayBeConveyedWhen : Rule (Decided .conveysOverloadInfo) where
  sources := [⟨"29.500", "6.4.3.3"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .overloadControl = true ∧ (x.is .notYetConveyed = true ∨ x.is .periodElapsed = true ∨ x.is .validityToRestart = true)
  demands x := x.done = true
  respected := { circumstances := [(.overloadControl, true), (.periodElapsed, true)], done := true }
  broken := { circumstances := [(.overloadControl, true), (.periodElapsed, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overloadInfoMayBeConveyedWhen.watch : Watch overloadInfoMayBeConveyedWhen where read := decided .conveysOverloadInfo

/-- A node that receives load or overload control information with different scopes, in one message or several, handles each independently: that of a set stays valid when that of an instance of the set is stored. -/
abbrev eachScopeIsHandledAlone : Rule (Decided .handlesEachInfoAlone) where
  sources := [⟨"29.500", "6.3.3.4.1"⟩, ⟨"29.500", "6.4.3.4.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ x.is .severalScopesReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.loadControl, true), (.severalScopesReceived, true)], done := true }
  broken := { circumstances := [(.loadControl, true), (.severalScopesReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachScopeIsHandledAlone.watch : Watch eachScopeIsHandledAlone where read := decided .handlesEachInfoAlone

/-- With load or overload information of overlapping scopes, a consumer applies to each candidate or target the information with the finer scope: that of the instance rather than of its set, that of the S-NSSAI and DNN rather than of the SMF. -/
abbrev finerScopeIsApplied : Rule (Decided .appliesFinerScope) where
  sources := [⟨"29.500", "6.3.3.4.4.2.1"⟩, ⟨"29.500", "6.4.3.4.1"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ x.is .overlappingScopes = true
  demands x := x.done = true
  respected := { circumstances := [(.overloadControl, true), (.overlappingScopes, true)], done := true }
  broken := { circumstances := [(.overloadControl, true), (.overlappingScopes, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def finerScopeIsApplied.watch : Watch finerScopeIsApplied where read := decided .appliesFinerScope

/-- With control by S-NSSAI and DNN, an SMF always includes in a message the full set of load, or overload, information applicable to the SMF instance, service instance or set, even if only a part of it changed. -/
abbrev fullSetIsSent : Rule (Decided .includesFullSet) where
  sources := [⟨"29.500", "6.3.3.4.1"⟩, ⟨"29.500", "6.4.3.4.1"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.nfType = "SMF" ∧ (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ x.is .controlBySlice = true
  demands x := x.done = true
  respected := { nfType := "SMF", circumstances := [(.loadControl, true), (.controlBySlice, true)], done := true }
  broken := { nfType := "SMF", circumstances := [(.loadControl, true), (.controlBySlice, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullSetIsSent.watch : Watch fullSetIsSent where read := decided .includesFullSet

/-- An SMF that sends overload information for S-NSSAIs and DNNs sends none for its whole instance, service instance or set unless it is applicable too. -/
abbrev wholeLevelOnlyIfApplicable : Rule (Decided .sendsInfoForWholeLevel) where
  sources := [⟨"29.500", "6.4.3.4.1"⟩]
  strength := .should
  actors := ["NF service producer"]
  applies x := x.nfType = "SMF" ∧ x.is .sliceInfoSent = true ∧ x.isNot .wholeLevelIsOverloaded = true
  demands x := x.done = false
  respected := { nfType := "SMF", circumstances := [(.sliceInfoSent, true), (.wholeLevelIsOverloaded, false)], done := false }
  broken := { nfType := "SMF", circumstances := [(.sliceInfoSent, true), (.wholeLevelIsOverloaded, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wholeLevelOnlyIfApplicable.watch : Watch wholeLevelOnlyIfApplicable where read := decided .sendsInfoForWholeLevel

/-- The receiver uses the Timestamp to put information that arrives out of order in its order, and to see whether it changed for this scope. -/
abbrev timestampOrdersTheInfo : Rule (Decided .ordersByTimestamp) where
  sources := [⟨"29.500", "6.3.3.4.2"⟩, ⟨"29.500", "6.4.3.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ x.is .storedForSameScope = true
  demands x := x.done = true
  respected := { circumstances := [(.loadControl, true), (.storedForSameScope, true)], done := true }
  broken := { circumstances := [(.loadControl, true), (.storedForSameScope, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timestampOrdersTheInfo.watch : Watch timestampOrdersTheInfo where read := decided .ordersByTimestamp

/-- The receiver overwrites the stored load or overload control information with that received for the same scope if it is more recent, together with the one stored for S-NSSAIs and DNNs of an SMF when the new one is for this SMF. -/
abbrev recentInfoReplacesTheStored : Rule (Decided .overwritesStoredInfo) where
  sources := [⟨"29.500", "6.3.3.4.2"⟩, ⟨"29.500", "6.4.3.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ (x.is .storedForSameScope = true ∨ x.is .storedForSliceOfScope = true) ∧ x.is .moreRecent = true
  demands x := x.done = true
  respected := { circumstances := [(.overloadControl, true), (.storedForSameScope, true), (.moreRecent, true)], done := true }
  broken := { circumstances := [(.overloadControl, true), (.storedForSameScope, true), (.moreRecent, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recentInfoReplacesTheStored.watch : Watch recentInfoReplacesTheStored where read := decided .overwritesStoredInfo

/-- The receiver discards load or overload control information whose Timestamp is the same as that of the information that it has for this scope, or older, and goes on with the stored one. -/
abbrev oldInfoIsDiscarded : Rule (Decided .overwritesStoredInfo) where
  sources := [⟨"29.500", "6.3.3.4.2"⟩, ⟨"29.500", "6.4.3.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ x.is .storedForSameScope = true ∧ x.isNot .moreRecent = true
  demands x := x.done = false
  respected := { circumstances := [(.loadControl, true), (.storedForSameScope, true), (.moreRecent, false)], done := false }
  broken := { circumstances := [(.loadControl, true), (.storedForSameScope, true), (.moreRecent, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oldInfoIsDiscarded.watch : Watch oldInfoIsDiscarded where read := decided .overwritesStoredInfo

/-- The sender updates the Timestamp of its overload control information when it modifies some information in it or wants to extend its period of validity, and not otherwise. -/
abbrev overloadTimestampFollowsChanges : Rule (Decided .updatesOverloadTimestamp) where
  sources := [⟨"29.500", "6.4.3.4.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .overloadControl = true
  demands x := x.done = (x.is .modifiesInfo || x.is .extendsValidity)
  respected := { circumstances := [(.overloadControl, true), (.modifiesInfo, true)], done := true }
  broken := { circumstances := [(.overloadControl, true), (.modifiesInfo, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overloadTimestampFollowsChanges.watch : Watch overloadTimestampFollowsChanges where read := decided .updatesOverloadTimestamp

/-- Overload control information says that its sender is overloaded, unless its reduction metric is 0: this says that the sender is not, or no longer, overloaded. -/
abbrev reductionTellsTheOverload : Rule (Decided .considersPeerOverloaded) where
  sources := [⟨"29.500", "6.4.3.4.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .overloadControl = true ∧ (x.is .reductionIsZero = true ∨ x.isNot .reductionIsZero = true)
  demands x := x.done = x.isNot .reductionIsZero
  respected := { circumstances := [(.overloadControl, true), (.reductionIsZero, false)], done := true }
  broken := { circumstances := [(.overloadControl, true), (.reductionIsZero, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reductionTellsTheOverload.watch : Watch reductionTellsTheOverload where read := decided .considersPeerOverloaded

/-- A message without 3gpp-Sbi-Oci does not mean that the overload has abated. -/
abbrev absenceIsNotTheEnd : Rule (Decided .considersOverloadEnded) where
  sources := [⟨"29.500", "6.4.3.4.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .overloadControl = true ∧ x.is .messageWithoutInfo = true
  demands x := x.done = false
  respected := { circumstances := [(.overloadControl, true), (.messageWithoutInfo, true)], done := false }
  broken := { circumstances := [(.overloadControl, true), (.messageWithoutInfo, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absenceIsNotTheEnd.watch : Watch absenceIsNotTheEnd where read := decided .considersOverloadEnded

/-- The timer of the period of validity restarts each time that new overload control information is received for the same scope. -/
abbrev validityStartsAgain : Rule (Decided .restartsValidityTimer) where
  sources := [⟨"29.500", "6.4.3.4.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .overloadControl = true ∧ x.is .storedForSameScope = true ∧ x.is .moreRecent = true
  demands x := x.done = true
  respected := { circumstances := [(.overloadControl, true), (.storedForSameScope, true), (.moreRecent, true)], done := true }
  broken := { circumstances := [(.overloadControl, true), (.storedForSameScope, true), (.moreRecent, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def validityStartsAgain.watch : Watch validityStartsAgain where read := decided .restartsValidityTimer

/-- With load control by S-NSSAI and DNN, Load-Metric is the present use, as a percentage of all the resources that the SMF has configured for the S-NSSAIs and DNNs indicated. -/
abbrev sliceLoadIsRelative : Rule (Decided .measuresLoadAgainstSliceResources) where
  sources := [⟨"29.500", "6.3.3.4.4.2.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.nfType = "SMF" ∧ x.is .loadControl = true ∧ x.is .controlBySlice = true
  demands x := x.done = true
  respected := { nfType := "SMF", circumstances := [(.loadControl, true), (.controlBySlice, true)], done := true }
  broken := { nfType := "SMF", circumstances := [(.loadControl, true), (.controlBySlice, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceLoadIsRelative.watch : Watch sliceLoadIsRelative where read := decided .measuresLoadAgainstSliceResources

/-- An NF that selects an SMF service instance for an S-NSSAI and DNN applies the overload information of this S-NSSAI and DNN if it is available. -/
abbrev sliceOverloadIsApplied : Rule (Decided .appliesSliceOverloadInfo) where
  sources := [⟨"29.500", "6.4.3.4.5.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .selectsSmfForSlice = true ∧ x.is .sliceInfoAvailable = true
  demands x := x.done = true
  respected := { circumstances := [(.selectsSmfForSlice, true), (.sliceInfoAvailable, true)], done := true }
  broken := { circumstances := [(.selectsSmfForSlice, true), (.sliceInfoAvailable, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceOverloadIsApplied.watch : Watch sliceOverloadIsApplied where read := decided .appliesSliceOverloadInfo

/-- A consumer that selects a producer that supports LC-H does not subscribe at the NRF to the changes in the load of this producer. -/
abbrev noLoadSubscriptionAtTheNrf : Rule (Decided .subscribesToLoadAtNrf) where
  sources := [⟨"29.500", "6.3.3.5.2"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := x.is .selectedProducerSupportsLcH = true
  demands x := x.done = false
  respected := { circumstances := [(.selectedProducerSupportsLcH, true)], done := false }
  broken := { circumstances := [(.selectedProducerSupportsLcH, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noLoadSubscriptionAtTheNrf.watch : Watch noLoadSubscriptionAtTheNrf where read := decided .subscribesToLoadAtNrf

/-- A producer that a consumer asks to reduce its signalling does so only for notifications and callback requests, not for the services that the same NF produces, whatever the scope. -/
abbrev onlyNotificationsAreReduced : Rule (Decided .reducesRequestsToItsServices) where
  sources := [⟨"29.500", "6.4.1"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.is .instructedByConsumer = true
  demands x := x.done = false
  respected := { circumstances := [(.instructedByConsumer, true)], done := false }
  broken := { circumstances := [(.instructedByConsumer, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyNotificationsAreReduced.watch : Watch onlyNotificationsAreReduced where read := decided .reducesRequestsToItsServices

/-- Overload control continues to allow for the preferential treatment of priority users and emergency services. -/
abbrev priorityUsersArePreferred : Rule (Decided .prefersPriorityUsers) where
  sources := [⟨"29.500", "6.4.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .enforcesOverloadControl = true ∧ (x.is .priorityUser = true ∨ x.is .emergencyService = true)
  demands x := x.done = true
  respected := { circumstances := [(.enforcesOverloadControl, true), (.priorityUser, true)], done := true }
  broken := { circumstances := [(.enforcesOverloadControl, true), (.priorityUser, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityUsersArePreferred.watch : Watch priorityUsersArePreferred where read := decided .prefersPriorityUsers

/-- Overload control may be performed with the status codes of responses, or with overload control information. -/
abbrev overloadControlHasTwoWays : Rule (Decided .performsOverloadControl) where
  sources := [⟨"29.500", "6.4.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .byStatusCodes = true ∨ x.is .byOverloadInfo = true
  demands x := x.done = true
  respected := { circumstances := [(.byStatusCodes, true)], done := true }
  broken := { circumstances := [(.byStatusCodes, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overloadControlHasTwoWays.watch : Watch overloadControlHasTwoWays where read := decided .performsOverloadControl

/-- To send fewer requests to an overloaded NF, the enforcing NF may reject a part of the requests, or redirect some to an alternative NF if possible. -/
abbrev trafficMayBeRejectedOrRedirected : Rule (Decided .abatesTraffic) where
  sources := [⟨"29.500", "6.4.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .enforcesOverloadControl = true ∧ (x.is .byRejecting = true ∨ x.is .byDiverting = true ∧ x.is .diversionPossible = true)
  demands x := x.done = true
  respected := { circumstances := [(.enforcesOverloadControl, true), (.byDiverting, true), (.diversionPossible, true), (.overloadReported, true)], done := true }
  broken := { circumstances := [(.enforcesOverloadControl, true), (.byDiverting, true), (.diversionPossible, true), (.overloadReported, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficMayBeRejectedOrRedirected.watch : Watch trafficMayBeRejectedOrRedirected where read := decided .abatesTraffic

/-- A node that receives 503 or 429, or overload control information with a reduction that is not null, reduces the requests that it sends to the overloaded peer, by throttling a part of them itself or by diverting them to an alternative. -/
abbrev trafficIsAbated : Rule (Decided .abatesTraffic) where
  sources := [⟨"29.500", "6.4.2.1"⟩, ⟨"29.500", "6.4.2.2"⟩, ⟨"29.500", "6.4.3.1"⟩, ⟨"29.500", "6.4.3.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.status = 503 ∨ x.status = 429 ∨ x.is .overloadReported = true
  demands x := x.done = true ∧ (x.is .byRejecting = true ∨ x.is .byDiverting = true)
  respected := { status := 503, circumstances := [(.byRejecting, true)], done := true }
  broken := { status := 503, circumstances := [(.byRejecting, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficIsAbated.watch : Watch trafficIsAbated where read := decided .abatesTraffic

/-- After 503 or 429, the consumer always prefers the diversion of traffic to throttling, if it is possible. -/
abbrev diversionComesFirst : Rule (Decided .divertsRatherThanThrottles) where
  sources := [⟨"29.500", "6.4.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := (x.status = 503 ∨ x.status = 429) ∧ x.is .diversionPossible = true
  demands x := x.done = true
  respected := { status := 503, circumstances := [(.diversionPossible, true)], done := true }
  broken := { status := 503, circumstances := [(.diversionPossible, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def diversionComesFirst.watch : Watch diversionComesFirst where read := decided .divertsRatherThanThrottles

/-- A client that abates a part of its traffic chooses it by the priority determined for each message. -/
abbrev abatementFollowsPriority : Rule (Decided .abatesByMessagePriority) where
  sources := [⟨"29.500", "6.4.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is .enforcesOverloadControl = true
  demands x := x.done = true
  respected := { circumstances := [(.enforcesOverloadControl, true)], done := true }
  broken := { circumstances := [(.enforcesOverloadControl, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def abatementFollowsPriority.watch : Watch abatementFollowsPriority where read := decided .abatesByMessagePriority

/-- Where regulation or the policy of the operator asks for it, requests of priority traffic and emergency are the last to be throttled: they are exempted as long as the reduction can be reached without them. -/
abbrev priorityRequestsComeLast : Rule (Decided .throttlesPriorityRequest) where
  sources := [⟨"29.500", "6.4.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := (x.is .priorityUser = true ∨ x.is .emergencyService = true) ∧ x.is .regulationOrPolicyProtectsIt = true ∧ x.is .otherRequestsSuffice = true
  demands x := x.done = false
  respected := { circumstances := [(.emergencyService, true), (.regulationOrPolicyProtectsIt, true), (.otherRequestsSuffice, true)], done := false }
  broken := { circumstances := [(.emergencyService, true), (.regulationOrPolicyProtectsIt, true), (.otherRequestsSuffice, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityRequestsComeLast.watch : Watch priorityRequestsComeLast where read := decided .throttlesPriorityRequest

/-- After 503, the consumer monitors the rejected and timed-out traffic in comparison with the traffic that the producer accepts. -/
abbrev rejectionsAreMonitored : Rule (Decided .monitorsRejectedTraffic) where
  sources := [⟨"29.500", "6.4.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.status = 503
  demands x := x.done = true
  respected := { status := 503, circumstances := [], done := true }
  broken := { status := 503, circumstances := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectionsAreMonitored.watch : Watch rejectionsAreMonitored where read := decided .monitorsRejectedTraffic

/-- After 503, the consumer abates the traffic in such a way that the rate between accepted and rejected requests improves with time, until all are accepted once the overload is over. -/
abbrev acceptedRateImproves : Rule (Decided .improvesAcceptedRate) where
  sources := [⟨"29.500", "6.4.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.status = 503
  demands x := x.done = true
  respected := { status := 503, circumstances := [], done := true }
  broken := { status := 503, circumstances := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptedRateImproves.watch : Watch acceptedRateImproves where read := decided .improvesAcceptedRate

/-- The client is responsible for the detection of infinite redirection loops. -/
abbrev clientDetectsLoops : Rule (Decided .detectsRedirectionLoops) where
  sources := [⟨"29.500", "6.4.2.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := 300 ≤ x.status ∧ x.status < 400
  demands x := x.done = true
  respected := { status := 307, circumstances := [], done := true }
  broken := { status := 307, circumstances := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clientDetectsLoops.watch : Watch clientDetectsLoops where read := decided .detectsRedirectionLoops

/-- A node does not redirect the requests that it reduces to another entity of the overloaded scope. -/
abbrev noRedirectionWithinTheScope : Rule (Decided .redirectsToThisEntity) where
  sources := [⟨"29.500", "6.4.3.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .overloadReported = true ∧ x.is .toSameScope = true
  demands x := x.done = false
  respected := { circumstances := [(.overloadReported, true), (.toSameScope, true)], done := false }
  broken := { circumstances := [(.overloadReported, true), (.toSameScope, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRedirectionWithinTheScope.watch : Watch noRedirectionWithinTheScope where read := decided .redirectsToThisEntity

/-- A request that is throttled and not redirected fails as if the destination had rejected it. -/
abbrev throttledRequestFails : Rule (Decided .treatsAsRejectedByDestination) where
  sources := [⟨"29.500", "6.4.3.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .requestThrottled = true
  demands x := x.done = true
  respected := { circumstances := [(.requestThrottled, true)], done := true }
  broken := { circumstances := [(.requestThrottled, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def throttledRequestFails.watch : Watch throttledRequestFails where read := decided .treatsAsRejectedByDestination

/-- Message throttling applies only to requests, notification requests included, not to responses. -/
abbrev responsesAreNotThrottled : Rule (Decided .throttlesMessage) where
  sources := [⟨"29.500", "6.4.3.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .messageIsResponse = true
  demands x := x.done = false
  respected := { circumstances := [(.messageIsResponse, true)], done := false }
  broken := { circumstances := [(.messageIsResponse, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responsesAreNotThrottled.watch : Watch responsesAreNotThrottled where read := decided .throttlesMessage

/-- With OLC-H, network functions support and use the Loss algorithm. -/
abbrev lossAlgorithmIsUsed : Rule (Decided .usesLossAlgorithm) where
  sources := [⟨"29.500", "6.4.3.5.1"⟩, ⟨"29.500", "6.4.3.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .overloadControl = true ∧ x.is .supportsFeature = true
  demands x := x.done = true
  respected := { circumstances := [(.overloadControl, true), (.supportsFeature, true)], done := true }
  broken := { circumstances := [(.overloadControl, true), (.supportsFeature, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lossAlgorithmIsUsed.watch : Watch lossAlgorithmIsUsed where read := decided .usesLossAlgorithm

/-- An overloaded node asks its peers to send fewer requests by giving the percentage of the reduction as Overload-Reduction-Metric. -/
abbrev reductionIsAskedInPercent : Rule (Decided .asksByReductionPercentage) where
  sources := [⟨"29.500", "6.4.3.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .sentOverloadInfo = true
  demands x := x.done = true
  respected := { circumstances := [(.sentOverloadInfo, true)], done := true }
  broken := { circumstances := [(.sentOverloadInfo, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reductionIsAskedInPercent.watch : Watch reductionIsAskedInPercent where read := decided .asksByReductionPercentage

/-- A consumer that accepts Extend-Registration-Timer extends the registration timers of the UEs during the Period-of-Validity, and not after it. -/
abbrev registrationTimersFollowTheValidity : Rule (Decided .extendsRegistrationTimers) where
  sources := [⟨"29.500", "5.2.3.2.9"⟩, ⟨"29.500", "6.4.3.4.6"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is .timerExtensionAccepted = true ∧ (x.is .withinPeriodOfValidity = true ∨ x.isNot .withinPeriodOfValidity = true)
  demands x := x.done = x.is .withinPeriodOfValidity
  respected := { circumstances := [(.timerExtensionAccepted, true), (.withinPeriodOfValidity, true)], done := true }
  broken := { circumstances := [(.timerExtensionAccepted, true), (.withinPeriodOfValidity, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationTimersFollowTheValidity.watch : Watch registrationTimersFollowTheValidity where read := decided .extendsRegistrationTimers

/-- An NF that supports LC-H, or OLC-H, indicates it when it registers with the NRF or updates its registration. -/
abbrev supportIsRegistered : Rule (Decided .indicatesSupportToNrf) where
  sources := [⟨"29.500", "6.3.3.5.1"⟩, ⟨"29.500", "6.4.3.6.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ x.is .supportsFeature = true ∧ x.is .registersAtNrf = true
  demands x := x.done = true
  respected := { circumstances := [(.loadControl, true), (.supportsFeature, true), (.registersAtNrf, true)], done := true }
  broken := { circumstances := [(.loadControl, true), (.supportsFeature, true), (.registersAtNrf, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def supportIsRegistered.watch : Watch supportIsRegistered where read := decided .indicatesSupportToNrf

/-- In its answer to a discovery, the NRF indicates to the consumer that a producer supports LC-H, or OLC-H. -/
abbrev nrfTellsTheSupport : Rule (Decided .indicatesSupportToConsumer) where
  sources := [⟨"29.500", "6.3.3.5.1"⟩, ⟨"29.500", "6.4.3.6.1"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.nfType = "NRF" ∧ (x.is .loadControl = true ∨ x.is .overloadControl = true) ∧ x.is .answersDiscovery = true ∧ x.is .producerSupportsFeature = true
  demands x := x.done = true
  respected := { nfType := "NRF", circumstances := [(.loadControl, true), (.answersDiscovery, true), (.producerSupportsFeature, true)], done := true }
  broken := { nfType := "NRF", circumstances := [(.loadControl, true), (.answersDiscovery, true), (.producerSupportsFeature, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfTellsTheSupport.watch : Watch nrfTellsTheSupport where read := decided .indicatesSupportToConsumer

/-- In its answer to a discovery, the NRF may give the capacity and the load of the NF instance or of the NF service instance. -/
abbrev nrfMayGiveTheLoad : Rule (Decided .givesLoadOrCapacity) where
  sources := [⟨"29.500", "6.3.2"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.nfType = "NRF" ∧ x.is .answersDiscovery = true ∧ x.is .hasLoadOrCapacity = true
  demands x := x.done = true
  respected := { nfType := "NRF", circumstances := [(.answersDiscovery, true), (.hasLoadOrCapacity, true)], done := true }
  broken := { nfType := "NRF", circumstances := [(.answersDiscovery, true), (.hasLoadOrCapacity, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfMayGiveTheLoad.watch : Watch nrfMayGiveTheLoad where read := decided .givesLoadOrCapacity

/-- The congestion control of TCP may be used between two TCP endpoints, and the flow control and stream limits of HTTP/2 may be configured for congestion control of a connection. -/
abbrev transportMayControlCongestion : Rule (Decided .usesTransportCongestionControl) where
  sources := [⟨"29.500", "6.4.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .hasConnectionToPeer = true
  demands x := x.done = true
  respected := { circumstances := [(.hasConnectionToPeer, true)], done := true }
  broken := { circumstances := [(.hasConnectionToPeer, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportMayControlCongestion.watch : Watch transportMayControlCongestion where read := decided .usesTransportCongestionControl

end FiveG.Sbi
