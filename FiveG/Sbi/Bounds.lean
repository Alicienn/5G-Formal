import FiveG.Sbi.GeneralSubjects
import FiveG.Sbi.IndirectSubjects
import FiveG.Sbi.Subjects

/-! Demands of 29.500 clauses 4 and 5 that a second reading found without a rule: the messages to which some headers and parameters are confined, what Allow, a client credentials assertion, 3gpp-Sbi-Correlation-Info, 3gpp-Sbi-Interplmn-Purpose and 3gpp-Sbi-Other-Access-Scopes must say, the discovery headers of a request to another PLMN, and when an SCP or a SEPP may answer NF_CONGESTION_RISK. -/
namespace FiveG.Sbi
open FiveG.Gtpu (say)

/-! ## The service framework -/

/-- A consumer and a producer may talk through an SCP, as they may talk directly. -/
abbrev communicationMayGoThroughAnScp : Rule (Decided .communicatesIndirectly) where
  sources := [⟨"29.500", "4.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .usesOtherFunction = true
  demands x := x.done = true
  respected := { circumstances := [(.usesOtherFunction, true)], done := true }
  broken := { circumstances := [(.usesOtherFunction, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def communicationMayGoThroughAnScp.watch : Watch communicationMayGoThroughAnScp where read := decided .communicatesIndirectly

/-- A producer stores and uses an NF Service Advertisement URI only if it received one and the policy of the operator lets it: neither of the two is known to be missing. -/
abbrev advertisedUriNeedsThePolicy : Rule (Decided .usesAdvertisedUri) where
  sources := [⟨"29.500", "4.3.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.done = true
  demands x := x.isNot .operatorPolicyAllows = false ∧ x.isNot .advertisedUriReceived = false
  respected := { circumstances := [(.advertisedUriReceived, true), (.operatorPolicyAllows, true)], done := true }
  broken := { circumstances := [(.advertisedUriReceived, true), (.operatorPolicyAllows, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def advertisedUriNeedsThePolicy.watch : Watch advertisedUriNeedsThePolicy where read := decided .usesAdvertisedUri

/-! ## Allow -/

/-- The methods that the resource of the request supports, as far as the sender of the response knows them: from what it found in the request, or as a fact. -/
def methodsOfTarget {h : String} (x : About h) : List String :=
  (x.sent.found.flatMap fun | .methodNotForResource l => l | _ => []) ++ x.known "methods of the target resource"

/-- The Allow header of a response names the methods that the target resource supports, all of them and no other, when the sender knows them. -/
abbrev allowListsTheMethods : Rule (About "allow") where
  sources := [⟨"29.500", "5.2.2.2"⟩]
  strength := .must
  actors := ["NF service producer", "NF service consumer"]
  applies x := x.sent.isRequest = false ∧ x.sent.hasHeader "allow" = true ∧ methodsOfTarget x ≠ []
  demands x := listsExactly (x.sent.header "allow") (methodsOfTarget x) = true
  respected := { sent := { sender := aUdm, next := some anAmf, request := { aGet with method := "PUT" }, response := some (aResponse 405 [("allow", "GET, PATCH")]), found := [.methodNotForResource ["GET", "PATCH"]] } }
  broken := { sent := { sender := aUdm, next := some anAmf, request := { aGet with method := "PUT" }, response := some (aResponse 405 [("allow", "GET")]), found := [.methodNotForResource ["GET", "PATCH"]] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowListsTheMethods.watch : Watch allowListsTheMethods where read := about "allow"

/-! ## What a relay changes in 3gpp-Sbi-NF-Peer-Info -/

/-- A relay that carries 3gpp-Sbi-NF-Peer-Info on changes nothing in it but the parameters of the SCPs and SEPPs, and the destination when it selected or reselected the receiver. -/
abbrev relaysChangeOnlyTheirPeers : Rule RelayedMessage where
  sources := [⟨"29.500", "5.2.3.2.1"⟩, ⟨"29.500", "6.13.3.2"⟩]
  strength := .should
  actors := ["SCP", "SEPP"]
  applies x := (headerIn x.received "3gpp-sbi-nf-peer-info").isSome = true ∧ x.sent.hasHeader "3gpp-sbi-nf-peer-info" = true
  demands x := ∀ p ∈ changedPeers x, p ∈ ["srcscp", "srcsepp", "dstscp", "dstsepp"] ∨ SbiFact.selected ∈ x.sent.facts ∧ p ∈ ["dstinst", "dstservinst", "dstfqdn"]
  respected := fullRelay
  broken := scpRelays [("3gpp-sbi-nf-peer-info", "srcinst=a")] [("3gpp-sbi-nf-peer-info", "srcinst=b")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relaysChangeOnlyTheirPeers.watch : Watch relaysChangeOnlyTheirPeers where read := inMessages relayedMessages

/-! ## servname in a Routing Binding Indication -/

/-- A Routing Binding Indication has servname only in a notification or callback request. -/
abbrev servnameOnlyInCallbacks : Rule BindingSent where
  sources := [⟨"29.500", "5.2.3.2.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.routing = true ∧ x.gives "servname" = true
  demands x := x.inCallback = true
  respected := { routing := true, parameters := parsed "bl=nf-set; nfset=set1.amfset; servname=namf-comm", inCallback := true }
  broken := { routing := true, parameters := parsed "bl=nf-set; nfset=set1.amfset; servname=namf-comm" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servnameOnlyInCallbacks.watch : Watch servnameOnlyInCallbacks where read := inMessages bindingsSent

/-! ## Discovery headers towards another PLMN -/

/-- A PLMN ID as `SbiNode` writes a network, not an SNPN ID. -/
def isPlmnId (s : String) : Bool := s != "" && (s.toList.filter (· == '-')).length == 1
/-- The sender is in a PLMN, and the target is known to be in another PLMN. -/
def crossesPlmns (x : SbiSent) : Bool :=
  isPlmnId x.sender.network && !(x.knows "target network").isEmpty && (x.knows "target network").all fun n => isPlmnId n && n != x.sender.network

/-- When the request goes to an SCP with discovery headers and the target is in another PLMN than the requester, the discovery headers include target-plmn-list and requester-plmn-list, as 29.510 Table 6.2.3.2.3.1-1 asks of these parameters in that case. -/
abbrev crossPlmnFactorsAreThere : Rule (About "discovery headers between PLMNs") where
  sources := [⟨"29.500", "5.2.3.2.7"⟩, ⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.sent.isRequest = true ∧ isIndirect x.sent.facts = true ∧ x.sent.next.all (·.kind == .scp) = true ∧ discoveryIn x.sent.headers ≠ [] ∧ crossesPlmns x.sent = true
  demands x := ∀ n ∈ ["target-plmn-list", "requester-plmn-list"], n ∈ (discoveryIn x.sent.headers).map (·.1)
  respected := { sent := { sender := anAmf, next := some anScp, request := aGet [("3gpp-sbi-discovery-target-nf-type", "UDM"), ("3gpp-sbi-discovery-requester-nf-type", "AMF"),
      ("3gpp-sbi-discovery-target-plmn-list", "[{\"mcc\":\"999\",\"mnc\":\"01\"}]"), ("3gpp-sbi-discovery-requester-plmn-list", "[{\"mcc\":\"123\",\"mnc\":\"45\"}]")],
                            facts := [.communication .delegated, .known "target network" "999-01"] } }
  broken := { sent := { sender := anAmf, next := some anScp, request := aGet [("3gpp-sbi-discovery-target-nf-type", "UDM"), ("3gpp-sbi-discovery-requester-nf-type", "AMF")],
                            facts := [.communication .delegated, .known "target network" "999-01"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def crossPlmnFactorsAreThere.watch : Watch crossPlmnFactorsAreThere where read := about "discovery headers between PLMNs"

/-- An SNPN ID as `SbiNode` writes a network: a PLMN ID, a hyphen and the NID. -/
def isSnpnId (s : String) : Bool := s != "" && (s.toList.filter (· == '-')).length == 2
/-- The sender belongs to an SNPN, and the target is known to be in another network. -/
def fromSnpnElsewhere (x : SbiSent) : Bool := isSnpnId x.sender.network && !(x.knows "target network").isEmpty && (x.knows "target network").all (· != x.sender.network)
/-- The target is known to be in an SNPN. -/
def towardsSnpn (x : SbiSent) : Bool := !(x.knows "target network").isEmpty && (x.knows "target network").all isSnpnId

/-- When the request goes to an SCP with discovery headers, they include requester-snpn-list if the requester belongs to an SNPN and looks for services of another network, and target-snpn if the services looked for are those of an SNPN, as 29.510 Table 6.2.3.2.3.1-1 asks of these parameters. -/
abbrev snpnFactorsAreThere : Rule (About "discovery headers of SNPNs") where
  sources := [⟨"29.500", "5.2.3.2.7"⟩, ⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.sent.isRequest = true ∧ isIndirect x.sent.facts = true ∧ x.sent.next.all (·.kind == .scp) = true ∧ discoveryIn x.sent.headers ≠ [] ∧ (fromSnpnElsewhere x.sent = true ∨ towardsSnpn x.sent = true)
  demands x := (fromSnpnElsewhere x.sent = true → "requester-snpn-list" ∈ (discoveryIn x.sent.headers).map (·.1)) ∧ (towardsSnpn x.sent = true → "target-snpn" ∈ (discoveryIn x.sent.headers).map (·.1))
  respected := { sent := { sender := { anAmf with network := "123-45-000007ed9d5" }, next := some anScp, request := aGet [("3gpp-sbi-discovery-target-nf-type", "UDM"), ("3gpp-sbi-discovery-requester-nf-type", "AMF"),
      ("3gpp-sbi-discovery-requester-snpn-list", "[{\"mcc\":\"123\",\"mnc\":\"45\",\"nid\":\"000007ed9d5\"}]"), ("3gpp-sbi-discovery-target-snpn", "{\"mcc\":\"999\",\"mnc\":\"01\",\"nid\":\"000007ed9d6\"}")],
                            facts := [.communication .delegated, .known "target network" "999-01-000007ed9d6"] } }
  broken := { sent := { sender := { anAmf with network := "123-45-000007ed9d5" }, next := some anScp, request := aGet [("3gpp-sbi-discovery-target-nf-type", "UDM"), ("3gpp-sbi-discovery-requester-nf-type", "AMF")],
                            facts := [.communication .delegated, .known "target network" "999-01"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnFactorsAreThere.watch : Watch snpnFactorsAreThere where read := about "discovery headers of SNPNs"

/-! ## A signed assertion -/

/-- The same claims as `anAssertion`, with a JOSE header that names no signature algorithm. -/
def unsignedAssertion : String := "eyJhbGciOiJub25lIiwieDV1IjoiaHR0cHM6Ly9hLmV4YW1wbGUvYyJ9.eyJzdWIiOiI1NDgwNDUxOC00MTkxLTQ2YjMtOTU1Yy1hYzYzMWY5NTNlZDgiLCJpYXQiOjE3MDAwMDAwMDAsImV4cCI6MTcwMDAwMDYwMCwiYXVkIjpbIk5SRiIsIlVETSJdfQ.c2ln"

/-- A client credentials assertion is signed with JWS: its JOSE header names, in alg, an algorithm that is not "none". Whether the signature itself is right needs the certificate, which a capture does not show. -/
abbrev assertionIsSigned : Rule AssertionSent where
  sources := [⟨"29.500", "5.2.3.2.11"⟩, ⟨"29.500", "5.2.3.2.22"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies _ := True
  demands x := x.head.one "alg" (fun j => j.string?.any (· != "none")) = true
  respected := { token := anAssertion }
  broken := { token := unsignedAssertion }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionIsSigned.watch : Watch assertionIsSigned where read := inMessages assertionsSent

/-! ## Headers confined to some messages -/

/-- The headers that the text lets a sender put only in some messages, each with one place where it may be; a header may have several. What is not known never counts against a message.
* 3gpp-Sbi-Max-Rsp-Time: in a request. 3gpp-Sbi-Response-Info: in a response.
* 3gpp-Sbi-Request-Info: in a request, put there by an NF or an SCP, or received with the request that is carried on.
* 3gpp-Sbi-Selection-Info: in a request not known to go directly, put there by an NF, or carried on. 3gpp-Sbi-Retry-Info: in a request not known to go directly.
* 3gpp-Sbi-Other-Access-Scopes: in a service request not known to go otherwise than through an SCP that discovers the target.
* 3gpp-Sbi-Interplmn-Purpose: in a request whose target is not known to be in the network of its sender, or carried on.
* 3gpp-Sbi-Binding-Indication-Notify-Restricted: in a service request put there by an NF not known not to be an intermediate NF, or carried on. -/
def boundedHeaders : List HeaderUse := [
  ⟨"3gpp-sbi-max-rsp-time", fun x => x.isRequest⟩,
  ⟨"3gpp-sbi-response-info", fun x => !x.isRequest⟩,
  ⟨"3gpp-sbi-request-info", fun x => x.isRequest && (x.from_ .nf || x.from_ .scp || (x.receivedHeader "3gpp-sbi-request-info").isSome)⟩,
  ⟨"3gpp-sbi-selection-info", fun x => x.isRequest && routeOf x.facts != some .direct && (x.from_ .nf || (x.receivedHeader "3gpp-sbi-selection-info").isSome)⟩,
  ⟨"3gpp-sbi-retry-info", fun x => x.isRequest && routeOf x.facts != some .direct⟩,
  ⟨"3gpp-sbi-other-access-scopes", fun x => x.isServiceRequest && (routeOf x.facts == none || routeOf x.facts == some .delegated)⟩,
  ⟨"3gpp-sbi-interplmn-purpose", fun x => x.isRequest && ((x.knows "target network").isEmpty || x.toOtherNetwork || (x.receivedHeader "3gpp-sbi-interplmn-purpose").isSome)⟩,
  ⟨"3gpp-sbi-binding-indication-notify-restricted", fun x => x.isServiceRequest &&
    (x.from_ .nf && !x.facts.contains (.holds .isIntermediateNf false) || (x.receivedHeader "3gpp-sbi-binding-indication-notify-restricted").isSome)⟩]
/-- The message has one of these headers. -/
def hasBounded (l : List HeaderUse) (x : SbiSent) : Bool := l.any fun u => x.hasHeader u.header
/-- Each of these headers that the message has is in one of the places given for it. -/
def staysInPlace (l : List HeaderUse) (x : SbiSent) : Bool := l.all fun u => !x.hasHeader u.header || l.any fun v => v.header == u.header && v.inThese x

/-- A message has the headers of `boundedHeaders` only in the places that the text gives them. -/
abbrev boundedHeadersStayInPlace : Rule SbiSent where
  sources := [⟨"29.500", "5.2.3.3.1"⟩, ⟨"29.500", "5.2.3.3.10"⟩, ⟨"29.500", "5.2.3.3.12"⟩, ⟨"29.500", "5.2.3.3.13"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := hasBounded boundedHeaders x = true
  demands x := staysInPlace boundedHeaders x = true
  respected := fullSubscription
  broken := { sender := anAmf, next := some anScp, request := aGet [("3gpp-sbi-retry-info", "no-retries")], asked := [.communication .direct], facts := [.communication .direct] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def boundedHeadersStayInPlace.watch : Watch boundedHeadersStayInPlace where read := inMessages fun x => [x]

/-! ## Correlation information -/

/-- The identifiers of the UE of the message that its sender knows, each with its type. -/
def ueIdentifiersKnown {h : String} (x : About h) : List (String × String) :=
  (x.known "SUPI" ++ x.known "UE identifier" ++ x.known "stored UE identifier").flatMap correlations

/-- Correlation information is about the UE of the message: when the sender knows an identifier of this UE of some type, a value of this type in 3gpp-Sbi-Correlation-Info is that identifier. -/
abbrev correlationNamesTheUe : Rule (About "3gpp-sbi-correlation-info") where
  sources := [⟨"29.500", "5.2.3.3.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.originates = true ∧ ueIdentifiersKnown x ≠ []
  demands x := ∀ i ∈ identifiersIn x.value, (ueIdentifiersKnown x).any (·.1 == i.1) = true → i ∈ ueIdentifiersKnown x
  respected := { sent := asksFor anAmf (aGet (aboutUe supi)) [.known "SUPI" supi] }
  broken := { sent := asksFor anAmf (aGet (aboutUe "imsi-345012123123124")) [.known "SUPI" supi] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def correlationNamesTheUe.watch : Watch correlationNamesTheUe where read := about "3gpp-sbi-correlation-info"

/-! ## The purpose between PLMNs -/

/-- The values of the enumeration N32Purpose of 29.573 6.1.5.3.9, and INDIRECT_NETWORK_SHARING, which the ABNF of 29.500 5.2.3.3.11 names beside them. -/
def n32Purposes : List String := ["ROAMING", "INTER_PLMN_MOBILITY", "SMS_INTERCONNECT", "ROAMING_TEST", "INTER_PLMN_MOBILITY_TEST", "SMS_INTERCONNECT_TEST", "SNPN_INTERCONNECT",
  "SNPN_INTERCONNECT_TEST", "DISASTER_ROAMING", "DISASTER_ROAMING_TEST", "DATA_ANALYTICS_EXCHANGE", "DATA_ANALYTICS_EXCHANGE_TEST", "SUBSCRIPTION_BASED_ROUTING", "INDIRECT_NETWORK_SHARING"]
/-- The purpose in 3gpp-Sbi-Interplmn-Purpose is a value of N32Purpose (`n32Purposes`), in any case of its letters. -/
abbrev purposeIsAnN32Purpose : Rule CustomHeader where
  sources := [⟨"29.500", "5.2.3.3.11"⟩, ⟨"29.500", "6.14.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.name = "3gpp-sbi-interplmn-purpose"
  demands x := n32Purposes.any (sameText (purposeIn x.value)) = true
  respected := ⟨"3gpp-sbi-interplmn-purpose", "ROAMING: usecaseA"⟩
  broken := ⟨"3gpp-sbi-interplmn-purpose", "SIGHTSEEING: usecaseA"⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def purposeIsAnN32Purpose.watch : Watch purposeIsAnN32Purpose where read := inMessages customHeaders

/-! ## The idempotency key -/

/-- An idempotency key is only in a request whose method is not idempotent, put there by the NF that is the client, or carried on unchanged by a relay that received it. -/
abbrev idempotencyKeyIsForNonIdempotent : Rule (About "3gpp-sbi-request-info") where
  sources := [⟨"29.500", "5.2.3.3.1"⟩, ⟨"29.500", "5.2.3.3.12"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.sent.isRequest = true ∧ (SbiState.idempotencyKey x.sent.headers).isSome = true
  demands x := isIdempotent x.sent.request.method = false ∧ (x.sent.from_ .nf = true ∨ (x.sent.carried.bind SbiState.idempotencyKey).isSome = true)
  respected := { sent := { sender := anAmf, next := some aUdm, request := aPost [("3gpp-sbi-request-info", "idempotency-key=k1")] } }
  broken := { sent := { sender := anAmf, next := some aUdm, request := aGet [("3gpp-sbi-request-info", "idempotency-key=k1")] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def idempotencyKeyIsForNonIdempotent.watch : Watch idempotencyKeyIsForNonIdempotent where read := about "3gpp-sbi-request-info"

/-! ## Other access scopes -/

/-- The NF service names of the producer of the request, as its sender knows them. -/
def producerServices {h : String} (x : About h) : List String := x.known "service names of the producer"

/-- Each scope of 3gpp-Sbi-Other-Access-Scopes is an NF service name of the producer, or a scope of a resource or an operation of one of these APIs, written as the service name, a colon and the rest. Case matters. -/
abbrev otherScopesAreOfTheProducer : Rule (About "3gpp-sbi-other-access-scopes") where
  sources := [⟨"29.500", "5.2.3.3.14"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.sent.isRequest = true ∧ x.sent.originates = true ∧ x.value.isSome = true ∧ producerServices x ≠ []
  demands x := ∀ s ∈ scopeList x.value, s ∈ producerServices x ∨ ∃ n ∈ producerServices x, s.startsWith (n ++ ":") = true
  respected := { sent := asksFor anAmf (aGet [("3gpp-sbi-other-access-scopes", "nudm-sdm nudm-sdm:am-data:read")]) [.known "service names of the producer" "nudm-sdm"] }
  broken := { sent := asksFor anAmf (aGet [("3gpp-sbi-other-access-scopes", "nudm-sdm namf-comm")]) [.known "service names of the producer" "nudm-sdm"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherScopesAreOfTheProducer.watch : Watch otherScopesAreOfTheProducer where read := about "3gpp-sbi-other-access-scopes"

/-! ## NF_CONGESTION_RISK -/

/-- An SCP or a SEPP that found what was wrong with a request answers 429 with the cause NF_CONGESTION_RISK only if it found that the consumer sends excessive traffic, or found this error as such. When nothing found is written, nothing is said. -/
abbrev congestionRiskNeedsExcessiveTraffic : Rule RequestOutcome where
  sources := [⟨"29.500", "5.2.7.4"⟩]
  strength := .must
  actors := ["SCP", "SEPP"]
  applies x := (x.node = .scp ∨ x.node = .sepp) ∧ x.status = 429 ∧ x.cause = some "NF_CONGESTION_RISK" ∧ x.found ≠ []
  demands x := SbiFinding.excessiveTraffic ∈ x.found ∨ "NF_CONGESTION_RISK" ∈ x.failures
  respected := { node := .scp, method := "POST", found := [.excessiveTraffic], answer := errorAnswer 429 "NF_CONGESTION_RISK" }
  broken := { node := .sepp, method := "POST", found := [.tooLarge], answer := errorAnswer 429 "NF_CONGESTION_RISK" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def congestionRiskNeedsExcessiveTraffic.watch : Watch congestionRiskNeedsExcessiveTraffic where read := inMessages outcomes

/-! ## Subjects -/

/-- A delegated request of an AMF to a UDM of another PLMN through an SCP, answered 405; a notification with a Routing Binding Indication; a request that the SCP refuses for excessive traffic. -/
def boundsScenario : List Event :=
  let common : List (String × String) := [("user-agent", "AMF"), ("3gpp-sbi-discovery-target-nf-type", "UDM"), ("3gpp-sbi-discovery-requester-nf-type", "AMF"),
    ("3gpp-sbi-discovery-target-plmn-list", "[{\"mcc\":\"999\",\"mnc\":\"01\"}]"), ("3gpp-sbi-discovery-requester-plmn-list", "[{\"mcc\":\"123\",\"mnc\":\"45\"}]"),
    ("3gpp-sbi-request-info", "idempotency-key=k1"), ("3gpp-sbi-retry-info", "no-retries"), ("3gpp-sbi-selection-info", "not-select-nfinst=" ++ instanceB),
    ("3gpp-sbi-other-access-scopes", "nudm-sdm nudm-sdm:am-data:read"), ("3gpp-sbi-interplmn-purpose", "ROAMING: usecaseA"), ("3gpp-sbi-correlation-info", supi),
    ("3gpp-sbi-client-credentials", anAssertion), ("3gpp-sbi-max-rsp-time", "10000")]
  [say 1 1 "AMF" (SbiAct.configured anAmf), say 2 2 "SCP" (SbiAct.configured anScp), say 3 3 "UDM" (SbiAct.configured aUdm),
   asks 4 4 "AMF" "SCP" 1 (aPost (("3gpp-sbi-nf-peer-info", "srcinst=" ++ instanceA ++ "; dstscp=SCP-scp1.example.com") :: common))
     [.communication .delegated, .known "target network" "999-01", .known "service names of the producer" "nudm-sdm", .known "SUPI" supi],
   asks 5 5 "SCP" "UDM" 2 (aPost (("via", "2.0 SCP-scp1.example.com") :: ("3gpp-sbi-nf-peer-info", "srcinst=" ++ instanceA ++ "; srcscp=SCP-scp1.example.com; dstinst=" ++ instanceB) :: common)) [.selected] (some 1),
   say 6 6 "UDM" (SbiAct.finds 2 (.methodNotForResource ["GET", "PUT"])),
   answers 7 7 "UDM" "SCP" 2 (aResponse 405 [("allow", "GET, PUT")] "{}"),
   answers 8 8 "SCP" "AMF" 1 (aResponse 405 [("allow", "GET, PUT"), ("via", "2.0 SCP-scp1.example.com")] "{}") [] (some 2),
   asks 9 9 "UDM" "SCP" 3 (aPost [("3gpp-sbi-routing-binding", "bl=nf-set; nfset=set1.amfset; servname=namf-comm"), ("3gpp-sbi-callback", "Nudm_SDM_Notification; apiversion=2")])
     [.communication .indirect, .callback "Nudm_SDM_Notification" 2],
   asks 10 10 "AMF" "SCP" 4 (aPost []) [.communication .indirect],
   say 11 11 "SCP" (SbiAct.finds 4 .excessiveTraffic),
   answers 12 12 "SCP" "AMF" 4 (aResponse 429 [] "{\"cause\":\"NF_CONGESTION_RISK\"}")]

def boundsSubject : Subject where
  title := "5G services: where some headers may go, and what they say"
  members := [⟨allowListsTheMethods.watch⟩, ⟨relaysChangeOnlyTheirPeers.watch⟩, ⟨servnameOnlyInCallbacks.watch⟩, ⟨crossPlmnFactorsAreThere.watch⟩, ⟨assertionIsSigned.watch⟩,
    ⟨boundedHeadersStayInPlace.watch⟩, ⟨correlationNamesTheUe.watch⟩, ⟨purposeIsAnN32Purpose.watch⟩, ⟨idempotencyKeyIsForNonIdempotent.watch⟩, ⟨otherScopesAreOfTheProducer.watch⟩,
    ⟨congestionRiskNeedsExcessiveTraffic.watch⟩]
  scenario := boundsScenario
  together := Or.inr (by decide +kernel)

def snpnDiscoverySubject : Subject where
  title := "5G services: discovery headers of a requester or a target in an SNPN"
  members := [⟨snpnFactorsAreThere.watch⟩]
  scenario := courseOfMessage 1 snpnFactorsAreThere.respected
  together := Or.inr (by decide +kernel)

def frameworkBoundsSubject : Subject where
  title := "5G services: how a consumer reaches a producer, and the use of advertised URIs"
  members := [⟨communicationMayGoThroughAnScp.watch⟩, ⟨advertisedUriNeedsThePolicy.watch⟩]
  scenario := courseOf 1 communicationMayGoThroughAnScp.respected ++ courseOf 2 advertisedUriNeedsThePolicy.respected
  together := Or.inr (by decide +kernel)

/-! ## Pairs -/

def backupAmfIsWithoutSet_with_servnameOnlyInCallbacks : Agree backupAmfIsWithoutSet servnameOnlyInCallbacks :=
  ⟨{ routing := true, parameters := parsed "bl=nf-instance; nfinst=a; servname=namf-comm; backupamfinst=c", inCallback := true }, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
def serviceSetOfTheInstance_with_servnameOnlyInCallbacks : Agree serviceSetOfTheInstance servnameOnlyInCallbacks :=
  ⟨{ routing := true, parameters := parsed "bl=nfservice-instance; nfservinst=a; nfserviceset=s; servname=namf-comm", inCallback := true, inSet := true }, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
theorem correlationIsInTheEndpoint_or_servnameOnlyInCallbacks : Apart correlationIsInTheEndpoint servnameOnlyInCallbacks := ⟨fun _ h k => nomatch h.1.symm.trans k.1⟩
theorem exclusiveBindingIsToAnInstance_or_servnameOnlyInCallbacks : Apart exclusiveBindingIsToAnInstance servnameOnlyInCallbacks := ⟨fun _ h k => nomatch h.1.symm.trans k.1⟩
theorem exclusiveBindingIsUnderstood_or_servnameOnlyInCallbacks : Apart exclusiveBindingIsUnderstood servnameOnlyInCallbacks := ⟨fun _ h k => nomatch h.1.symm.trans k.1⟩
theorem groupIdMayBeAUuid_or_servnameOnlyInCallbacks : Apart groupIdMayBeAUuid servnameOnlyInCallbacks := ⟨fun _ h k => nomatch h.symm.trans k.1⟩
theorem oldGroupHasItsSuccessor_or_servnameOnlyInCallbacks : Apart oldGroupHasItsSuccessor servnameOnlyInCallbacks := ⟨fun _ h k => nomatch h.1.symm.trans k.1⟩
theorem scopeHasDefinedValues_or_servnameOnlyInCallbacks : Apart scopeHasDefinedValues servnameOnlyInCallbacks := ⟨fun _ h k => nomatch h.1.symm.trans k.1⟩
theorem servnameOnlyInCallbacks_or_uriBaseIsForGroups : Apart servnameOnlyInCallbacks uriBaseIsForGroups := ⟨fun _ h k => nomatch k.1.symm.trans h.1⟩

theorem congestionMayHaveRetryAfter_or_congestionRiskNeedsExcessiveTraffic : Apart congestionMayHaveRetryAfter congestionRiskNeedsExcessiveTraffic := ⟨fun _ h k => by have := h.1; have := k.2.1; omega⟩
theorem congestionRiskNeedsExcessiveTraffic_or_relayMayRedirect : Apart congestionRiskNeedsExcessiveTraffic relayMayRedirect := ⟨fun _ h k => by have := h.2.1; have := k.2.1; omega⟩
theorem congestionRiskNeedsExcessiveTraffic_or_invalidParametersAreListed : Apart congestionRiskNeedsExcessiveTraffic invalidParametersAreListed := ⟨fun x h k => by
  obtain ⟨hn, -, hc, -⟩ := h; obtain ⟨c, hc', r, hr, hg, -⟩ := k
  rw [hc] at hc'; cases Option.some.inj hc'
  rcases hn with hn | hn <;> rw [hn] at hr <;> revert hg <;> revert hr <;> revert r <;> decide +kernel⟩
def congestionRiskNeedsExcessiveTraffic_with_failureIsTold : Agree congestionRiskNeedsExcessiveTraffic failureIsTold :=
  ⟨{ node := .scp, method := "POST", found := [.excessiveTraffic, .failure "NF_CONGESTION_RISK" []], answer := errorAnswer 429 "NF_CONGESTION_RISK" }, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
def congestionRiskNeedsExcessiveTraffic_with_loopIsRejected : Agree congestionRiskNeedsExcessiveTraffic loopIsRejected :=
  ⟨{ node := .sepp, method := "POST", found := [.loop, .excessiveTraffic], answer := errorAnswer 429 "NF_CONGESTION_RISK" }, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
def congestionRiskNeedsExcessiveTraffic_with_relayRejectsTooLarge : Agree congestionRiskNeedsExcessiveTraffic relayRejectsTooLarge :=
  ⟨{ node := .scp, method := "POST", found := [.tooLarge, .excessiveTraffic], answer := errorAnswer 429 "NF_CONGESTION_RISK" }, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

def idempotencyKeyIsForNonIdempotent_with_overloadRedirectionMayBeSaid : Agree idempotencyKeyIsForNonIdempotent overloadRedirectionMayBeSaid :=
  ⟨{ sent := { sender := anAmf, next := some aUdm, request := aPost [("3gpp-sbi-request-info", "redirect=true; reason=overloaded; idempotency-key=k1")],
               facts := [.known "redirected to an alternative NF" "true", .holds .overloadReported true] } }, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

def correlationNamesTheUe_with_ueMayBeNamed : Agree correlationNamesTheUe ueMayBeNamed :=
  ⟨{ sent := asksFor anAmf (aGet (aboutUe supi)) [.known "SUPI" supi, .holds .correlationIsConfigured true] }, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
def correlationNamesTheUe_with_responseMayNameTheSameUe : Agree correlationNamesTheUe responseMayNameTheSameUe :=
  ⟨{ sent := answersTo (aGet (aboutUe supi)) 200 (aboutUe supi) [.known "SUPI" supi] }, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
def correlationNamesTheUe_with_successMayNameTheUe : Agree correlationNamesTheUe successMayNameTheUe :=
  ⟨{ sent := answersTo (aGet []) 200 (aboutUe supi) [.known "SUPI" supi] }, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
def correlationNamesTheUe_with_errorDoesNotNameTheUe : Agree correlationNamesTheUe errorDoesNotNameTheUe :=
  ⟨{ sent := answersTo (aGet []) 404 [] [.known "SUPI" supi] }, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

def relayedErrorNamesTheRelay_with_relaysChangeOnlyTheirPeers : Agree relayedErrorNamesTheRelay relaysChangeOnlyTheirPeers :=
  ⟨scpAnswers 404 [("3gpp-sbi-nf-peer-info", "srcinst=" ++ instanceB ++ "; dstinst=" ++ instanceA)]
    [("via", "2.0 SCP-scp1.example.com"), ("3gpp-sbi-nf-peer-info", "srcinst=" ++ instanceB ++ "; dstinst=" ++ instanceA ++ "; dstscp=SCP-scp1.example.com")], ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

theorem correlationValuesHaveTheirFormat_or_purposeIsAnN32Purpose : Apart correlationValuesHaveTheirFormat purposeIsAnN32Purpose := ⟨fun x h k => by
  have h1 := h.1; rw [k] at h1; exact absurd h1 (by decide)⟩
theorem instanceIdsAreUuids_or_purposeIsAnN32Purpose : Apart instanceIdsAreUuids purposeIsAnN32Purpose := ⟨fun x h k => h (by unfold CustomHeader.instances; rw [k]; rfl)⟩

end FiveG.Sbi
