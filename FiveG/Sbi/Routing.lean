import FiveG.Sbi.Decisions

/-! The service based architecture and its framework, the use of TLS, and the routing of requests (29.500 4, 5.1, 6.1, 6.7.1, 6.7.2). -/
namespace FiveG.Sbi
open FiveG.Http (lower)

/-! ## The pseudo-headers -/

/-- The value of a field of the HEADERS frame that is not an ordinary header. -/
def fieldOf {h : String} (x : About h) (name : String) : Option String := x.sent.facts.findSome? fun | .pseudoHeaders l => (l.find? (·.1 == name)).map (·.2) | _ => none
/-- The pseudo-headers of the request are known. -/
def fieldsAreKnown {h : String} (x : About h) : Bool := x.sent.isRequest && x.sent.facts.any fun | .pseudoHeaders _ => true | _ => false
def usualFields (path : String) : SbiFact := .pseudoHeaders [(":method", "GET"), (":scheme", "https"), (":authority", "udm1.example.com"), (":path", path)]
def requestWith (facts : List SbiFact) (method : String := "GET") : SbiSent := { sender := anAmf, next := some aUdm, request := { aGet with method := method }, asked := facts, facts := facts }

/-- A request that is not CONNECT has the pseudo-headers :method, :scheme, :authority and :path. The value of :path is the path, with the deployment-specific string of the apiRoot if there is one, and the query of the target URI; it is "*" for a server-wide OPTIONS request. -/
abbrev pseudoHeadersAreThere : Rule (About ":path") where
  sources := [⟨"29.500", "6.1.4.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := fieldsAreKnown x = true ∧ x.sent.request.method ≠ "CONNECT"
  demands x := (∀ name ∈ [":method", ":scheme", ":authority", ":path"], (fieldOf x name).isSome = true) ∧ (if x.is .serverWideOptions = true then fieldOf x ":path" = some "*" else ∀ p ∈ x.known "path and query of the target URI", fieldOf x ":path" = some p)
  respected := { sent := requestWith [usualFields "/a/nudm-sdm/v2/imsi-1", .known "path and query of the target URI" "/a/nudm-sdm/v2/imsi-1"] }
  broken := { sent := requestWith [usualFields "/nudm-sdm/v2/imsi-1", .known "path and query of the target URI" "/a/nudm-sdm/v2/imsi-1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pseudoHeadersAreThere.watch : Watch pseudoHeadersAreThere where read := about ":path"

/-- A CONNECT request to a proxy has the pseudo-headers :method and :authority, and neither :scheme nor :path. -/
abbrev connectHasOnlyTheAuthority : Rule (About ":path") where
  sources := [⟨"29.500", "6.1.4.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := fieldsAreKnown x = true ∧ x.sent.request.method = "CONNECT"
  demands x := (∀ name ∈ [":method", ":authority"], (fieldOf x name).isSome = true) ∧ ∀ name ∈ [":scheme", ":path"], fieldOf x name = none
  respected := { sent := requestWith [.pseudoHeaders [(":method", "CONNECT"), (":authority", "udm1.example.com")]] "CONNECT" }
  broken := { sent := requestWith [usualFields "/"] "CONNECT" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectHasOnlyTheAuthority.watch : Watch connectHasOnlyTheAuthority where read := about ":path"

/-- A client that generates an HTTP/2 request uses the pseudo-header :authority instead of the Host header. -/
abbrev authorityReplacesTheHostHeader : Rule (About ":path") where
  sources := [⟨"29.500", "6.1.5"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := fieldsAreKnown x = true ∧ x.sent.originates = true
  demands x := (fieldOf x ":authority").isSome = true ∧ fieldOf x "host" = none
  respected := { sent := requestWith [usualFields "/"] }
  broken := { sent := requestWith [.pseudoHeaders [(":method", "GET"), (":scheme", "https"), (":path", "/"), ("host", "udm1.example.com")]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorityReplacesTheHostHeader.watch : Watch authorityReplacesTheHostHeader where read := about ":path"

/-! ## The authority of a request -/

def authorityOf {h : String} (x : About h) : String := x.sent.request.uri.authority
/-- The authority without its port. -/
def hostIn (authority : String) : String := if authority.toList.head? == some '[' then String.ofList (authority.toList.takeWhile (· != ']') ++ [']']) else String.ofList (authority.toList.takeWhile (· != ':'))
/-- The authority is this host, alone or followed by a colon and a port, without userinfo. -/
def isHostAndPort (authority host : String) : Bool := sameText authority host || (startsWith authority (host ++ ":") && (authority.toList.drop (host.toList.length + 1)).all Char.isDigit)
/-- One of the labels of the name is `mnc` and three digits, and the next one `mcc` and three digits. -/
def hasPlmnId (name : String) : Bool :=
  let labels := FiveG.Http.pieces '.' (lower name.toList) []
  let isCode (start : String) (label : String) := Abnf.accepts (Abnf.text start ++ exactly 3 Char.isDigit) label
  (labels.zip (labels.drop 1)).any fun (a, b) => isCode "mnc" a && isCode "mcc" b
/-- The request goes to the authority of its target URI: it does not give the target in another way, by 3gpp-Sbi-Target-apiRoot, by a telescopic FQDN or to an SCP. -/
def namesItsTarget {h : String} (x : About h) : Bool := x.sent.isRequest && !x.sent.hasHeader "3gpp-sbi-target-apiroot" && !isIndirect x.sent.facts && !x.is .requestHasTelescopicFqdn && x.sent.request.method != "CONNECT"
def farFqdn : String := "udm1.5gc.mnc001.mcc999.3gppnetwork.org"
def requestTo (authority : String) (facts : List SbiFact) : SbiSent := { sender := anAmf, next := some aSepp, request := { aGet with headers := [("host", authority)] }, asked := facts, facts := facts }

/-- The authority of a request is the host of its target, with the port if there is one and without userinfo: the FQDN or the IP address of the target NF service or, across PLMNs, its FQDN or that of the callback URI or link relation URI that is the target. -/
abbrev authorityIsThatOfTheTarget : Rule (About ":authority") where
  sources := [⟨"29.500", "6.1.4.2"⟩, ⟨"29.500", "6.1.4.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := namesItsTarget x = true ∧ x.known "host of the target" ≠ []
  demands x := ∃ host ∈ x.known "host of the target", isHostAndPort (authorityOf x) host = true
  respected := { sent := requestTo (farFqdn ++ ":443") [.known "host of the target" farFqdn, .known "target network" "999-01"] }
  broken := { sent := requestTo ("me@" ++ farFqdn) [.known "host of the target" farFqdn, .known "target network" "999-01"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorityIsThatOfTheTarget.watch : Watch authorityIsThatOfTheTarget where read := about ":authority"

/-- When the authority of the target URI is a server in another PLMN, :authority contains an FQDN with the PLMN ID. -/
abbrev authorityAcrossHasThePlmn : Rule (About ":authority") where
  sources := [⟨"29.500", "6.1.4.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := namesItsTarget x = true ∧ x.sent.toOtherNetwork = true
  demands x := hasPlmnId (hostIn (authorityOf x)) = true
  respected := { sent := requestTo farFqdn [.known "target network" "999-01"] }
  broken := { sent := requestTo "udm1.example.com" [.known "target network" "999-01"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorityAcrossHasThePlmn.watch : Watch authorityAcrossHasThePlmn where read := about ":authority"

/-- Within a PLMN, the FQDN of the target NF service may be without the PLMN ID. -/
abbrev authorityInsideMayOmitThePlmn : Rule (About ":authority") where
  sources := [⟨"29.500", "6.1.4.2"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := namesItsTarget x = true ∧ x.known "target network" ≠ [] ∧ x.sent.toOtherNetwork = false
  demands x := hasPlmnId (hostIn (authorityOf x)) = false
  respected := { sent := { requestTo "udm1.example.com" [.known "target network" "123-45"] with next := some aUdm } }
  broken := { sent := { requestTo farFqdn [.known "target network" "123-45"] with next := some aUdm } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def authorityInsideMayOmitThePlmn.watch : Watch authorityInsideMayOmitThePlmn where read := about ":authority"

/-! ## The next hop -/

/-- A request to an authority in another PLMN goes to the SEPP. With indirect communication, it goes through an SCP on its way to the SEPP. -/
abbrev otherPlmnIsReachedThroughTheSepp : Rule (About "next hop") where
  sources := [⟨"29.500", "6.1.3"⟩, ⟨"29.500", "6.7.1"⟩, ⟨"29.500", "6.10.2.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.sent.isRequest = true ∧ x.sent.toOtherNetwork = true ∧ x.sent.next.isSome = true ∧ (x.kind = .nf ∨ x.kind = .scp)
  demands x := x.sent.nextIs .sepp = true ∨ x.sent.nextIs .scp = true ∧ (isIndirect x.sent.facts = true ∨ x.kind = .scp)
  respected := { sent := requestTo farFqdn [.known "target network" "999-01"] }
  broken := { sent := { requestTo farFqdn [.known "target network" "999-01"] with next := some aUdm } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherPlmnIsReachedThroughTheSepp.watch : Watch otherPlmnIsReachedThroughTheSepp where read := about "next hop"

/-- If a proxy is applicable for the target URI, the client connects to this proxy. If none is, it connects directly to an authority server for the target resource. -/
abbrev applicableProxyIsTaken : Rule (About "next hop") where
  sources := [⟨"29.500", "6.1.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sent.isRequest = true ∧ x.sent.next.isSome = true ∧ x.sent.toOtherNetwork = false ∧ (x.is .proxyApplicable = true ∨ x.isNot .proxyApplicable = true)
  demands x := if x.is .proxyApplicable = true then x.sent.nextIs .nf = false else x.sent.nextIs .nf = true
  respected := { sent := { requestWith [.holds .proxyApplicable true] with next := some aProxy } }
  broken := { sent := { requestWith [.holds .proxyApplicable false] with next := some aProxy } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def applicableProxyIsTaken.watch : Watch applicableProxyIsTaken where read := about "next hop"

/-! ## The target in 3gpp-Sbi-Target-apiRoot -/

/-- The request URI begins with this apiRoot. The scheme is not compared. -/
def isRootedAt (x : SbiSent) (root : String) : Bool :=
  let prefix_ := afterAuthority root
  sameText x.request.uri.authority (String.ofList (((root.toList.drop ((root.toList.takeWhile (· != '/')).length + 2))).takeWhile (· != '/'))) && beginsPath ("/" ++ String.intercalate "/" x.request.path) (if prefix_ == "/" then "" else prefix_)
def farRoot : String := "https://" ++ farFqdn
def seppRoot : String := "https://sepp1.example.com"
/-- A request with 3gpp-Sbi-Target-apiRoot, or without it if the text is empty, sent to this authority. -/
def targeted (sender next : SbiNode) (authority target : String) (facts : List SbiFact) (received : Option (List (String × String)) := none) : SbiSent :=
  let facts := [.known "target apiRoot" farRoot, .known "apiRoot of the next hop" seppRoot, .known "target network" "999-01"] ++ facts
  { sender := sender, next := some next, request := { aGet with headers := ("host", authority) :: if target == "" then [] else [("3gpp-sbi-target-apiroot", target)] }, asked := facts, facts := facts, carried := received }
def farSepp : SbiNode := { aSepp with fqdn := "sepp.5gc.mnc001.mcc999.3gppnetwork.org", network := "999-01" }
def betweenSepps {h : String} (x : About h) : Bool := x.sent.isRequest && x.kind == .sepp && x.sent.nextIs .sepp && x.sent.toOtherNetwork

/-- When 3gpp-Sbi-Target-apiRoot is used between the SEPP and the NFs of its PLMN, a request to another PLMN that an NF sends, or that an SCP forwards, has this header with the apiRoot of the target URI, and its URI has the apiRoot of the SEPP or SCP to which it goes. An SCP forwards the header that it received. -/
abbrev targetIsGivenToTheSepp : Rule (About "3gpp-sbi-target-apiroot") where
  sources := [⟨"29.500", "6.1.4.3.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.sent.isRequest = true ∧ (x.kind = .nf ∨ x.kind = .scp) ∧ (x.sent.nextIs .sepp = true ∨ x.sent.nextIs .scp = true) ∧ x.sent.toOtherNetwork = true ∧ x.is .targetApiRootInUse = true
  demands x := x.value.isSome = true ∧ (∀ r ∈ x.known "target apiRoot", x.value = some r) ∧ (x.received.isSome = true → x.value = x.received) ∧ ∀ r ∈ x.known "apiRoot of the next hop", isRootedAt x.sent r = true
  respected := { sent := targeted anScp aSepp "sepp1.example.com" farRoot [.holds .targetApiRootInUse true] (some [("3gpp-sbi-target-apiroot", farRoot)]) }
  broken := { sent := targeted anAmf aSepp farFqdn farRoot [.holds .targetApiRootInUse true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetIsGivenToTheSepp.watch : Watch targetIsGivenToTheSepp where read := about "3gpp-sbi-target-apiroot"

/-- The apiRoot of the SEPP or SCP in the request URI may have a deployment-specific string. -/
abbrev nextHopRootMayHaveAPrefix : Rule (About "3gpp-sbi-target-apiroot") where
  sources := [⟨"29.500", "6.1.4.3.3"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.sent.isRequest = true ∧ (x.kind = .nf ∨ x.kind = .scp) ∧ (x.sent.nextIs .sepp = true ∨ x.sent.nextIs .scp = true) ∧ x.sent.toOtherNetwork = true ∧ x.is .targetApiRootInUse = true
  demands x := ∃ r ∈ x.known "apiRoot of the next hop", afterAuthority r ≠ "" ∧ isRootedAt x.sent r = true
  respected := { sent := let facts : List SbiFact := [.known "target apiRoot" farRoot, .known "apiRoot of the next hop" (seppRoot ++ "/a"), .known "target network" "999-01", .holds .targetApiRootInUse true]; { sender := anAmf, next := some aSepp, request := { aGet with path := ["a", "nudm-sdm", "v2"], headers := [("host", "sepp1.example.com"), ("3gpp-sbi-target-apiroot", farRoot)] }, asked := facts, facts := facts } }
  broken := { sent := targeted anAmf aSepp "sepp1.example.com" farRoot [.holds .targetApiRootInUse true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nextHopRootMayHaveAPrefix.watch : Watch nextHopRootMayHaveAPrefix where read := about "3gpp-sbi-target-apiroot"

/-- Between SEPPs, a request has no 3gpp-Sbi-Target-apiRoot if PRINS is negotiated, or if TLS is and one of the SEPPs does not support this header: a SEPP that received it removes it. Between PLMNs with indirect communication, this holds for a request with or without the address of its target. -/
abbrev targetHeaderStaysInsideThePlmn : Rule (About "3gpp-sbi-target-apiroot") where
  sources := [⟨"29.500", "6.1.4.3.4"⟩, ⟨"29.500", "6.10.12.3.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := betweenSepps x = true ∧ (x.is .prinsBetweenSepps = true ∨ x.is .tlsBetweenSepps = true ∧ x.isNot .bothSeppsSupportTargetApiRoot = true)
  demands x := x.value = none
  respected := { sent := targeted aSepp farSepp farFqdn "" [.holds .tlsBetweenSepps true, .holds .bothSeppsSupportTargetApiRoot false] (some [("3gpp-sbi-target-apiroot", farRoot)]) }
  broken := { sent := targeted aSepp farSepp "sepp1.example.com" farRoot [.holds .prinsBetweenSepps true] (some [("3gpp-sbi-target-apiroot", farRoot)]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetHeaderStaysInsideThePlmn.watch : Watch targetHeaderStaysInsideThePlmn where read := about "3gpp-sbi-target-apiroot"

/-- The request is not known to come without the address of its target NF instance: between PLMNs with indirect communication, one that has it neither in 3gpp-Sbi-Target-apiRoot nor in a telescopic FQDN follows other rules (6.10.12.3.3). -/
def notKnownUnaddressed {h : String} (x : About h) : Bool := !x.isNot .addressOfTargetGiven

/-- Between SEPPs, the request URI of a request that is not known to lack the address of its target has the apiRoot of the remote SEPP if PRINS is negotiated, or if TLS is and both support 3gpp-Sbi-Target-apiRoot. If TLS is negotiated and one of them does not support this header, it has the apiRoot of the target NF: that received in 3gpp-Sbi-Target-apiRoot, or that it derives from the telescopic FQDN, or otherwise from the request URI. -/
abbrev uriRootBetweenSepps : Rule (About "3gpp-sbi-target-apiroot") where
  sources := [⟨"29.500", "6.1.4.3.4"⟩, ⟨"29.500", "6.10.12.3.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := betweenSepps x = true ∧ notKnownUnaddressed x = true ∧ (x.is .prinsBetweenSepps = true ∨ x.is .tlsBetweenSepps = true ∧ (x.is .bothSeppsSupportTargetApiRoot = true ∨ x.isNot .bothSeppsSupportTargetApiRoot = true))
  demands x := if x.is .tlsBetweenSepps = true ∧ x.isNot .bothSeppsSupportTargetApiRoot = true then ∀ r ∈ x.known "target apiRoot", isRootedAt x.sent r = true else ∀ r ∈ x.known "apiRoot of the next hop", isRootedAt x.sent r = true
  respected := { sent := targeted aSepp farSepp "sepp1.example.com" farRoot [.holds .tlsBetweenSepps true, .holds .bothSeppsSupportTargetApiRoot true] (some [("3gpp-sbi-target-apiroot", farRoot)]) }
  broken := { sent := targeted aSepp farSepp farFqdn farRoot [.holds .tlsBetweenSepps true, .holds .bothSeppsSupportTargetApiRoot true] (some [("3gpp-sbi-target-apiroot", farRoot)]) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uriRootBetweenSepps.watch : Watch uriRootBetweenSepps where read := about "3gpp-sbi-target-apiroot"

/-- With TLS between SEPPs that both support 3gpp-Sbi-Target-apiRoot, for a request that is not known to lack the address of its target, the sending SEPP forwards the header unmodified if the NF gave the target with it. Otherwise it inserts it, with the apiRoot of the target NF that it derives from the telescopic FQDN, or otherwise from the request URI. -/
abbrev targetHeaderBetweenSepps : Rule (About "3gpp-sbi-target-apiroot") where
  sources := [⟨"29.500", "6.1.4.3.4"⟩, ⟨"29.500", "6.10.12.3.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := betweenSepps x = true ∧ notKnownUnaddressed x = true ∧ x.is .tlsBetweenSepps = true ∧ ¬ x.is .prinsBetweenSepps = true ∧ x.is .bothSeppsSupportTargetApiRoot = true
  demands x := x.value.isSome = true ∧ if x.received.isSome = true ∧ ¬ x.is .requestHasTelescopicFqdn = true then x.value = x.received else ∀ r ∈ x.known "target apiRoot", x.value = some r
  respected := { sent := targeted aSepp farSepp "sepp1.example.com" farRoot [.holds .tlsBetweenSepps true, .holds .bothSeppsSupportTargetApiRoot true] (some []) }
  broken := { sent := targeted aSepp farSepp "sepp1.example.com" "" [.holds .tlsBetweenSepps true, .holds .bothSeppsSupportTargetApiRoot true] (some []) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetHeaderBetweenSepps.watch : Watch targetHeaderBetweenSepps where read := about "3gpp-sbi-target-apiroot"

/-! ## NF Service Advertisement URIs -/

/-- The NF Service Advertisement URIs that the request gives. -/
def advertisedIn {h : String} (x : About h) : List String := x.sent.facts.filterMap fun | .advertises u => some u | _ => none
/-- The request uses a method with a message body. -/
def hasMethodWithBody {h : String} (x : About h) : Bool := x.sent.isServiceRequest && x.sent.hasMethod ["PUT", "POST", "PATCH"]
def anAdvertisement : String := "https://nrf.example.com/nnrf-disc/v1/nf-instances?nfInstanceId=" ++ instanceA
def advertising (method body : String) (facts : List SbiFact) : SbiSent := { sender := anAmf, next := some aUdm, request := { aPost with method := method, body := ascii body }, asked := facts, facts := facts }

/-- In a service request with PUT, POST or PATCH, a consumer that expects that the producer may later consume services that it provides itself may give NF Service Advertisement URIs, if the policy of the operator allows it. -/
abbrev advertisementMayBeGiven : Rule (About "NF Service Advertisement URI") where
  sources := [⟨"29.500", "4.3.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := hasMethodWithBody x = true ∧ x.is .operatorPolicyAllows = true ∧ x.is .expectsPeerToConsume = true
  demands x := advertisedIn x ≠ []
  respected := { sent := advertising "POST" ("{\"a\":\"" ++ anAdvertisement ++ "\"}") [.advertises anAdvertisement, .holds .operatorPolicyAllows true, .holds .expectsPeerToConsume true] }
  broken := { sent := advertising "POST" "{}" [.holds .operatorPolicyAllows true, .holds .expectsPeerToConsume true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def advertisementMayBeGiven.watch : Watch advertisementMayBeGiven where read := about "NF Service Advertisement URI"

/-- An NF Service Advertisement URI is given only in a service request with PUT, POST or PATCH, if the policy of the operator allows it and the consumer expects that the producer may later consume its services. -/
abbrev advertisementHasItsConditions : Rule (About "NF Service Advertisement URI") where
  sources := [⟨"29.500", "4.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := advertisedIn x ≠ []
  demands x := hasMethodWithBody x = true ∧ ¬ x.isNot .operatorPolicyAllows = true ∧ ¬ x.isNot .expectsPeerToConsume = true
  respected := { sent := advertising "PUT" ("{\"a\":\"" ++ anAdvertisement ++ "\"}") [.advertises anAdvertisement] }
  broken := { sent := advertising "GET" "" [.advertises anAdvertisement] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def advertisementHasItsConditions.watch : Watch advertisementHasItsConditions where read := about "NF Service Advertisement URI"

/-- An NF Service Advertisement URI is carried in the message body, and identifies NF instance resources in the NRF. -/
abbrev advertisementIsInTheBody : Rule (About "NF Service Advertisement URI") where
  sources := [⟨"29.500", "4.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := advertisedIn x ≠ []
  demands x := ∀ u ∈ advertisedIn x, mentions (textOf x.sent.body) u = true ∧ mentions u "/nf-instances" = true
  respected := { sent := advertising "POST" ("{\"a\":\"" ++ anAdvertisement ++ "\"}") [.advertises anAdvertisement] }
  broken := { sent := advertising "POST" "{}" [.advertises anAdvertisement] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def advertisementIsInTheBody.watch : Watch advertisementIsInTheBody where read := about "NF Service Advertisement URI"

/-! ## Decisions -/

/-- The network functions of the control plane are based on the service based architecture. -/
abbrev controlPlaneIsServiceBased : Rule (Decided .interactsThroughServices) where
  sources := [⟨"29.500", "4.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .controlPlaneFunction = true
  demands x := x.done = true
  respected := { circumstances := [(.controlPlaneFunction, true)], done := true }
  broken := { circumstances := [(.controlPlaneFunction, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlPlaneIsServiceBased.watch : Watch controlPlaneIsServiceBased where read := decided .interactsThroughServices

/-- Each service of a network function is self-contained, and is acted upon and managed independently of its other services. -/
abbrev servicesAreIndependent : Rule (Decided .keepsServiceIndependent) where
  sources := [⟨"29.500", "4.1"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.is .aspectSelfContained = true ∨ x.is .aspectActedUpon = true ∨ x.is .aspectManaged = true
  demands x := x.done = true
  respected := { circumstances := [(.aspectManaged, true)], done := true }
  broken := { circumstances := [(.aspectManaged, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servicesAreIndependent.watch : Watch servicesAreIndependent where read := decided .keepsServiceIndependent

/-- A producer that receives an NF Service Advertisement URI may store it and use it later to discover the services of the consumer, if the policy of the operator allows it. -/
abbrev advertisedUriMayBeUsed : Rule (Decided .usesAdvertisedUri) where
  sources := [⟨"29.500", "4.3.2"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.is .advertisedUriReceived = true ∧ x.is .operatorPolicyAllows = true
  demands x := x.done = true
  respected := { circumstances := [(.advertisedUriReceived, true), (.operatorPolicyAllows, true)], done := true }
  broken := { circumstances := [(.advertisedUriReceived, true), (.operatorPolicyAllows, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def advertisedUriMayBeUsed.watch : Watch advertisedUriMayBeUsed where read := decided .usesAdvertisedUri

/-- TLS is used within a PLMN if network security is not provided by other means. -/
abbrev tlsProtectsThePlmn : Rule (Decided .usesTls) where
  sources := [⟨"29.500", "5.1"⟩, ⟨"29.500", "6.7.2"⟩, ⟨"29.500", "6.10.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .insidePlmn = true ∧ x.isNot .protectedByOtherMeans = true
  demands x := x.done = true
  respected := { circumstances := [(.insidePlmn, true), (.protectedByOtherMeans, false)], done := true }
  broken := { circumstances := [(.insidePlmn, true), (.protectedByOtherMeans, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tlsProtectsThePlmn.watch : Watch tlsProtectsThePlmn where read := decided .usesTls

/-- A client whose cache does not satisfy the request connects to an authority server for the target resource, or to a proxy. -/
abbrev cacheMissConnectsInbound : Rule (Decided .connectsToServerOrProxy) where
  sources := [⟨"29.500", "6.1.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.isNot .satisfiedByCache = true
  demands x := x.done = true
  respected := { circumstances := [(.satisfiedByCache, false)], done := true }
  broken := { circumstances := [(.satisfiedByCache, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cacheMissConnectsInbound.watch : Watch cacheMissConnectsInbound where read := decided .connectsToServerOrProxy

/-- A proxy whose cache does not satisfy the request uses :authority to connect inbound to the origin server or to another proxy. -/
abbrev proxyConnectsByAuthority : Rule (Decided .connectsByAuthority) where
  sources := [⟨"29.500", "6.1.6"⟩]
  strength := .must
  actors := ["SCP", "SEPP", "HTTP proxy"]
  applies x := x.kind ≠ .nf ∧ x.isNot .satisfiedByCache = true
  demands x := x.done = true
  respected := { kind := .httpProxy, circumstances := [(.satisfiedByCache, false)], done := true }
  broken := { kind := .httpProxy, circumstances := [(.satisfiedByCache, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proxyConnectsByAuthority.watch : Watch proxyConnectsByAuthority where read := decided .connectsByAuthority

/-- A proxy whose cache does not satisfy the request may also use other headers or the content to connect inbound. -/
abbrev proxyMayUseOtherHeaders : Rule (Decided .connectsByOtherHeadersOrContent) where
  sources := [⟨"29.500", "6.1.6"⟩]
  strength := .may
  actors := ["SCP", "SEPP", "HTTP proxy"]
  applies x := x.kind ≠ .nf ∧ x.isNot .satisfiedByCache = true
  demands x := x.done = true
  respected := { kind := .httpProxy, circumstances := [(.satisfiedByCache, false)], done := true }
  broken := { kind := .httpProxy, circumstances := [(.satisfiedByCache, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proxyMayUseOtherHeaders.watch : Watch proxyMayUseOtherHeaders where read := decided .connectsByOtherHeadersOrContent

/-- In a PLMN, telescopic FQDNs and the 3gpp-Sbi-Target-apiRoot header may be used at the same time for TLS between the SEPP and the NFs. -/
abbrev bothTlsMethodsMayBeUsed : Rule (Decided .usesBothTlsMethods) where
  sources := [⟨"29.500", "6.1.4.3.1"⟩]
  strength := .may
  actors := ["SEPP"]
  applies x := x.kind = .sepp ∧ x.is .tlsWithNfs = true
  demands x := x.done = true
  respected := { kind := .sepp, circumstances := [(.tlsWithNfs, true)], done := true }
  broken := { kind := .sepp, circumstances := [(.tlsWithNfs, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothTlsMethodsMayBeUsed.watch : Watch bothTlsMethodsMayBeUsed where read := decided .usesBothTlsMethods

/-- When both methods are in use, the SEPP does not convert into telescopic FQDNs the URIs of a response from the remote PLMN whose request has 3gpp-Sbi-Target-apiRoot, nor those of a request from the remote PLMN when its policy for the target URI says so. -/
abbrev conversionIsSkipped : Rule (Decided .formsTelescopicFqdn) where
  sources := [⟨"29.500", "6.1.4.3.1"⟩]
  strength := .should
  actors := ["SEPP"]
  applies x := x.kind = .sepp ∧ x.is .bothMethodsInUse = true ∧ (x.is .inResponseToTargetApiRoot = true ∨ x.is .policyPrefersTargetApiRoot = true)
  demands x := x.done = false
  respected := { kind := .sepp, circumstances := [(.bothMethodsInUse, true), (.inResponseToTargetApiRoot, true)], done := false }
  broken := { kind := .sepp, circumstances := [(.bothMethodsInUse, true), (.inResponseToTargetApiRoot, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conversionIsSkipped.watch : Watch conversionIsSkipped where read := decided .formsTelescopicFqdn

/-- With telescopic FQDNs, the SEPP makes one of the FQDN of a target NF service, and of the authority of a callback URI or of a link relation URI: in the VPLMN for the resources of the HPLMN, in the HPLMN for those of the VPLMN. The URIs that 6.1.4.3.1 lets it leave as they are when both methods are in use are not concerned. -/
abbrev telescopicFqdnIsFormed : Rule (Decided .formsTelescopicFqdn) where
  sources := [⟨"29.500", "6.1.4.3.2"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.kind = .sepp ∧ x.is .telescopicFqdnInUse = true ∧ (x.is .isFqdnOfTargetService = true ∨ x.is .isAuthorityOfCallbackUri = true ∨ x.is .isAuthorityOfLinkRelation = true) ∧ (x.is .hplmnResourceAtVplmnSepp = true ∨ x.is .vplmnResourceAtHplmnSepp = true) ∧ (¬ (x.is .bothMethodsInUse = true ∧ (x.is .inResponseToTargetApiRoot = true ∨ x.is .policyPrefersTargetApiRoot = true)))
  demands x := x.done = true
  respected := { kind := .sepp, circumstances := [(.telescopicFqdnInUse, true), (.isAuthorityOfCallbackUri, true), (.vplmnResourceAtHplmnSepp, true)], done := true }
  broken := { kind := .sepp, circumstances := [(.telescopicFqdnInUse, true), (.isAuthorityOfCallbackUri, true), (.vplmnResourceAtHplmnSepp, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def telescopicFqdnIsFormed.watch : Watch telescopicFqdnIsFormed where read := decided .formsTelescopicFqdn

/-- When 3gpp-Sbi-Target-apiRoot is used between the SEPP and the NFs of its PLMN, the requests between them are routed as for indirect communication, the SEPP having the role of the SCP. -/
abbrev seppHasTheRoleOfTheScp : Rule (Decided .appliesIndirectRouting) where
  sources := [⟨"29.500", "6.1.4.3.3"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .targetApiRootInUse = true
  demands x := x.done = true
  respected := { circumstances := [(.targetApiRootInUse, true)], done := true }
  broken := { circumstances := [(.targetApiRootInUse, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppHasTheRoleOfTheScp.watch : Watch seppHasTheRoleOfTheScp where read := decided .appliesIndirectRouting

/-- A SEPP that receives from an NF a request with a telescopic FQDN and with 3gpp-Sbi-Target-apiRoot ignores the header and routes with the telescopic FQDN. -/
abbrev telescopicFqdnWins : Rule (Decided .routesByTelescopicFqdnOnly) where
  sources := [⟨"29.500", "6.1.4.3.3"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.kind = .sepp ∧ x.is .requestHasTelescopicFqdn = true ∧ x.is .requestHasTargetApiRoot = true
  demands x := x.done = true
  respected := { kind := .sepp, circumstances := [(.requestHasTelescopicFqdn, true), (.requestHasTargetApiRoot, true)], done := true }
  broken := { kind := .sepp, circumstances := [(.requestHasTelescopicFqdn, true), (.requestHasTargetApiRoot, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def telescopicFqdnWins.watch : Watch telescopicFqdnWins where read := decided .routesByTelescopicFqdnOnly

/-- With TLS between SEPPs of which one does not support 3gpp-Sbi-Target-apiRoot, a SEPP forwards the messages as they are on a TLS connection that is already established. -/
abbrev messagesAreForwardedAsTheyAre : Rule (Decided .forwardsAsIsOnEstablishedTls) where
  sources := [⟨"29.500", "6.1.4.3.4"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.kind = .sepp ∧ x.is .tlsBetweenSepps = true ∧ x.isNot .bothSeppsSupportTargetApiRoot = true
  demands x := x.done = true
  respected := { kind := .sepp, circumstances := [(.tlsBetweenSepps, true), (.bothSeppsSupportTargetApiRoot, false)], done := true }
  broken := { kind := .sepp, circumstances := [(.tlsBetweenSepps, true), (.bothSeppsSupportTargetApiRoot, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def messagesAreForwardedAsTheyAre.watch : Watch messagesAreForwardedAsTheyAre where read := decided .forwardsAsIsOnEstablishedTls

/-- With TLS between SEPPs that both support 3gpp-Sbi-Target-apiRoot, they use HTTPS to forward messages. -/
abbrev httpsBetweenSepps : Rule (Decided .usesHttpsToPeerSepp) where
  sources := [⟨"29.500", "6.1.4.3.4"⟩]
  strength := .must
  actors := ["SEPP"]
  applies x := x.kind = .sepp ∧ x.is .tlsBetweenSepps = true ∧ x.is .bothSeppsSupportTargetApiRoot = true
  demands x := x.done = true
  respected := { kind := .sepp, circumstances := [(.tlsBetweenSepps, true), (.bothSeppsSupportTargetApiRoot, true)], done := true }
  broken := { kind := .sepp, circumstances := [(.tlsBetweenSepps, true), (.bothSeppsSupportTargetApiRoot, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def httpsBetweenSepps.watch : Watch httpsBetweenSepps where read := decided .usesHttpsToPeerSepp

/-- An NF service has one operation or more. -/
abbrev serviceMayHaveSeveralOperations : Rule (Decided .hasSeveralOperations) where
  sources := [⟨"29.500", "4.1"⟩]
  strength := .may
  actors := ["NF service producer", "3GPP specification"]
  applies x := x.is .definesService = true
  demands x := x.done = true
  respected := { circumstances := [(.definesService, true)], done := true }
  broken := { circumstances := [(.definesService, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceMayHaveSeveralOperations.watch : Watch serviceMayHaveSeveralOperations where read := decided .hasSeveralOperations

/-- Network functions may offer different functionalities, and thus different NF services. -/
abbrev nfMayOfferSeveralServices : Rule (Decided .offersSeveralServices) where
  sources := [⟨"29.500", "4.1"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.is .offersServices = true
  demands x := x.done = true
  respected := { circumstances := [(.offersServices, true)], done := true }
  broken := { circumstances := [(.offersServices, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nfMayOfferSeveralServices.watch : Watch nfMayOfferSeveralServices where read := decided .offersSeveralServices

/-- A consumer and a producer communicate directly or indirectly through an SCP, and the configuration of the NF says which. -/
abbrev configurationChoosesTheWay : Rule (Decided .communicatesIndirectly) where
  sources := [⟨"29.500", "4.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .usesOtherFunction = true ∧ (x.is .configuredForIndirect = true ∨ x.isNot .configuredForIndirect = true)
  demands x := x.done = x.is .configuredForIndirect
  respected := { circumstances := [(.usesOtherFunction, true), (.configuredForIndirect, true)], done := true }
  broken := { circumstances := [(.usesOtherFunction, true), (.configuredForIndirect, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configurationChoosesTheWay.watch : Watch configurationChoosesTheWay where read := decided .communicatesIndirectly

end FiveG.Sbi
