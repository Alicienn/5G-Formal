import FiveG.Sbi.Control
import FiveG.Sbi.Stateless
import FiveG.Sbi.Features
import FiveG.Sbi.Security
import FiveG.Sbi.Priorities
import FiveG.Sbi.Correlation
import FiveG.Sbi.Encoding

/-! Routing of requests through SCPs (29.500 6.10.1, 6.10.2, 6.10.2A), and what else indirect communication asks for in general. -/
namespace FiveG.Sbi

/-! ## Requests through an SCP -/

/-- Its sender knows that this circumstance holds; that it does not hold. -/
def SbiSent.holds (x : SbiSent) (c : SbiCondition) : Bool := saysOf (circumstancesIn x.facts) c == some true
def SbiSent.holdsNot (x : SbiSent) (c : SbiCondition) : Bool := saysOf (circumstancesIn x.facts) c == some false
/-- A request sent with indirect communication. -/
def SbiSent.throughScp (x : SbiSent) : Bool := x.isRequest && isIndirect x.facts
/-- A request that an NF sends to its SCP. -/
def SbiSent.toItsScp (x : SbiSent) : Bool := x.throughScp && x.from_ .nf && x.nextIs .scp
/-- The same one, when the NF knows the SCP and addresses it. -/
def SbiSent.toKnownScp (x : SbiSent) : Bool := x.toItsScp && x.holds .scpKnown
/-- A request that an SCP forwards to another SCP. -/
def SbiSent.toNextScp (x : SbiSent) : Bool := x.throughScp && x.from_ .scp && x.nextIs .scp
/-- A request that an SCP forwards to the HTTP server. -/
def SbiSent.scpToServer (x : SbiSent) : Bool := x.throughScp && x.from_ .scp && x.nextIs .nf

def endsWith (s tail : String) : Bool := s.toList.drop (s.toList.length - tail.toList.length) == tail.toList
/-- The parameters of the query of a request, as they are written. -/
def queryOf (r : Http.Request) : List String := match r.query with | some q => Http.pieces '&' q.toList [] | none => []
/-- The values of the cache key query parameter. -/
def cacheKeys (r : Http.Request) : List String := (queryOf r).filterMap fun p => if startsWith p "ck=" then some (String.ofList (p.toList.drop 3)) else none
/-- The path and the query of a request, without the cache key. -/
def pathAndQuery (r : Http.Request) : String :=
  let rest := (queryOf r).filter fun p => !startsWith p "ck="
  "/" ++ String.intercalate "/" r.path ++ if rest.isEmpty then "" else "?" ++ String.intercalate "&" rest
/-- The host in an apiRoot. -/
def hostOfRoot (root : String) : String := hostIn (String.ofList (((root.toList.dropWhile (· != '/')).drop 2).takeWhile (· != '/')))
/-- The host is an IP address and not an FQDN. -/
def isIpAddress (h : String) : Bool := h.toList.head? == some '[' || (h.toList.all fun c => c.isDigit || c == '.') && (h.toList.filter (· == '.')).length == 3
/-- The apiRoot that the request URI has to have: that of the target towards the HTTP server, that of the SCP towards an SCP. -/
def rootsOfHop (x : SbiSent) : List String := if x.nextIs .nf then x.knows "target apiRoot" else x.knows "apiRoot of the next hop"
/-- The path for a default notification whose target is not known. -/
def pseudoTarget : String := "/scp-default-sub-notify-uri"

def scpRoot : String := "https://scp1.example.com/1/2/3"
def udmRoot : String := "https://udm1.example.com/a/b/c"
def nextScp : SbiNode := { kind := .scp, fqdn := "scp2.example.com", network := "123-45" }
/-- A request on this path, by indirect communication without delegated discovery unless the facts say otherwise. -/
def routed (sender next : SbiNode) (authority : String) (path : List String) (headers : List (String × String) := []) (facts : List SbiFact := []) (received : Option (List (String × String)) := none) (query : Option String := none) : SbiSent :=
  let facts := facts ++ [.communication .indirect]
  { sender := sender, next := some next, request := { method := "GET", path := path, query := query, headers := ("host", authority) :: headers, body := [] }, asked := facts, facts := facts, carried := received }
def nssai : List String := ["nudm-sdm", "v2", "imsi-1", "nssai"]
/-- What an NF knows of the first example of 29.500 6.10.2.4. -/
def knownPlaces : List SbiFact := [.holds .scpKnown true, .known "target apiRoot" udmRoot, .known "apiRoot of the next hop" scpRoot, .known "path and query after the apiRoot" "/nudm-sdm/v2/imsi-1/nssai"]
/-- The request of this example to the SCP. -/
def firstHop (facts : List SbiFact := []) (query : Option String := none) : SbiSent := routed anAmf anScp "scp1.example.com" (["1", "2", "3"] ++ nssai) [("3gpp-sbi-target-apiroot", udmRoot)] (knownPlaces ++ facts) none query
/-- The request of this example from the SCP to the producer. -/
def lastHop (headers : List (String × String) := []) (facts : List SbiFact := []) : SbiSent := routed anScp aUdm "udm1.example.com" (["a", "b", "c"] ++ nssai) headers ([.known "target apiRoot" udmRoot, .known "path and query after the apiRoot" "/nudm-sdm/v2/imsi-1/nssai"] ++ facts) (some [("3gpp-sbi-target-apiroot", udmRoot)])
/-- The same request from an SCP to another SCP. -/
def middleHop (headers : List (String × String) := [("3gpp-sbi-target-apiroot", udmRoot)]) (facts : List SbiFact := []) (received : List (String × String) := [("3gpp-sbi-target-apiroot", udmRoot)]) : SbiSent :=
  routed anScp nextScp "scp2.example.com" nssai headers ([.known "target apiRoot" udmRoot, .known "apiRoot of the next hop" "https://scp2.example.com", .known "path and query after the apiRoot" "/nudm-sdm/v2/imsi-1/nssai"] ++ facts) (some received)

/-! ## Rules on messages -/

/-- The URI of a request to an SCP has the apiRoot of this SCP, with its deployment-specific string if it has one, then the path and the query of the target URI without the deployment-specific string of the target. An SCP that forwards the request replaces this apiRoot by that of the next hop SCP, or, towards the HTTP server, by that of the target NF service instance. -/
abbrev uriIsThatOfTheHop : Rule (About "request URI through an SCP") where
  sources := [⟨"29.500", "6.10.2.4"⟩, ⟨"29.500", "6.10.2.5"⟩, ⟨"29.500", "6.10.5.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := rootsOfHop x.sent ≠ [] ∧ (x.sent.toKnownScp = true ∨ x.sent.toNextScp = true ∨ x.sent.scpToServer = true)
  demands x := ∃ r ∈ rootsOfHop x.sent, isRootedAt x.sent r = true ∧ ∀ p ∈ x.known "path and query after the apiRoot", pathAndQuery x.sent.request = (if afterAuthority r = "/" then "" else afterAuthority r) ++ p
  respected := { sent := firstHop }
  broken := { sent := { firstHop with request := lastHop.request } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uriIsThatOfTheHop.watch : Watch uriIsThatOfTheHop where read := about "request URI through an SCP"

/-- The path of a default notification whose target URI is unknown is the deployment-specific string of the SCP, if there is one, and "/scp-default-sub-notify-uri". -/
abbrev unknownTargetHasThePseudoPath : Rule (About "path for an unknown target") where
  sources := [⟨"29.500", "6.10.2.4"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.sent.toKnownScp = true ∧ x.sent.isCallbackRequest = true ∧ x.is .defaultNotification = true ∧ x.is .targetUnknown = true
  demands x := ∀ r ∈ x.known "apiRoot of the next hop", pathAndQuery x.sent.request = (if afterAuthority r = "/" then "" else afterAuthority r) ++ pseudoTarget
  respected := { sent := routed aUdm anScp "scp1.example.com" ["1", "2", "3", "scp-default-sub-notify-uri"] [] [.holds .scpKnown true, .callback "Namf_Communication_N1MessageNotify" 1, .holds .defaultNotification true, .holds .targetUnknown true, .known "apiRoot of the next hop" scpRoot] }
  broken := { sent := routed aUdm anScp "scp1.example.com" ["1", "2", "3", "notify"] [] [.holds .scpKnown true, .callback "Namf_Communication_N1MessageNotify" 1, .holds .defaultNotification true, .holds .targetUnknown true, .known "apiRoot of the next hop" scpRoot] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownTargetHasThePseudoPath.watch : Watch unknownTargetHasThePseudoPath where read := about "path for an unknown target"

/-- If "/scp-default-sub-notify-uri" is in the path received, the SCP that has selected a default notification subscription replaces it by the path of the URI registered there. -/
abbrev pseudoPathIsReplaced : Rule (About "path of a selected default subscription") where
  sources := [⟨"29.500", "6.10.2.4"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.throughScp = true ∧ x.kind = .scp ∧ x.is .pseudoTargetReceived = true ∧ x.known "path and query after the apiRoot" ≠ []
  demands x := "scp-default-sub-notify-uri" ∉ x.sent.request.path ∧ ∃ p ∈ x.known "path and query after the apiRoot", endsWith (pathAndQuery x.sent.request) p = true
  respected := { sent := routed anScp anAmf "amf1.example.com" ["notify", "7"] [] [.holds .pseudoTargetReceived true, .known "path and query after the apiRoot" "/notify/7"] (some []) }
  broken := { sent := routed anScp anAmf "amf1.example.com" ["scp-default-sub-notify-uri"] [] [.holds .pseudoTargetReceived true, .known "path and query after the apiRoot" "/notify/7"] (some []) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pseudoPathIsReplaced.watch : Watch pseudoPathIsReplaced where read := about "path of a selected default subscription"

/-- In a request to an SCP or from it, :scheme is "http" or "https". The authority is an FQDN, or with "http" possibly an IP address. -/
abbrev schemeAllowsTheAuthority : Rule (About "scheme through an SCP") where
  sources := [⟨"29.500", "6.10.2.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := fieldsAreKnown x = true ∧ (x.sent.toKnownScp = true ∨ x.sent.toNextScp = true ∨ x.sent.scpToServer = true)
  demands x := (fieldOf x ":scheme" = some "http" ∨ fieldOf x ":scheme" = some "https") ∧ (fieldOf x ":scheme" = some "https" → isIpAddress (hostIn (authorityOf x)) = false)
  respected := { sent := firstHop [usualFields "/"] }
  broken := { sent := { firstHop [usualFields "/"] with request := { firstHop.request with headers := [("host", "10.0.0.1:80")] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def schemeAllowsTheAuthority.watch : Watch schemeAllowsTheAuthority where read := about "scheme through an SCP"

/-- An NF that knows the SCP is configured with its scheme, "http" or "https", and its authority. This is an FQDN, or with "http" possibly an IP address. -/
abbrev scpAddressHasItsForm : Rule (About "address of the SCP") where
  sources := [⟨"29.500", "6.10.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.toKnownScp = true ∧ x.known "apiRoot of the next hop" ≠ []
  demands x := ∀ r ∈ x.known "apiRoot of the next hop", apiRoot.accepts r = true ∧ (startsWith r "https:" = true → isIpAddress (hostOfRoot r) = false)
  respected := { sent := firstHop }
  broken := { sent := routed anAmf anScp "10.0.0.1" nssai [] [.holds .scpKnown true, .known "apiRoot of the next hop" "https://10.0.0.1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpAddressHasItsForm.watch : Watch scpAddressHasItsForm where read := about "address of the SCP"

/-- The configured address of the SCP may have a port number in its authority, and a deployment-specific prefix. -/
abbrev scpAddressMayHaveMore : Rule (About "address of the SCP") where
  sources := [⟨"29.500", "6.10.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.toKnownScp = true ∧ x.known "apiRoot of the next hop" ≠ []
  demands x := ∃ r ∈ x.known "apiRoot of the next hop", (afterAuthority r ≠ "" ∧ afterAuthority r ≠ "/") ∨ mentions (String.ofList (r.toList.drop 6)) ":" = true
  respected := { sent := firstHop }
  broken := { sent := routed anAmf anScp "scp1.example.com" nssai [] [.holds .scpKnown true, .known "apiRoot of the next hop" "https://scp1.example.com"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpAddressMayHaveMore.watch : Watch scpAddressMayHaveMore where read := about "address of the SCP"

/-- A request to an SCP, from a client that knows it or from another SCP, has 3gpp-Sbi-Target-apiRoot with the apiRoot of an authority server for the target resource, if it is available: that of the selected NF service instance, that received in Location, or that of the notification or callback URI with its prefix when this is known. When the SCP reselects the target, it is that of the new one. -/
abbrev targetIsGivenToTheScp : Rule (About "target given to an SCP") where
  sources := [⟨"29.500", "6.10.2.4"⟩, ⟨"29.500", "6.10.2.5"⟩, ⟨"29.500", "6.10.5.1"⟩, ⟨"29.500", "6.10.5.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := (x.sent.toKnownScp = true ∨ x.sent.toNextScp = true) ∧ x.known "target apiRoot" ≠ []
  demands x := x.sent.header "3gpp-sbi-target-apiroot" ∈ (x.known "target apiRoot").map some
  respected := { sent := firstHop }
  broken := { sent := { firstHop with request := { firstHop.request with headers := [("host", "scp1.example.com")] } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetIsGivenToTheScp.watch : Watch targetIsGivenToTheScp where read := about "target given to an SCP"

/-- If the request received has no 3gpp-Sbi-Target-apiRoot, and the SCP does not delegate the discovery to the next hop SCP, it selects a target NF service instance and inserts the header. -/
abbrev scpSelectsForTheNextScp : Rule (About "target selected for the next SCP") where
  sources := [⟨"29.500", "6.10.2.5"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.toNextScp = true ∧ x.sent.receivedHeader "3gpp-sbi-target-apiroot" = none ∧ x.isNot .delegatesToNextScp = true
  demands x := x.sent.hasHeader "3gpp-sbi-target-apiroot" = true
  respected := { sent := middleHop (facts := [.holds .delegatesToNextScp false, .selected]) (received := []) }
  broken := { sent := middleHop [] [.holds .delegatesToNextScp false] [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpSelectsForTheNextScp.watch : Watch scpSelectsForTheNextScp where read := about "target selected for the next SCP"

/-- An SCP that does not reselect the target forwards to the next hop SCP the 3gpp-Sbi-Target-apiRoot that it received. -/
abbrev unchangedTargetIsForwarded : Rule (About "target kept for the next SCP") where
  sources := [⟨"29.500", "6.10.2.5"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.toNextScp = true ∧ (x.sent.receivedHeader "3gpp-sbi-target-apiroot").isSome = true ∧ SbiFact.selected ∉ x.sent.facts
  demands x := x.sent.header "3gpp-sbi-target-apiroot" = x.sent.receivedHeader "3gpp-sbi-target-apiroot"
  respected := { sent := middleHop }
  broken := { sent := middleHop [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unchangedTargetIsForwarded.watch : Watch unchangedTargetIsForwarded where read := about "target kept for the next SCP"

/-- A client that was not told whether the callback URI has a deployment-specific string assumes that it has none: the whole path of this URI is in the request, and 3gpp-Sbi-Target-apiRoot has no prefix. -/
abbrev callbackPrefixIsNotGuessed : Rule (About "callback URI with a prefix") where
  sources := [⟨"29.500", "6.10.2.4"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.toKnownScp = true ∧ x.sent.isCallbackRequest = true ∧ x.isNot .callbackPrefixReceived = true ∧ x.known "callback URI" ≠ []
  demands x := (∀ v ∈ x.sent.header "3gpp-sbi-target-apiroot", afterAuthority v = "") ∧ ∃ u ∈ x.known "callback URI", endsWith (pathAndQuery x.sent.request) (afterAuthority u) = true
  respected := { sent := routed aUdm anScp "scp1.example.com" ["1", "2", "3", "a", "b", "c", "notification"] [("3gpp-sbi-target-apiroot", "https://example.com")] [.holds .scpKnown true, .callback "Nudm_SDM_Notification" 1, .holds .callbackPrefixReceived false, .known "callback URI" "https://example.com/a/b/c/notification"] }
  broken := { sent := routed aUdm anScp "scp1.example.com" ["1", "2", "3", "notification"] [("3gpp-sbi-target-apiroot", "https://example.com/a/b/c")] [.holds .scpKnown true, .callback "Nudm_SDM_Notification" 1, .holds .callbackPrefixReceived false, .known "callback URI" "https://example.com/a/b/c/notification"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackPrefixIsNotGuessed.watch : Watch callbackPrefixIsNotGuessed where read := about "callback URI with a prefix"

/-- An SCP that forwards a request to the HTTP server removes 3gpp-Sbi-Target-apiRoot. If it does not select another server, it uses the value received as the apiRoot of the target. -/
abbrev targetHeaderEndsAtTheScp : Rule (About "target towards the server") where
  sources := [⟨"29.500", "6.10.2.4"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.scpToServer = true
  demands x := x.sent.hasHeader "3gpp-sbi-target-apiroot" = false ∧ (SbiFact.selected ∉ x.sent.facts → ∀ v ∈ x.sent.receivedHeader "3gpp-sbi-target-apiroot", isRootedAt x.sent v = true)
  respected := { sent := lastHop }
  broken := { sent := lastHop [("3gpp-sbi-target-apiroot", udmRoot)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetHeaderEndsAtTheScp.watch : Watch targetHeaderEndsAtTheScp where read := about "target towards the server"

/-- The query parameter ck is used only in requests between an NF service consumer and an SCP: the SCP removes it from the request that it forwards, to another SCP or to the server. -/
abbrev cacheKeyEndsAtTheScp : Rule (About "cache key") where
  sources := [⟨"29.500", "6.10.2.4"⟩, ⟨"29.500", "6.10.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.sent.isRequest = true ∧ cacheKeys x.sent.request ≠ [] ∧ x.sent.next.isSome = true
  demands x := x.sent.isServiceRequest = true ∧ x.kind = .nf ∧ x.sent.nextIs .scp = true
  respected := { sent := firstHop [] (some "ck=1f") }
  broken := { sent := { middleHop with request := (firstHop [] (some "ck=1f")).request } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cacheKeyEndsAtTheScp.watch : Watch cacheKeyEndsAtTheScp where read := about "cache key"

/-- A request to an SCP whose response the client may cache, for example a GET, has the query parameter ck. -/
abbrev cacheableRequestHasTheKey : Rule (About "cache key of a cacheable request") where
  sources := [⟨"29.500", "6.10.2.4"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.toKnownScp = true ∧ x.sent.isServiceRequest = true ∧ x.is .responseMayBeCached = true
  demands x := cacheKeys x.sent.request ≠ []
  respected := { sent := firstHop [.holds .responseMayBeCached true] (some "ck=1f") }
  broken := { sent := firstHop [.holds .responseMayBeCached true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cacheableRequestHasTheKey.watch : Watch cacheableRequestHasTheKey where read := about "cache key of a cacheable request"

/-- The same apiRoot of the target always gives the same value of ck. -/
abbrev cacheKeyFollowsTheApiRoot : Rule (About "value of the cache key") where
  sources := [⟨"29.500", "6.10.2.4"⟩, ⟨"29.500", "6.10.2.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.sent.isRequest = true ∧ cacheKeys x.sent.request ≠ [] ∧ x.known "cache key of this apiRoot" ≠ []
  demands x := ∀ k ∈ cacheKeys x.sent.request, k ∈ x.known "cache key of this apiRoot"
  respected := { sent := firstHop [.known "cache key of this apiRoot" "1f"] (some "ck=1f") }
  broken := { sent := firstHop [.known "cache key of this apiRoot" "1f"] (some "ck=2e") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cacheKeyFollowsTheApiRoot.watch : Watch cacheKeyFollowsTheApiRoot where read := about "value of the cache key"

/-- HTTP CONNECT requests are not used with indirect communication. -/
abbrev noConnectThroughAnScp : Rule (About "method through an SCP") where
  sources := [⟨"29.500", "6.10.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.sent.throughScp = true
  demands x := x.sent.request.method ≠ "CONNECT"
  respected := { sent := firstHop }
  broken := { sent := { firstHop with request := { firstHop.request with method := "CONNECT" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noConnectThroughAnScp.watch : Watch noConnectThroughAnScp where read := about "method through an SCP"

/-- With indirect communication, an NF that sends a request connects to an SCP, over a new or an existing connection. An SCP that forwards it connects to the next hop SCP, or to an authority server for the target resource; to reach one in another PLMN, it connects to the SEPP. -/
abbrev eachHopIsTheRightOne : Rule (About "next hop with an SCP") where
  sources := [⟨"29.500", "6.10.2.3"⟩, ⟨"29.500", "6.10.12.3.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.sent.throughScp = true ∧ x.sent.next.isSome = true ∧ (x.kind = .nf ∧ x.is .scpKnown = true ∨ x.kind = .scp ∧ (x.is .addressesNextScp = true ∨ x.isNot .addressesNextScp = true))
  demands x := if x.kind = .nf ∨ x.is .addressesNextScp = true then x.sent.nextIs .scp = true else if x.sent.toOtherNetwork = true then x.sent.nextIs .sepp = true else x.sent.nextIs .nf = true
  respected := { sent := middleHop (facts := [.holds .addressesNextScp true]) }
  broken := { sent := { lastHop [] [.holds .addressesNextScp false, .known "target network" "999-01"] with next := some aUdm } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachHopIsTheRightOne.watch : Watch eachHopIsTheRightOne where read := about "next hop with an SCP"

/-- In a request through an SCP that the NF does not know, :scheme is "http" and :path has the path and the query of the target URI. :authority follows the local configuration if delegated discovery is used and not yet performed, or if the consumer selected only an NF (service) set; otherwise it is that of the target, as 6.1.4 says. -/
abbrev interceptedRequestIsPlain : Rule (About "pseudo-headers for an unknown SCP") where
  sources := [⟨"29.500", "6.10.2A.1"⟩, ⟨"29.500", "6.10.2A.3"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.sent.toItsScp = true ∧ x.isNot .scpKnown = true ∧ fieldsAreKnown x = true
  demands x := fieldOf x ":scheme" = some "http" ∧ (∀ p ∈ x.known "path and query of the target URI", fieldOf x ":path" = some p) ∧ if x.is .targetNotYetSelected = true then ∀ a ∈ x.known "authority by local configuration", authorityOf x = a else ∀ h ∈ x.known "host of the target", isHostAndPort (authorityOf x) h = true
  respected := { sent := routed anAmf anScp "udm1.example.com" nssai [] [.holds .scpKnown false, .holds .targetNotYetSelected false, .pseudoHeaders [(":scheme", "http"), (":authority", "udm1.example.com"), (":path", "/nudm-sdm/v2/imsi-1/nssai")], .known "path and query of the target URI" "/nudm-sdm/v2/imsi-1/nssai", .known "host of the target" "udm1.example.com"] }
  broken := { sent := routed anAmf anScp "udm1.example.com" nssai [] [.holds .scpKnown false, .holds .targetNotYetSelected true, .pseudoHeaders [(":scheme", "http"), (":authority", "udm1.example.com"), (":path", "/nudm-sdm/v2/imsi-1/nssai")], .known "authority by local configuration" "udm.example.com"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interceptedRequestIsPlain.watch : Watch interceptedRequestIsPlain where read := about "pseudo-headers for an unknown SCP"

/-! ## Decisions -/

/-- An NF that knows the SCP, and is not configured with a deployment-specific prefix of the SCP, considers this prefix to be empty. -/
abbrev missingPrefixIsEmpty : Rule (Decided .takesScpPrefixAsEmpty) where
  sources := [⟨"29.500", "6.10.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .scpKnown = true ∧ x.isNot .scpPrefixConfigured = true
  demands x := x.done = true
  respected := { circumstances := [(.scpKnown, true), (.scpPrefixConfigured, false)], done := true }
  broken := { circumstances := [(.scpKnown, true), (.scpPrefixConfigured, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingPrefixIsEmpty.watch : Watch missingPrefixIsEmpty where read := decided .takesScpPrefixAsEmpty

/-- An NF that does not know the SCP may still be configured to use delegated discovery through it. -/
abbrev unknownScpMayDiscover : Rule (Decided .delegatesDiscoveryToUnknownScp) where
  sources := [⟨"29.500", "6.10.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .indirectCommunication = true ∧ x.isNot .scpKnown = true
  demands x := x.done = true
  respected := { circumstances := [(.indirectCommunication, true), (.scpKnown, false)], done := true }
  broken := { circumstances := [(.indirectCommunication, true), (.scpKnown, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownScpMayDiscover.watch : Watch unknownScpMayDiscover where read := decided .delegatesDiscoveryToUnknownScp

/-- Indirect communication has the same level of security as direct communication. -/
abbrev indirectIsAsSecure : Rule (Decided .keepsSecurityOfDirectCommunication) where
  sources := [⟨"29.500", "6.10.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .indirectCommunication = true
  demands x := x.done = true
  respected := { circumstances := [(.indirectCommunication, true)], done := true }
  broken := { circumstances := [(.indirectCommunication, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indirectIsAsSecure.watch : Watch indirectIsAsSecure where read := decided .keepsSecurityOfDirectCommunication

/-- An NF and its SCP that are co-located may interact by HTTP. -/
abbrev colocatedScpMayUseHttp : Rule (Decided .usesPlainHttpWithScp) where
  sources := [⟨"29.500", "6.10.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .colocatedWithScp = true
  demands x := x.done = true
  respected := { circumstances := [(.colocatedWithScp, true)], done := true }
  broken := { circumstances := [(.colocatedWithScp, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def colocatedScpMayUseHttp.watch : Watch colocatedScpMayUseHttp where read := decided .usesPlainHttpWithScp

/-- More than one SCP may be on the path between a consumer and a producer: an SCP may forward a request to another one. -/
abbrev pathMayHaveSeveralScps : Rule (Decided .sendsThroughAnotherScp) where
  sources := [⟨"29.500", "6.10.1"⟩, ⟨"29.500", "6.10.10.1"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .indirectCommunication = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.indirectCommunication, true)], done := true }
  broken := { kind := .scp, circumstances := [(.indirectCommunication, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathMayHaveSeveralScps.watch : Watch pathMayHaveSeveralScps where read := decided .sendsThroughAnotherScp

/-- The routing mechanisms of 6.1 apply to indirect communication through a known SCP, with the additions and modifications of 6.10.2. -/
abbrev generalRoutingAppliesToo : Rule (Decided .followsGeneralRouting) where
  sources := [⟨"29.500", "6.10.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .indirectCommunication = true ∧ x.is .scpKnown = true
  demands x := x.done = true
  respected := { circumstances := [(.indirectCommunication, true), (.scpKnown, true)], done := true }
  broken := { circumstances := [(.indirectCommunication, true), (.scpKnown, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generalRoutingAppliesToo.watch : Watch generalRoutingAppliesToo where read := decided .followsGeneralRouting

/-- The routing mechanism of 6.10.2 is used when TLS is used between the NF and the SCP, or between two SCPs. -/
abbrev tlsNeedsTheKnownScpRouting : Rule (Decided .routesByKnownScp) where
  sources := [⟨"29.500", "6.10.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .tlsWithScp = true
  demands x := x.done = true
  respected := { circumstances := [(.tlsWithScp, true)], done := true }
  broken := { circumstances := [(.tlsWithScp, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tlsNeedsTheKnownScpRouting.watch : Watch tlsNeedsTheKnownScpRouting where read := decided .routesByKnownScp

/-- The routing mechanism of 6.10.2 may also be used without TLS, when network security is provided by other means. -/
abbrev knownScpRoutingMayDoWithoutTls : Rule (Decided .routesByKnownScp) where
  sources := [⟨"29.500", "6.10.2.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .scpKnown = true ∧ x.isNot .tlsWithScp = true ∧ x.is .protectedByOtherMeans = true
  demands x := x.done = true
  respected := { circumstances := [(.scpKnown, true), (.tlsWithScp, false), (.protectedByOtherMeans, true)], done := true }
  broken := { circumstances := [(.scpKnown, true), (.tlsWithScp, false), (.protectedByOtherMeans, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def knownScpRoutingMayDoWithoutTls.watch : Watch knownScpRoutingMayDoWithoutTls where read := decided .routesByKnownScp

/-- The routing mechanism of 6.10.2A, with an SCP that intercepts the requests, is not used when TLS is used between the NF and the SCP. -/
abbrev interceptionIsWithoutTls : Rule (Decided .routesThroughInterceptingScp) where
  sources := [⟨"29.500", "6.10.2A.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .tlsWithScp = true
  demands x := x.done = false
  respected := { circumstances := [(.tlsWithScp, true)], done := false }
  broken := { circumstances := [(.tlsWithScp, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interceptionIsWithoutTls.watch : Watch interceptionIsWithoutTls where read := decided .routesThroughInterceptingScp

/-- With indirect communication through an SCP that it does not know, an NF that sends a request connects directly to an authority for the target resource, through an available SCP that acts as an interception proxy. -/
abbrev interceptedClientAddressesTheTarget : Rule (Decided .connectsToTargetThroughInterceptingScp) where
  sources := [⟨"29.500", "6.10.2A.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.kind = .nf ∧ x.is .indirectCommunication = true ∧ x.isNot .scpKnown = true
  demands x := x.done = true
  respected := { circumstances := [(.indirectCommunication, true), (.scpKnown, false)], done := true }
  broken := { circumstances := [(.indirectCommunication, true), (.scpKnown, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interceptedClientAddressesTheTarget.watch : Watch interceptedClientAddressesTheTarget where read := decided .connectsToTargetThroughInterceptingScp

/-- Separate HTTP(S) connections are set up between the HTTP client and the SCP, between SCPs, and between the SCP and the HTTP server. -/
abbrev eachHopHasItsConnections : Rule (Decided .setsUpSeparateConnections) where
  sources := [⟨"29.500", "6.10.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .indirectCommunication = true ∧ x.is .scpKnown = true
  demands x := x.done = true
  respected := { circumstances := [(.indirectCommunication, true), (.scpKnown, true)], done := true }
  broken := { circumstances := [(.indirectCommunication, true), (.scpKnown, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachHopHasItsConnections.watch : Watch eachHopHasItsConnections where read := decided .setsUpSeparateConnections

/-- With indirect communication too, the HTTP/2 connections are managed as 5.2.6 says. -/
abbrev connectionsAreManagedAsUsual : Rule (Decided .followsConnectionManagement) where
  sources := [⟨"29.500", "6.10.2.2"⟩, ⟨"29.500", "6.10.2A.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := x.is .indirectCommunication = true
  demands x := x.done = true
  respected := { circumstances := [(.indirectCommunication, true)], done := true }
  broken := { circumstances := [(.indirectCommunication, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def connectionsAreManagedAsUsual.watch : Watch connectionsAreManagedAsUsual where read := decided .followsConnectionManagement

/-- The cache of an NF service consumer or of an SCP may use the query parameter ck to distinguish its objects. -/
abbrev cachesMayUseTheKey : Rule (Decided .distinguishesCacheObjectsByKey) where
  sources := [⟨"29.500", "6.10.2.6"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP"]
  applies x := x.is .keepsCache = true
  demands x := x.done = true
  respected := { circumstances := [(.keepsCache, true)], done := true }
  broken := { circumstances := [(.keepsCache, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cachesMayUseTheKey.watch : Watch cachesMayUseTheKey where read := decided .distinguishesCacheObjectsByKey

/-- The values of 3gpp-Sbi-Callback are case-insensitive. -/
abbrev callbackTypesIgnoreCase : Rule (Decided .comparesCallbackIgnoringCase) where
  sources := [⟨"29.500", "B"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP", "SEPP"]
  applies x := x.is .callbackHeaderReceived = true
  demands x := x.done = true
  respected := { circumstances := [(.callbackHeaderReceived, true)], done := true }
  broken := { circumstances := [(.callbackHeaderReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackTypesIgnoreCase.watch : Watch callbackTypesIgnoreCase where read := decided .comparesCallbackIgnoringCase

end FiveG.Sbi
