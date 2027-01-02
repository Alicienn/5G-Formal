import FiveG.Sbi.IndirectRouting

/-! What an SCP is told in order to discover, select and authorize, and how it selects (29.500 6.10.3 to 6.10.7, 6.10.11, 6.10.12.2). -/
namespace FiveG.Sbi

/-! ## What an SCP needs to know in order to select -/

/-- A demand on the messages of one case: `case`: which messages; `done`: what they then have.
From: 29.500 6.10.3.2, 29.500 6.10.3.3, 29.500 6.10.5.1, 29.500 6.10.5.2 -/
structure CaseNeed where
  case : SbiSent → Bool
  done : SbiSent → Bool
/-- The message is of one of the cases; it has all that its cases ask for; it has what one of them allows. -/
def anyCase (l : List CaseNeed) (x : SbiSent) : Bool := l.any (·.case x)
def allNeeds (l : List CaseNeed) (x : SbiSent) : Bool := l.all fun n => !n.case x || n.done x
def oneNeed (l : List CaseNeed) (x : SbiSent) : Bool := l.any fun n => n.case x && n.done x

/-- The value of the discovery header for this parameter. -/
def SbiSent.factorOf (x : SbiSent) (name : String) : Option String := x.header ("3gpp-sbi-discovery-" ++ name)
/-- One of these discovery headers is there. -/
def oneFactor (names : List String) (x : SbiSent) : Bool := names.any fun n => (x.factorOf n).isSome
/-- A discovery header is there; one that does not only describe the type of a notification. -/
def anyFactor (x : SbiSent) : Bool := x.headers.any fun h => isDiscovery h.1 && !["3gpp-sbi-discovery-notification-type", "3gpp-sbi-discovery-n1-msg-class", "3gpp-sbi-discovery-n2-info-class"].contains h.1
def delegated (x : SbiSent) : Bool := routeOf x.facts == some .delegated
def hasRoutingBinding (x : SbiSent) : Bool := x.hasHeader "3gpp-sbi-routing-binding"

/-- * With delegated discovery, a service request that does not target an existing context: discovery factors.
* A service request for an existing context, whose reselection the consumer delegates to the SCP, without 3gpp-Sbi-Routing-Binding: discovery factors.
* Without delegated discovery, a service request for which the consumer selected an NF set or an NF service set: the identity of this set.
* With delegated discovery, a PUT or POST request that creates a resource and needs features of the producer: these features. -/
def consumerNeeds : List CaseNeed := [
  ⟨fun x => x.toItsScp && x.isServiceRequest && delegated x && !x.holds .targetsExistingContext, anyFactor⟩,
  ⟨fun x => x.toItsScp && x.isServiceRequest && x.holds .targetsExistingContext && x.holds .delegatesReselection && !hasRoutingBinding x, anyFactor⟩,
  ⟨fun x => x.toItsScp && x.isServiceRequest && !delegated x && x.holds .setSelected, oneFactor ["target-nf-set-id", "target-nf-service-set-id", "amf-set-id"]⟩,
  ⟨fun x => x.toItsScp && x.isServiceRequest && delegated x && x.hasMethod ["PUT", "POST"] && x.holds .needsProducerFeatures, oneFactor ["required-features"]⟩]

/-- A default notification for which the SCP selects the consumer; one for which it may have to reselect it. -/
def scpFindsTheConsumer (x : SbiSent) : Bool := x.toItsScp && x.isCallbackRequest && x.holds .defaultNotification && delegated x
def scpReselectsTheConsumer (x : SbiSent) : Bool := x.toItsScp && x.isCallbackRequest && x.holds .defaultNotification && !delegated x && x.holds .delegatesReselection
/-- * Both: 3gpp-Sbi-Callback and the notification type; with the type N1_MESSAGE the N1 message class, with N2_INFORMATION the N2 information class.
* A default notification sent without delegated discovery has 3gpp-Sbi-Callback also when the producer reselects itself.
* The first one: the NF type of the consumer.
* The second one: the Routing Binding Indication, if there is a Binding Indication in the NF profile of the consumer; without it, the discovery factors, and the callback URI prefix, if there is one, in 3gpp-Sbi-Request-Info. -/
def defaultNotificationNeeds : List CaseNeed := [
  ⟨fun x => x.toItsScp && x.isCallbackRequest && x.holds .defaultNotification, fun x => x.hasHeader "3gpp-sbi-callback"⟩,
  ⟨fun x => scpFindsTheConsumer x || scpReselectsTheConsumer x, oneFactor ["notification-type"]⟩,
  ⟨fun x => (scpFindsTheConsumer x || scpReselectsTheConsumer x) && x.factorOf "notification-type" == some "N1_MESSAGE", oneFactor ["n1-msg-class"]⟩,
  ⟨fun x => (scpFindsTheConsumer x || scpReselectsTheConsumer x) && x.factorOf "notification-type" == some "N2_INFORMATION", oneFactor ["n2-info-class"]⟩,
  ⟨scpFindsTheConsumer, oneFactor ["target-nf-type"]⟩,
  ⟨fun x => scpReselectsTheConsumer x && x.holds .bindingInProfile, hasRoutingBinding⟩,
  ⟨fun x => scpReselectsTheConsumer x && !hasRoutingBinding x, anyFactor⟩,
  ⟨fun x => scpReselectsTheConsumer x && !hasRoutingBinding x && !(x.knows "callback URI prefix").isEmpty, fun x => has (x.parameters "3gpp-sbi-request-info") "callback-uri-prefix"⟩]

/-- * With delegated discovery, or if the consumer delegates the reselection to the SCP, with or without 3gpp-Sbi-Routing-Binding: the NF type of the target and the service name.
* If the consumer selected only an NF set or an NF service set: these two and the S-NSSAI requested.
* With delegated discovery, for an existing context: discovery factors, for the authorization procedures.
* In a notification or callback request: the NF type of the consumer, if it is available. -/
def recommendedFactors : List CaseNeed := [
  ⟨fun x => x.toItsScp && x.isServiceRequest && (delegated x || x.holds .delegatesReselection), fun x => oneFactor ["target-nf-type"] x && oneFactor ["service-names"] x⟩,
  ⟨fun x => x.toItsScp && x.isServiceRequest && !delegated x && x.holds .onlySetSelected, fun x => oneFactor ["target-nf-type"] x && oneFactor ["service-names"] x && oneFactor ["snssais"] x⟩,
  ⟨fun x => x.toItsScp && x.isServiceRequest && delegated x && x.holds .targetsExistingContext, anyFactor⟩,
  ⟨fun x => x.toItsScp && x.isCallbackRequest && !(x.knows "NF type of the consumer").isEmpty, oneFactor ["target-nf-type"]⟩]

/-- * In a service request: 3gpp-Sbi-Nrf-Uri, to indicate the NRF to use.
* In a notification or callback request without 3gpp-Sbi-Routing-Binding: discovery factors, so that the SCP can reselect the consumer.
* In a default notification for which the SCP selects the consumer: discovery factors beside those that are required. -/
def optionalFactors : List CaseNeed := [
  ⟨fun x => x.toItsScp && x.isServiceRequest, fun x => x.hasHeader "3gpp-sbi-nrf-uri"⟩,
  ⟨fun x => x.toItsScp && x.isCallbackRequest && !hasRoutingBinding x, anyFactor⟩,
  ⟨scpFindsTheConsumer, fun x => x.headers.any fun h => isDiscovery h.1 && !["notification-type", "n1-msg-class", "n2-info-class", "target-nf-type"].contains (String.ofList (h.1.toList.drop 19))⟩]

/-- * A service request with delegated discovery without access token, or whose token has a matching service-level scope only, or is for one NF instance while the SCP may have to reselect the instance: the discovery factors and 3gpp-Sbi-Access-Scope. -/
def authorizationNeeds : List CaseNeed := [
  ⟨fun x => x.toItsScp && x.isServiceRequest && delegated x && (!x.hasHeader "authorization" || x.holds .tokenHasServiceScopeOnly || x.holds .tokenIsInstanceSpecific && x.holds .reselectionMayApply),
    fun x => anyFactor x && x.hasHeader "3gpp-sbi-access-scope"⟩]

/-- The request is still in the PLMN from which it goes to another one. -/
def leavesThePlmn (x : SbiSent) : Bool := x.throughScp && (x.from_ .nf || x.from_ .scp) && x.holds .betweenPlmns && !x.holds .inTargetPlmn
/-- * With delegated discovery, the request of the NF and that of the SCP: the discovery factors, the target network and the network of the requester.
* Without it, the request that leaves the PLMN: the target network and the network of the requester. -/
def networkNeeds : List CaseNeed := [
  ⟨fun x => leavesThePlmn x && delegated x, anyFactor⟩,
  ⟨fun x => leavesThePlmn x && (delegated x || x.nextIs .sepp), fun x => oneFactor ["target-plmn-list", "target-snpn"] x && oneFactor ["requester-plmn-list", "requester-snpn-list"] x⟩]
/-- The value of this header is one that the sender knows for this thing, if it knows any. -/
def servedNetworks (x : SbiSent) : Bool := ["requester-plmn-list", "requester-snpn-list"].any fun n => (x.factorOf n).any (x.knows "network on whose behalf").contains

/-- The digits of the major version in an API Version Indication such as "^2.0.0". -/
def majorVersion (indication : String) : String := String.ofList ((indication.toList.dropWhile fun c => !c.isDigit).takeWhile Char.isDigit)

/-- A service request of an AMF to its SCP, with delegated discovery. -/
def delegating (headers : List (String × String)) (facts : List SbiFact := []) (method : String := "POST") : SbiSent :=
  let facts := .communication .delegated :: facts
  { sender := anAmf, next := some anScp, request := { aPost headers with method := method }, asked := facts, facts := facts }
/-- A notification of a UDM through its SCP. -/
def callingBack (headers : List (String × String)) (facts : List SbiFact) : SbiSent :=
  let facts := .callback "Namf_Communication_N1MessageNotify" 1 :: facts
  { sender := aUdm, next := some anScp, request := aPost headers, asked := facts, facts := facts }
def udmFactors : List (String × String) := [("3gpp-sbi-discovery-target-nf-type", "UDM"), ("3gpp-sbi-discovery-service-names", "nudm-sdm,nudm-uecm")]
/-- With what an authorized request needs. -/
def usualFactors : List (String × String) := ("3gpp-sbi-access-scope", "nudm-sdm") :: udmFactors
def plmnFactors : List (String × String) := [("3gpp-sbi-discovery-target-plmn-list", "[{\"mcc\":\"999\",\"mnc\":\"01\"}]"), ("3gpp-sbi-discovery-requester-plmn-list", "[{\"mcc\":\"123\",\"mnc\":\"45\"}]")]

/-! ## Rules on messages -/

/-- A service request to an SCP has the discovery headers that the SCP needs to select or reselect the producer (`consumerNeeds`). -/
abbrev consumerGivesTheFactors : Rule (About "factors that a consumer gives") where
  sources := [⟨"29.500", "6.10.3.2"⟩, ⟨"29.500", "6.10.5.1"⟩, ⟨"29.500", "6.10.6"⟩, ⟨"29.500", "6.10.11.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := anyCase consumerNeeds x.sent = true
  demands x := allNeeds consumerNeeds x.sent = true
  respected := { sent := delegating (("3gpp-sbi-discovery-required-features", "{}") :: usualFactors) [.holds .needsProducerFeatures true] }
  broken := { sent := delegating udmFactors [.holds .needsProducerFeatures true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerGivesTheFactors.watch : Watch consumerGivesTheFactors where read := about "factors that a consumer gives"

/-- A notification for a default notification subscription, sent through an SCP, has what the SCP needs to find or to reselect the consumer (`defaultNotificationNeeds`). -/
abbrev defaultNotificationIsDescribed : Rule (About "factors of a default notification") where
  sources := [⟨"29.500", "6.10.3.3"⟩, ⟨"29.500", "6.10.5.2"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := anyCase defaultNotificationNeeds x.sent = true
  demands x := allNeeds defaultNotificationNeeds x.sent = true
  respected := { sent := callingBack [("3gpp-sbi-callback", "Namf_Communication_N1MessageNotify"), ("3gpp-sbi-discovery-notification-type", "N1_MESSAGE"), ("3gpp-sbi-discovery-n1-msg-class", "LPP"), ("3gpp-sbi-discovery-target-nf-type", "AMF")] [.communication .delegated, .holds .defaultNotification true] }
  broken := { sent := callingBack [("3gpp-sbi-callback", "Namf_Communication_N1MessageNotify"), ("3gpp-sbi-discovery-notification-type", "N1_MESSAGE"), ("3gpp-sbi-discovery-target-nf-type", "AMF")] [.communication .delegated, .holds .defaultNotification true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultNotificationIsDescribed.watch : Watch defaultNotificationIsDescribed where read := about "factors of a default notification"

/-- A request to an SCP has the discovery headers that the text recommends for it (`recommendedFactors`). -/
abbrev usualFactorsAreGiven : Rule (About "factors that are recommended") where
  sources := [⟨"29.500", "6.10.3.2"⟩, ⟨"29.500", "6.10.5.1"⟩]
  strength := .should
  actors := ["NF service consumer", "NF service producer"]
  applies x := anyCase recommendedFactors x.sent = true
  demands x := allNeeds recommendedFactors x.sent = true
  respected := { sent := delegating usualFactors }
  broken := { sent := delegating [("3gpp-sbi-discovery-target-nf-type", "UDM")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usualFactorsAreGiven.watch : Watch usualFactorsAreGiven where read := about "factors that are recommended"

/-- A request to an SCP may have the headers that the text allows for it (`optionalFactors`). -/
abbrev moreMayBeGiven : Rule (About "factors that are optional") where
  sources := [⟨"29.500", "6.10.3.2"⟩, ⟨"29.500", "6.10.3.3"⟩, ⟨"29.500", "6.10.5.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NF service producer"]
  applies x := anyCase optionalFactors x.sent = true
  demands x := oneNeed optionalFactors x.sent = true
  respected := { sent := delegating (("3gpp-sbi-nrf-uri", "nnrf-disc: \"https://nrf1.example.com/nnrf-disc/v1\"") :: usualFactors) }
  broken := { sent := delegating [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def moreMayBeGiven.watch : Watch moreMayBeGiven where read := about "factors that are optional"

/-- If 3gpp-Sbi-Discovery-service-names has several names, the first one is that of the service of the request. -/
abbrev requestedServiceIsFirst : Rule (About "service names for an SCP") where
  sources := [⟨"29.500", "6.10.3.2"⟩, ⟨"29.500", "6.10.5.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.sent.toItsScp = true ∧ x.sent.isServiceRequest = true ∧ x.known "service of the request" ≠ [] ∧ ∃ v ∈ x.sent.factorOf "service-names", 1 < (Http.pieces ',' v.toList []).length
  demands x := ∀ v ∈ x.sent.factorOf "service-names", ∀ s ∈ (Http.pieces ',' v.toList []).head?, s ∈ x.known "service of the request"
  respected := { sent := delegating usualFactors [.known "service of the request" "nudm-sdm"] }
  broken := { sent := delegating udmFactors [.known "service of the request" "nudm-uecm"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedServiceIsFirst.watch : Watch requestedServiceIsFirst where read := about "service names for an SCP"

/-- The preferred major version in 3gpp-Sbi-Discovery-preferred-api-versions is the major version of the request URI. -/
abbrev preferredVersionIsThatOfTheUri : Rule (About "preferred API version for an SCP") where
  sources := [⟨"29.500", "6.10.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.sent.toItsScp = true ∧ x.sent.isServiceRequest = true ∧ (x.sent.factorOf "preferred-api-versions").isSome = true ∧ x.known "service of the request" ≠ [] ∧ x.known "major version of the request URI" ≠ []
  demands x := ∀ h ∈ x.sent.factorOf "preferred-api-versions", ∀ j ∈ Json.read (ascii h), ∀ s ∈ x.known "service of the request", ∀ v ∈ (j.values s).filterMap Json.string?, majorVersion v ∈ x.known "major version of the request URI"
  respected := { sent := delegating (("3gpp-sbi-discovery-preferred-api-versions", "{\"nudm-sdm\":\"^2.0.0\"}") :: usualFactors) [.known "service of the request" "nudm-sdm", .known "major version of the request URI" "2"] }
  broken := { sent := delegating [("3gpp-sbi-discovery-preferred-api-versions", "{\"nudm-sdm\":\"^1.0.0\"}")] [.known "service of the request" "nudm-sdm", .known "major version of the request URI" "2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preferredVersionIsThatOfTheUri.watch : Watch preferredVersionIsThatOfTheUri where read := about "preferred API version for an SCP"

/-- An SCP that delegates the selection to the next hop SCP forwards the 3gpp-Sbi-Discovery headers; so does, with delegated discovery, the SCP of the source PLMN towards the target PLMN. -/
abbrev factorsGoOnToTheNextScp : Rule (About "factors that an SCP forwards") where
  sources := [⟨"29.500", "6.10.3.2"⟩, ⟨"29.500", "6.10.12.2.1"⟩, ⟨"29.500", "6.10.12.4.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.sent.throughScp = true ∧ x.kind = .scp ∧ x.sent.relayed = true ∧ (x.is .delegatesToNextScp = true ∨ leavesThePlmn x.sent = true ∧ delegated x.sent = true)
  demands x := ∀ l ∈ x.sent.carried, ∀ h ∈ l.filter (fun h => isDiscovery h.1), h ∈ x.sent.headers
  respected := { sent := middleHop udmFactors [.holds .delegatesToNextScp true] udmFactors }
  broken := { sent := middleHop [] [.holds .delegatesToNextScp true] udmFactors }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def factorsGoOnToTheNextScp.watch : Watch factorsGoOnToTheNextScp where read := about "factors that an SCP forwards"

/-- A service request with delegated discovery has what the SCP needs to request an access token, when it has no token or one that may not suffice (`authorizationNeeds`). -/
abbrev accessScopeIsGiven : Rule (About "authorization information for an SCP") where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := anyCase authorizationNeeds x.sent = true
  demands x := allNeeds authorizationNeeds x.sent = true
  respected := { sent := delegating usualFactors }
  broken := { sent := delegating udmFactors }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessScopeIsGiven.watch : Watch accessScopeIsGiven where read := about "authorization information for an SCP"

/-- A request to another PLMN or SNPN has discovery headers that identify the target and the source network (`networkNeeds`). -/
abbrev networksAreNamed : Rule (About "networks of a request") where
  sources := [⟨"29.500", "6.10.12.2.1"⟩, ⟨"29.500", "6.10.12.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := anyCase networkNeeds x.sent = true
  demands x := allNeeds networkNeeds x.sent = true
  respected := { sent := delegating (plmnFactors ++ usualFactors) [.holds .betweenPlmns true] }
  broken := { sent := delegating udmFactors [.holds .betweenPlmns true] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networksAreNamed.watch : Watch networksAreNamed where read := about "networks of a request"

/-- A consumer that serves a PLMN with several PLMN IDs, or supports several SNPN IDs, gives in 3gpp-Sbi-Discovery-requester-plmn-list or requester-snpn-list the one on whose behalf it sends the request: always towards another network, and within its own, with delegated discovery, whenever it includes this header. -/
abbrev servedNetworkIsNamed : Rule (About "network on whose behalf") where
  sources := [⟨"29.500", "6.10.11.2.1"⟩, ⟨"29.500", "6.10.12.2.1"⟩, ⟨"29.500", "6.10.12.2.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.sent.toItsScp = true ∧ x.sent.isServiceRequest = true ∧ x.is .servesSeveralNetworks = true ∧ x.known "network on whose behalf" ≠ [] ∧ (x.is .betweenPlmns = true ∨ delegated x.sent = true ∧ oneFactor ["requester-plmn-list", "requester-snpn-list"] x.sent = true)
  demands x := servedNetworks x.sent = true
  respected := { sent := delegating (plmnFactors ++ usualFactors) [.holds .betweenPlmns true, .holds .servesSeveralNetworks true, .known "network on whose behalf" "[{\"mcc\":\"123\",\"mnc\":\"45\"}]"] }
  broken := { sent := delegating udmFactors [.holds .betweenPlmns true, .holds .servesSeveralNetworks true, .known "network on whose behalf" "[{\"mcc\":\"123\",\"mnc\":\"45\"}]"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servedNetworkIsNamed.watch : Watch servedNetworkIsNamed where read := about "network on whose behalf"

/-- Without delegated discovery between PLMNs, the NF or the SCP of the source PLMN selects the NF (service) set or a specific NF (service) instance of the producer, or the consumer of a notification: the request that leaves the PLMN designates it. -/
abbrev setOrInstanceIsSelectedAtTheSource : Rule (About "target selected in the source PLMN") where
  sources := [⟨"29.500", "6.10.12.2.2"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer", "SCP"]
  applies x := leavesThePlmn x.sent = true ∧ delegated x.sent = false ∧ x.sent.nextIs .sepp = true
  demands x := x.sent.hasHeader "3gpp-sbi-target-apiroot" = true ∨ x.is .requestHasTelescopicFqdn = true ∨ oneFactor ["target-nf-set-id", "target-nf-service-set-id", "amf-set-id"] x.sent = true ∨ x.is .targetSelected = true
  respected := { sent := routed anScp aSepp "sepp1.example.com" nssai (("3gpp-sbi-discovery-target-nf-set-id", "set1.udmset") :: plmnFactors) [.holds .betweenPlmns true] (some []) }
  broken := { sent := routed anScp aSepp "sepp1.example.com" nssai plmnFactors [.holds .betweenPlmns true] (some []) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setOrInstanceIsSelectedAtTheSource.watch : Watch setOrInstanceIsSelectedAtTheSource where read := about "target selected in the source PLMN"

/-- With indirect communication, 3gpp-Sbi-Callback in a notification or callback request has the major version of the API if this is higher than 1. -/
abbrev callbackHeaderHasTheVersion : Rule (About "version of a callback through an SCP") where
  sources := [⟨"29.500", "6.10.3.3"⟩, ⟨"29.500", "6.10.5.2"⟩, ⟨"29.500", "6.10.7"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.sent.throughScp = true ∧ x.kind = .nf ∧ ∃ c ∈ callbackOf x.sent.facts, 1 < c.2
  demands x := ∀ c ∈ callbackOf x.sent.facts, valuesOf (x.sent.parameters "3gpp-sbi-callback") "apiversion" = [toString c.2]
  respected := { sent := { callingBack [("3gpp-sbi-callback", "Nudm_SDM_Notification; apiversion=2")] [.communication .indirect] with asked := [.callback "Nudm_SDM_Notification" 2, .communication .indirect], facts := [.callback "Nudm_SDM_Notification" 2, .communication .indirect] } }
  broken := { sent := { callingBack [("3gpp-sbi-callback", "Nudm_SDM_Notification")] [.communication .indirect] with asked := [.callback "Nudm_SDM_Notification" 2, .communication .indirect], facts := [.callback "Nudm_SDM_Notification" 2, .communication .indirect] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackHeaderHasTheVersion.watch : Watch callbackHeaderHasTheVersion where read := about "version of a callback through an SCP"

/-- If the callback URI has a prefix and the binding procedures are not supported, the producer gives this prefix in 3gpp-Sbi-Request-Info. -/
abbrev callbackPrefixIsPassedOn : Rule (About "callback URI prefix for an SCP") where
  sources := [⟨"29.500", "6.10.7"⟩]
  strength := .should
  actors := ["NF service producer"]
  applies x := x.sent.toItsScp = true ∧ x.sent.isCallbackRequest = true ∧ x.isNot .supportsBinding = true ∧ x.known "callback URI prefix" ≠ []
  demands x := ∃ v ∈ valuesOf (x.sent.parameters "3gpp-sbi-request-info") "callback-uri-prefix", v ∈ x.known "callback URI prefix"
  respected := { sent := callingBack [("3gpp-sbi-request-info", "callback-uri-prefix=\"/abc\"")] [.communication .indirect, .holds .supportsBinding false, .known "callback URI prefix" "/abc"] }
  broken := { sent := callingBack [] [.communication .indirect, .holds .supportsBinding false, .known "callback URI prefix" "/abc"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackPrefixIsPassedOn.watch : Watch callbackPrefixIsPassedOn where read := about "callback URI prefix for an SCP"

/-- A service request that has 3gpp-Sbi-Access-Scope may have 3gpp-Sbi-Other-Access-Scopes with other scopes wanted for the access token. -/
abbrev otherScopesMayBeGiven : Rule (About "other scopes for an SCP") where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.sent.toItsScp = true ∧ x.sent.isServiceRequest = true ∧ delegated x.sent = true ∧ x.sent.hasHeader "3gpp-sbi-access-scope" = true
  demands x := x.sent.hasHeader "3gpp-sbi-other-access-scopes" = true
  respected := { sent := delegating (("3gpp-sbi-other-access-scopes", "nudm-uecm") :: usualFactors) }
  broken := { sent := delegating [("3gpp-sbi-access-scope", "nudm-sdm")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherScopesMayBeGiven.watch : Watch otherScopesMayBeGiven where read := about "other scopes for an SCP"

/-- A consumer that uses delegated discovery may include its client credentials assertion. -/
abbrev assertionMayBeGiven : Rule (About "assertion for an SCP") where
  sources := [⟨"29.500", "6.10.11.2.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.sent.toItsScp = true ∧ x.sent.isServiceRequest = true ∧ delegated x.sent = true
  demands x := x.sent.hasHeader "3gpp-sbi-client-credentials" = true
  respected := { sent := delegating (("3gpp-sbi-client-credentials", "a.b.c") :: usualFactors) }
  broken := { sent := delegating [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assertionMayBeGiven.watch : Watch assertionMayBeGiven where read := about "assertion for an SCP"

/-! ## Decisions -/

/-- With indirect communication, with or without delegated discovery, the SCP may select or reselect the NF or NF service instance to which it sends a request. -/
abbrev scpMaySelectTheInstance : Rule (Decided .selectsServerInstance) where
  sources := [⟨"29.500", "6.10.4"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .indirectCommunication = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.indirectCommunication, true)], done := true }
  broken := { kind := .scp, circumstances := [(.indirectCommunication, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpMaySelectTheInstance.watch : Watch scpMaySelectTheInstance where read := decided .selectsServerInstance

/-- By its configuration, an SCP that sends a service request to a next hop SCP may delegate the discovery and selection of the NF or service instance to the following SCPs. -/
abbrev nextScpMaySelect : Rule (Decided .leavesSelectionToNextScp) where
  sources := [⟨"29.500", "6.10.3.2"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .addressesNextScp = true ∧ x.is .localConfigurationAllows = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.addressesNextScp, true), (.localConfigurationAllows, true)], done := true }
  broken := { kind := .scp, circumstances := [(.addressesNextScp, true), (.localConfigurationAllows, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nextScpMaySelect.watch : Watch nextScpMaySelect where read := decided .leavesSelectionToNextScp

/-- If the request does not have the apiRoot of a selected NF service instance, or another instance has to be taken, the SCP selects one with the NF (service) set and the other information of the discovery headers, unless it leaves this to a next hop SCP. -/
abbrev missingTargetIsSelected : Rule (Decided .selectsTarget) where
  sources := [⟨"29.500", "6.10.2.5"⟩, ⟨"29.500", "6.10.5.1"⟩, ⟨"29.500", "6.10.12.2.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .selectionRequired = true ∧ x.isNot .delegatesToNextScp = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.selectionRequired, true), (.delegatesToNextScp, false)], done := true }
  broken := { kind := .scp, circumstances := [(.selectionRequired, true), (.delegatesToNextScp, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingTargetIsSelected.watch : Watch missingTargetIsSelected where read := decided .selectsTarget

/-- An SCP that invokes NF discovery to select the target uses the NRF indicated in 3gpp-Sbi-Nrf-Uri, if the request has this header. -/
abbrev indicatedNrfIsUsed : Rule (Decided .usesIndicatedNrf) where
  sources := [⟨"29.500", "6.10.3.2"⟩, ⟨"29.500", "6.10.5.1"⟩]
  strength := .should
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .initiatesTargetDiscovery = true ∧ x.is .indicatedNrfReceived = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.initiatesTargetDiscovery, true), (.indicatedNrfReceived, true)], done := true }
  broken := { kind := .scp, circumstances := [(.initiatesTargetDiscovery, true), (.indicatedNrfReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatedNrfIsUsed.watch : Watch indicatedNrfIsUsed where read := decided .usesIndicatedNrf

/-- An SCP may be configured to discover and select the target without interacting with the NRF. -/
abbrev scpMaySelectWithoutNrf : Rule (Decided .selectsWithoutNrf) where
  sources := [⟨"29.500", "6.10.2.5"⟩, ⟨"29.500", "6.10.3.2"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .selectionRequired = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.selectionRequired, true)], done := true }
  broken := { kind := .scp, circumstances := [(.selectionRequired, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpMaySelectWithoutNrf.watch : Watch scpMaySelectWithoutNrf where read := decided .selectsWithoutNrf

/-- An SCP that receives 3gpp-Sbi-Discovery headers that it does not support includes the corresponding query parameters in its discovery request to the NRF, unless it rejects the request. -/
abbrev unsupportedFactorGoesToTheNrf : Rule (Decided .passesFactorToNrf) where
  sources := [⟨"29.500", "6.10.3.2"⟩]
  strength := .should
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .initiatesTargetDiscovery = true ∧ x.is .unsupportedFactorReceived = true ∧ x.isNot .rejectsTheRequest = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.initiatesTargetDiscovery, true), (.unsupportedFactorReceived, true), (.rejectsTheRequest, false)], done := true }
  broken := { kind := .scp, circumstances := [(.initiatesTargetDiscovery, true), (.unsupportedFactorReceived, true), (.rejectsTheRequest, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedFactorGoesToTheNrf.watch : Watch unsupportedFactorGoesToTheNrf where read := decided .passesFactorToNrf

/-- By the policy of the operator, an SCP may reject a request that has 3gpp-Sbi-Discovery headers that it does not support. -/
abbrev unsupportedFactorMayBeRefused : Rule (Decided .rejectsUnsupportedFactor) where
  sources := [⟨"29.500", "6.10.3.2"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .unsupportedFactorReceived = true ∧ x.is .operatorPolicyAllows = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.unsupportedFactorReceived, true), (.operatorPolicyAllows, true)], done := true }
  broken := { kind := .scp, circumstances := [(.unsupportedFactorReceived, true), (.operatorPolicyAllows, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedFactorMayBeRefused.watch : Watch unsupportedFactorMayBeRefused where read := decided .rejectsUnsupportedFactor

/-- If the request has no 3gpp-Sbi-Discovery-preferred-api-versions, an SCP that selects or reselects the target, with or without delegated discovery, takes an NF or service instance that supports the major version of the request URI. -/
abbrev selectedInstanceHasTheVersion : Rule (Decided .selectsRequestedMajorVersion) where
  sources := [⟨"29.500", "6.10.3.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .selectionRequired = true ∧ x.isNot .preferredVersionsReceived = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.selectionRequired, true), (.preferredVersionsReceived, false)], done := true }
  broken := { kind := .scp, circumstances := [(.selectionRequired, true), (.preferredVersionsReceived, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectedInstanceHasTheVersion.watch : Watch selectedInstanceHasTheVersion where read := decided .selectsRequestedMajorVersion

/-- An NF may register in the NRF default notification subscriptions for the notifications that it is prepared to consume, with the notification endpoint for each type. -/
abbrev defaultSubscriptionsMayBeRegistered : Rule (Decided .registersDefaultSubscriptions) where
  sources := [⟨"29.500", "6.10.3.3"⟩, ⟨"29.500", "6.10.5.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.is .consumesNotifications = true
  demands x := x.done = true
  respected := { circumstances := [(.consumesNotifications, true)], done := true }
  broken := { circumstances := [(.consumesNotifications, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultSubscriptionsMayBeRegistered.watch : Watch defaultSubscriptionsMayBeRegistered where read := decided .registersDefaultSubscriptions

/-- A producer may be configured with the types of notifications for default notification subscriptions that it has to generate, and send them by indirect communication with delegated discovery. -/
abbrev notificationTypesMayBeConfigured : Rule (Decided .usesConfiguredNotificationTypes) where
  sources := [⟨"29.500", "6.10.3.3"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.is .defaultNotification = true ∧ x.is .delegatedDiscovery = true
  demands x := x.done = true
  respected := { circumstances := [(.defaultNotification, true), (.delegatedDiscovery, true)], done := true }
  broken := { circumstances := [(.defaultNotification, true), (.delegatedDiscovery, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationTypesMayBeConfigured.watch : Watch notificationTypesMayBeConfigured where read := decided .usesConfiguredNotificationTypes

/-- Without delegated discovery, a producer may ask the NRF, possibly through an SCP, for the default notification subscriptions of a consumer, and send the notifications to the endpoints found. -/
abbrev defaultSubscriptionsMayBeDiscovered : Rule (Decided .discoversDefaultSubscriptions) where
  sources := [⟨"29.500", "6.10.5.2"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.is .defaultNotification = true ∧ x.isNot .delegatedDiscovery = true
  demands x := x.done = true
  respected := { circumstances := [(.defaultNotification, true), (.delegatedDiscovery, false)], done := true }
  broken := { circumstances := [(.defaultNotification, true), (.delegatedDiscovery, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultSubscriptionsMayBeDiscovered.watch : Watch defaultSubscriptionsMayBeDiscovered where read := decided .discoversDefaultSubscriptions

/-- For a default notification, the SCP uses 3gpp-Sbi-Discovery-notification-type, with 3gpp-Sbi-Discovery-n1-msg-class or n2-info-class if the type is N1_MESSAGE or N2_INFORMATION, to select the endpoint and to locate the default subscription of another consumer. -/
abbrev endpointIsFoundByTheFactors : Rule (Decided .selectsEndpointByNotificationType) where
  sources := [⟨"29.500", "6.10.3.3"⟩, ⟨"29.500", "6.10.5.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .defaultNotification = true ∧ (x.is .selectionRequired = true ∨ x.is .peerReselected = true)
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.defaultNotification, true), (.selectionRequired, true)], done := true }
  broken := { kind := .scp, circumstances := [(.defaultNotification, true), (.selectionRequired, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endpointIsFoundByTheFactors.watch : Watch endpointIsFoundByTheFactors where read := decided .selectsEndpointByNotificationType

/-- If the target of a default notification cannot be reached, the producer or the SCP may reselect another consumer. -/
abbrev defaultTargetMayBeReselected : Rule (Decided .reselectsNotificationTarget) where
  sources := [⟨"29.500", "6.10.5.2"⟩]
  strength := .may
  actors := ["NF service producer", "SCP"]
  applies x := x.is .defaultNotification = true ∧ x.isNot .delegatedDiscovery = true ∧ x.is .targetUnavailable = true
  demands x := x.done = true
  respected := { circumstances := [(.defaultNotification, true), (.delegatedDiscovery, false), (.targetUnavailable, true)], done := true }
  broken := { circumstances := [(.defaultNotification, true), (.delegatedDiscovery, false), (.targetUnavailable, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultTargetMayBeReselected.watch : Watch defaultTargetMayBeReselected where read := decided .reselectsNotificationTarget

/-- A producer that reselects the consumer of a default notification may use the binding information associated with it. -/
abbrev producerMayUseTheDefaultBinding : Rule (Decided .usesBindingOfDefaultSubscription) where
  sources := [⟨"29.500", "6.10.5.2"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.kind = .nf ∧ x.is .defaultNotification = true ∧ x.isNot .delegatedDiscovery = true ∧ x.is .targetUnavailable = true ∧ x.is .reselectsItself = true ∧ x.is .bindingInfoAvailable = true
  demands x := x.done = true
  respected := { circumstances := [(.defaultNotification, true), (.delegatedDiscovery, false), (.targetUnavailable, true), (.reselectsItself, true), (.bindingInfoAvailable, true)], done := true }
  broken := { circumstances := [(.defaultNotification, true), (.delegatedDiscovery, false), (.targetUnavailable, true), (.reselectsItself, true), (.bindingInfoAvailable, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def producerMayUseTheDefaultBinding.watch : Watch producerMayUseTheDefaultBinding where read := decided .usesBindingOfDefaultSubscription

/-- An SCP that reselects the consumer of a default notification uses the Routing Binding Indication if it is available, or else the discovery headers and 3gpp-Sbi-Request-Info. -/
abbrev scpUsesTheBindingOrTheFactors : Rule (Decided .reselectsByBindingOrFactors) where
  sources := [⟨"29.500", "6.10.5.2"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .defaultNotification = true ∧ x.isNot .delegatedDiscovery = true ∧ x.is .targetUnavailable = true ∧ x.is .reselectsItself = true ∧ x.is .selectionInfoProvided = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.defaultNotification, true), (.delegatedDiscovery, false), (.targetUnavailable, true), (.reselectsItself, true), (.selectionInfoProvided, true)], done := true }
  broken := { kind := .scp, circumstances := [(.defaultNotification, true), (.delegatedDiscovery, false), (.targetUnavailable, true), (.reselectsItself, true), (.selectionInfoProvided, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpUsesTheBindingOrTheFactors.watch : Watch scpUsesTheBindingOrTheFactors where read := decided .reselectsByBindingOrFactors

/-- After the reselection of the consumer of a default notification, the producer or the SCP that did it fetches the other endpoint from the corresponding default subscription that the new consumer registered. -/
abbrev newEndpointIsFetched : Rule (Decided .fetchesEndpointOfNewConsumer) where
  sources := [⟨"29.500", "6.10.5.2"⟩]
  strength := .must
  actors := ["NF service producer", "SCP"]
  applies x := x.is .defaultNotification = true ∧ x.is .peerReselected = true
  demands x := x.done = true
  respected := { circumstances := [(.defaultNotification, true), (.peerReselected, true)], done := true }
  broken := { circumstances := [(.defaultNotification, true), (.peerReselected, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newEndpointIsFetched.watch : Watch newEndpointIsFetched where read := decided .fetchesEndpointOfNewConsumer

/-- With indirect communication without delegated discovery, the NF service consumer itself queries the NRF and selects an NF (service) set or an NF (service) instance. -/
abbrev consumerDiscoversAndSelects : Rule (Decided .discoversAndSelectsItself) where
  sources := [⟨"29.500", "6.10.5.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.is .indirectCommunication = true ∧ x.isNot .delegatedDiscovery = true ∧ x.isNot .betweenPlmns = true ∧ x.is .sendsServiceRequest = true
  demands x := x.done = true
  respected := { circumstances := [(.indirectCommunication, true), (.delegatedDiscovery, false), (.betweenPlmns, false), (.sendsServiceRequest, true)], done := true }
  broken := { circumstances := [(.indirectCommunication, true), (.delegatedDiscovery, false), (.betweenPlmns, false), (.sendsServiceRequest, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def consumerDiscoversAndSelects.watch : Watch consumerDiscoversAndSelects where read := decided .discoversAndSelectsItself

/-- With delegated discovery, the feature negotiation of 6.6.2 applies. -/
abbrev featuresAreNegotiatedAsUsual : Rule (Decided .followsFeatureNegotiation) where
  sources := [⟨"29.500", "6.10.6"⟩]
  strength := .must
  actors := ["NF service consumer", "NF service producer"]
  applies x := x.is .delegatedDiscovery = true
  demands x := x.done = true
  respected := { circumstances := [(.delegatedDiscovery, true)], done := true }
  broken := { circumstances := [(.delegatedDiscovery, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featuresAreNegotiatedAsUsual.watch : Watch featuresAreNegotiatedAsUsual where read := decided .followsFeatureNegotiation

/-- An SCP derives from the presence of 3gpp-Sbi-Callback that a request is a notification or callback request. -/
abbrev callbackHeaderMarksCallbacks : Rule (Decided .treatsRequestAsCallback) where
  sources := [⟨"29.500", "6.10.7"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .callbackHeaderReceived = true
  demands x := x.done = true
  respected := { kind := .scp, circumstances := [(.callbackHeaderReceived, true)], done := true }
  broken := { kind := .scp, circumstances := [(.callbackHeaderReceived, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def callbackHeaderMarksCallbacks.watch : Watch callbackHeaderMarksCallbacks where read := decided .treatsRequestAsCallback

end FiveG.Sbi
