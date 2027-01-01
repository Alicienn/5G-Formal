import FiveG.Nrf.QueryCriteria
import FiveG.Nrf.TokenApi

/-! What the consumer writes in the query of a discovery request (29.510 6.2.3.2.3.1, tables 1, 2 and 4): the parameters that are always there, those that depend on a condition, those that exclude each other, and their values.
What the consumer knows is in facts of its request. `factor name value`: the value that is right for this parameter. `known thing value`, with these things:
* "target network", "network of the Credentials Holder": a PLMN or an SNPN, written as in `SbiNode`. "roaming scenario", "subscription-based routing in the HPLMN", "subscription-based routing supported by the AMF": "true" when it is so.
* "SUPI available", "Routing Indicator available"; "home NRF discovery URI received"; "discovery URI of the NRF that holds the profile", as an earlier answer gave it; "NFDiscovery features supported", as a value of SupportedFeatures; "NFDiscovery features of the NRF", the same for the NRF.
* "PFCP feature required of the UPF": the name of the flag, such as "UEIP". "target PLMN of the SMF selection data": the PLMN in the targetPlmnId that the AMF received.
* "S-NSSAI of the requester in the target PLMN": an object of the type Snssai. "value configured for the participating operator's network": for the discovery of an H-SMF with indirect network sharing.
* "occasion of the discovery": the situation in which a note of the table lets a parameter be used (`notedUses`). "locality of the UPF", "configured locality of the target NF", "own locality". -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## Each parameter by itself -/

/-- A discovery request has the type of the NF looked for, `target-nf-type`, and that of the requester, `requester-nf-type`, each once and with a value. -/
abbrev discoveryNamesBothTypes : Rule (NrfSent "NF types of a discovery request") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true
  demands x := ∀ p ∈ ["target-nf-type", "requester-nf-type"], (x.asked p).length = 1 ∧ "" ∉ x.asked p
  respected := { sent := seeks "SMF" }
  broken := { sent := nrfAsk .discover (query := some "target-nf-type=SMF") }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryNamesBothTypes.watch : Watch discoveryNamesBothTypes where read := nrfMessages "NF types of a discovery request"

/-- The parameters that tell who the requester is, each with what it has to be for an NF. -/
def requesterIdentity (n : SbiNode) : List (String × String) := [("requester-nf-type", n.nfType), ("requester-nf-instance-id", n.instanceId), ("requester-nf-instance-fqdn", n.fqdn)]

/-- The NF that sends a discovery request of its own gives its own NF type, and its own NF instance ID and FQDN if it gives them. -/
abbrev requesterTellsWhoItIs : Rule (NrfSent "identity of the requester of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := fromRequester x = true
  demands x := ∀ i ∈ requesterIdentity x.sent.sender, ∀ v ∈ x.asked i.1, i.2 ≠ "" → sameText v i.2 = true
  respected := { sent := seeks "SMF" [("requester-nf-instance-id", aConsumer.instanceId)] }
  broken := { sent := seeks "SMF" [("requester-nf-instance-id", instanceOne)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requesterTellsWhoItIs.watch : Watch requesterTellsWhoItIs where read := nrfMessages "identity of the requester of a discovery"

/-- Each parameter of the table is at most once in the query, with a value of its data type, its number of items and its pattern (`queryRows`). In particular an array has one item or more, and two or more for `target-nf-instance-id-list` and `preferences-precedence`; and a parameter that may only be true is never false. -/
abbrev discoveryParametersHaveTheirForm : Rule (NrfSent "form of the query parameters of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true
  demands x := ∀ r ∈ queryRows, (x.asked r.name).length ≤ 1 ∧ (x.asked r.name).all r.fits = true
  respected := { sent := seeks "SMF" [("snssais", "[{'sst':1,'sd':'0000ab'}]"), ("tai-list", "[{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'}]"), ("nf-tai-list-ind", "true")] }
  broken := { sent := seeks "SMF" [("complete-search-result", "false")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryParametersHaveTheirForm.watch : Watch discoveryParametersHaveTheirForm where read := nrfMessages "form of the query parameters of a discovery"

/-- No service name comes twice in `service-names`. -/
abbrev namedServicesAreDistinct : Rule (NrfSent "service names of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ hasParam x "service-names" = true
  demands x := ((x.asked "service-names").flatMap fun v => Http.pieces ',' v.toList []).Nodup
  respected := { sent := seeks "UDM" [("service-names", "nudm-sdm,nudm-uecm")] }
  broken := { sent := seeks "UDM" [("service-names", "nudm-sdm,nudm-sdm")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def namedServicesAreDistinct.watch : Watch namedServicesAreDistinct where read := nrfMessages "service names of a discovery"

/-- The keys of `ext-preferred-locality` are the ranks "1", "2", "3" and so on, without a gap, the first being the most wanted. -/
abbrev localityRanksAreCounted : Rule (NrfSent "ranks of the preferred localities") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ hasParam x "ext-preferred-locality" = true
  demands x := ∀ v ∈ x.asked "ext-preferred-locality", ∀ i < (entriesOf (valueOf v)).length, toString (i + 1) ∈ (entriesOf (valueOf v)).map (·.1)
  respected := { sent := seeks "UDM" [("ext-preferred-locality", "{'1':[{'localityType':'DATA_CENTER','localityValue':'dc-123'}],'2':[{'localityType':'CITY','localityValue':'Bath'}]}")] }
  broken := { sent := seeks "UDM" [("ext-preferred-locality", "{'1':[{'localityType':'DATA_CENTER','localityValue':'dc-123'}],'3':[{'localityType':'CITY','localityValue':'Bath'}]}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localityRanksAreCounted.watch : Watch localityRanksAreCounted where read := nrfMessages "ranks of the preferred localities"

/-- The facts that give the right value of a parameter that the query has. -/
def meantValues {a : String} (x : NrfSent a) : List (String × String) := x.sent.facts.filterMap fun | .factor p v => if hasParam x p then some (p, v) else none | _ => none

/-- A parameter that the query has contains what the table defines it to contain for this discovery: its value is the one that the requester knows to be right. -/
abbrev discoveryParametersAreTrue : Rule (NrfSent "truth of the query parameters of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ meantValues x ≠ []
  demands x := ∀ m ∈ meantValues x, ∀ v ∈ x.asked m.1, sameValue v (quotes m.2) = true
  respected := { sent := seeks "SMF" [("dnn", "internet")] [.factor "dnn" "internet"] }
  broken := { sent := seeks "SMF" [("dnn", "internet")] [.factor "dnn" "ims"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryParametersAreTrue.watch : Watch discoveryParametersAreTrue where read := nrfMessages "truth of the query parameters of a discovery"

/-! ## Parameters that depend on the target or on another parameter -/

/-- A parameter that the table allows for certain NF types is only in a request for one of these types (`queryRows`). -/
abbrev discoveryParametersSuitTheTarget : Rule (NrfSent "query parameters for certain NF types") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ x.asked "target-nf-type" ≠ []
  demands x := ∀ r ∈ queryRows, hasParam x r.name = true → r.targets = [] ∨ targetIs x r.targets = true
  respected := { sent := seeks "UPF" [("smf-serving-area", "area-1")] }
  broken := { sent := seeks "UDM" [("smf-serving-area", "area-1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryParametersSuitTheTarget.watch : Watch discoveryParametersSuitTheTarget where read := nrfMessages "query parameters for certain NF types"

/-- A parameter that the table allows only beside another one is not in the query without it (`queryRows`): for example `additional-snssais` without `snssais`, or `storage-id` without `realm-id`. -/
abbrev discoveryParametersHaveTheirCompanions : Rule (NrfSent "query parameters that need another one") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true
  demands x := ∀ r ∈ queryRows, hasParam x r.name = true → ∀ n ∈ r.needs, hasParam x n = true
  respected := { sent := seeks "UDSF" [("realm-id", "r1"), ("storage-id", "s1")] }
  broken := { sent := seeks "UDSF" [("storage-id", "s1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryParametersHaveTheirCompanions.watch : Watch discoveryParametersHaveTheirCompanions where read := nrfMessages "query parameters that need another one"

/-- The parameters of the table, without the two that are mandatory, that may be in this request: its target NF type and the other parameters that it has allow it. -/
def openTo {a : String} (x : NrfSent a) : List QueryRow := queryRows.filter fun r => r.name != "target-nf-type" && r.name != "requester-nf-type" && (r.targets.isEmpty || targetIs x r.targets) && r.needs.all (hasParam x)

/-- Besides the two NF types, a request may have any other parameter of the table that its target NF type and its other parameters allow. -/
abbrev targetParametersMayBeGiven : Rule (NrfSent "optional query parameters of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ openTo x ≠ []
  demands x := ∃ r ∈ openTo x, hasParam x r.name = true
  respected := { sent := seeks "UPF" [("smf-serving-area", "area-1")] }
  broken := { sent := seeks "UPF" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetParametersMayBeGiven.watch : Watch targetParametersMayBeGiven where read := nrfMessages "optional query parameters of a discovery"

/-- `supported-features` and `area-session-id` are only there when `service-names`, or `mbs-session-id-list`, has one item only. `required-features` has as many items as `service-names`. `n1-msg-class` is only there with the notification type N1_MESSAGES, and `n2-info-class` with N2_INFORMATION. -/
abbrev companionsHaveTheRightContent : Rule (NrfSent "content of the parameters that another one needs") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ ∃ p ∈ ["supported-features", "area-session-id", "required-features", "n1-msg-class", "n2-info-class"], hasParam x p = true
  demands x := (hasParam x "supported-features" = true → countAsked x "service-names" = 1) ∧ (hasParam x "area-session-id" = true → countAsked x "mbs-session-id-list" = 1) ∧
    (hasParam x "required-features" = true → countAsked x "required-features" = countAsked x "service-names") ∧
    (hasParam x "n1-msg-class" = true → x.asked "notification-type" = ["N1_MESSAGES"]) ∧ (hasParam x "n2-info-class" = true → x.asked "notification-type" = ["N2_INFORMATION"])
  respected := { sent := seeks "UDM" [("service-names", "nudm-sdm,nudm-uecm"), ("required-features", "0,2")] }
  broken := { sent := seeks "UDM" [("service-names", "nudm-sdm,nudm-uecm"), ("supported-features", "2")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def companionsHaveTheRightContent.watch : Watch companionsHaveTheRightContent where read := nrfMessages "content of the parameters that another one needs"

/-- In `required-features`, the item of a service for which no feature is required is "0". The fact "service for which no feature is required" names such a service. -/
abbrev unneededFeaturesAreZero : Rule (NrfSent "services without required feature") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ hasParam x "required-features" = true ∧ x.known "service for which no feature is required" ≠ []
  demands x := ∀ s ∈ x.known "service for which no feature is required", ∀ p ∈ (itemsAsked x "service-names").zip (itemsAsked x "required-features"), p.1.string? = some s → p.2.string? = some "0"
  respected := { sent := seeks "UDM" [("service-names", "nudm-sdm,nudm-uecm"), ("required-features", "0,2")] [.known "service for which no feature is required" "nudm-sdm"] }
  broken := { sent := seeks "UDM" [("service-names", "nudm-sdm,nudm-uecm"), ("required-features", "1,2")] [.known "service for which no feature is required" "nudm-sdm"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unneededFeaturesAreZero.watch : Watch unneededFeaturesAreZero where read := nrfMessages "services without required feature"

/-- The parameters that express a preference: their names say so. -/
def isPreference (name : String) : Bool := startsWithText name "preferred-" || startsWithText name "ext-preferred-"
def preferencesAsked {a : String} (x : NrfSent a) : List String := (x.query.map (·.1)).filter isPreference

/-- `preferences-precedence` is only in a query with two parameters or more that express a preference, and it names parameters of this sort that the query has. -/
abbrev precedenceOrdersThePreferences : Rule (NrfSent "precedence of the preferences") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ hasParam x "preferences-precedence" = true
  demands x := 2 ≤ (preferencesAsked x).length ∧ ∀ i ∈ itemsAsked x "preferences-precedence", ∃ p ∈ preferencesAsked x, i.string? = some p
  respected := { sent := seeks "UDM" [("preferred-locality", "dc-123"), ("preferred-full-plmn", "true"), ("preferences-precedence", "preferred-full-plmn,preferred-locality")] }
  broken := { sent := seeks "UDM" [("preferred-locality", "dc-123"), ("preferences-precedence", "preferred-full-plmn,preferred-locality")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def precedenceOrdersThePreferences.watch : Watch precedenceOrdersThePreferences where read := nrfMessages "precedence of the preferences"

/-- The parameters of which a query has one at most. -/
def exclusiveParameters : List (String × String) := [("target-nf-instance-id", "target-nf-instance-id-list"), ("pgw-ind", "preferred-pgw-ind")]

/-- A query has one at most of `target-nf-instance-id` and `target-nf-instance-id-list`, and one at most of `pgw-ind` and `preferred-pgw-ind`. -/
abbrev someParametersExcludeEachOther : Rule (NrfSent "query parameters that exclude each other") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ ∃ p ∈ exclusiveParameters, hasParam x p.1 = true ∨ hasParam x p.2 = true
  demands x := ∀ p ∈ exclusiveParameters, ¬ (hasParam x p.1 = true ∧ hasParam x p.2 = true)
  respected := { sent := seeks "SMF" [("pgw-ind", "true")] }
  broken := { sent := seeks "SMF" [("pgw-ind", "true"), ("preferred-pgw-ind", "true")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someParametersExcludeEachOther.watch : Watch someParametersExcludeEachOther where read := nrfMessages "query parameters that exclude each other"

/-- The numbers of the features, up to 64, that a bit mask has. -/
def featureNumbers (mask : String) : List Nat := ((List.range 64).map (· + 1)).filter (hasFeature mask ·)
/-- For each service, the features that the query requires, and those that it prefers. -/
def requiredFeatures {a : String} (x : NrfSent a) : List (String × String) := ((itemsAsked x "service-names").zip (itemsAsked x "required-features")).filterMap fun (s, m) => match s.string?, m.string? with | some s, some m => some (s, m) | _, _ => none
def preferredFeatures {a : String} (x : NrfSent a) : List (String × String) := ((x.asked "preferred-features").flatMap fun v => entriesOf (valueOf v)).filterMap fun (s, m) => m.string?.map (s, ·)

/-- No feature of a service is both in `required-features` and in `preferred-features`. -/
abbrev featureIsRequiredOrPreferred : Rule (NrfSent "features required and preferred") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ hasParam x "required-features" = true ∧ hasParam x "preferred-features" = true
  demands x := ∀ r ∈ requiredFeatures x, ∀ p ∈ preferredFeatures x, r.1 = p.1 → ∀ n ∈ featureNumbers r.2, n ∉ featureNumbers p.2
  respected := { sent := seeks "UDM" [("service-names", "nudm-sdm"), ("required-features", "1"), ("preferred-features", "{'nudm-sdm':'2'}")] }
  broken := { sent := seeks "UDM" [("service-names", "nudm-sdm"), ("required-features", "3"), ("preferred-features", "{'nudm-sdm':'2'}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def featureIsRequiredOrPreferred.watch : Watch featureIsRequiredOrPreferred where read := nrfMessages "features required and preferred"

/-- `complete-profile` is only in a request of an SCP. `ind-com-with-del-disc` and `ind-com-wo-del-disc` are only in a request of an NRF or an SCP. An NRF also carries on what it received. -/
abbrev someParametersAreForIntermediaries : Rule (NrfSent "query parameters for an SCP or an NRF") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ x.relays = none
  demands x := (hasParam x "complete-profile" = true → x.sent.sender.kind = .scp) ∧ ∀ p ∈ selectionOffers, hasParam x p = true → x.sent.sender.kind = .scp ∨ x.byNrf = true
  respected := { sent := seeks "SMF" [("complete-profile", "true")] (sender := nrfScp) }
  broken := { sent := seeks "SMF" [("complete-profile", "true")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someParametersAreForIntermediaries.watch : Watch someParametersAreForIntermediaries where read := nrfMessages "query parameters for an SCP or an NRF"

/-- An SCP may ask for complete profiles with `complete-profile`; an SCP or an NRF may tell with `ind-com-with-del-disc` or `ind-com-wo-del-disc` that it supports the selection in the target domain. -/
abbrev intermediaryMayAskForMore : Rule (NrfSent "optional parameters of an SCP or an NRF") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ (x.sent.sender.kind = .scp ∨ x.byNrf = true)
  demands x := ∃ p ∈ "complete-profile" :: selectionOffers, hasParam x p = true ∧ (p = "complete-profile" → x.sent.sender.kind = .scp)
  respected := { sent := seeks "SMF" [("ind-com-with-del-disc", "true")] (sender := nrfScp) }
  broken := { sent := seeks "SMF" (sender := nrfScp) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediaryMayAskForMore.watch : Watch intermediaryMayAskForMore where read := nrfMessages "optional parameters of an SCP or an NRF"

/-! ## Parameters that a condition requires -/

/-- The value of the parameter names this network. -/
def paramNames {a : String} (x : NrfSent a) (parameter network : String) : Bool := (x.asked parameter).any fun v => namesNetwork (valueOf v) network

/-- When an NF of a PLMN looks for services of another PLMN, its request names this other one, and only it, in `target-plmn-list`, and the PLMN of the requester in `requester-plmn-list`. -/
abbrev otherPlmnIsNamed : Rule (NrfSent "PLMNs of a discovery between PLMNs") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ x.relays = none ∧ x.byNrf = false ∧ isPlmn x.sent.sender.network = true ∧ ∃ n ∈ otherTargets x, isPlmn n = true
  demands x := countAsked x "target-plmn-list" = 1 ∧ (∃ n ∈ otherTargets x, paramNames x "target-plmn-list" n = true) ∧ paramNames x "requester-plmn-list" x.sent.sender.network = true
  respected := { sent := seeks "UDM" [("target-plmn-list", "[{'mcc':'999','mnc':'01'}]"), ("requester-plmn-list", "[{'mcc':'123','mnc':'45'}]")] [.known "target network" "999-01"] }
  broken := { sent := seeks "UDM" [("target-plmn-list", "[{'mcc':'999','mnc':'01'}]")] [.known "target network" "999-01"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherPlmnIsNamed.watch : Watch otherPlmnIsNamed where read := nrfMessages "PLMNs of a discovery between PLMNs"

/-- A requester that looks for services in its own PLMN or SNPN may also give `requester-plmn-list` or `requester-snpn-list`. -/
abbrev ownNetworkMayBeNamed : Rule (NrfSent "network of the requester inside a network") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ x.relays = none ∧ x.byNrf = false ∧ x.known "target network" = [x.sent.sender.network]
  demands x := hasParam x "requester-plmn-list" = true ∨ hasParam x "requester-snpn-list" = true
  respected := { sent := seeks "UDM" [("requester-plmn-list", "[{'mcc':'123','mnc':'45'}]")] [.known "target network" "123-45"] }
  broken := { sent := seeks "UDM" [] [.known "target network" "123-45"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownNetworkMayBeNamed.watch : Watch ownNetworkMayBeNamed where read := nrfMessages "network of the requester inside a network"

/-- The NRF of the source PLMN may leave `target-plmn-list` out of the discovery request that it sends to the NRF of the target PLMN. -/
abbrev targetPlmnMayBeLeftOutBetweenNrfs : Rule (NrfSent "target PLMN between two NRFs") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.asksFor [.discover] = true ∧ x.byNrf = true ∧ ∃ n ∈ x.sent.next, n.nfType = "NRF" ∧ n.network ≠ x.sent.sender.network
  demands x := hasParam x "target-plmn-list" = false
  respected := { sent := seeks "UDM" (sender := anNrf) (to := homeNrf) }
  broken := { sent := seeks "UDM" [("target-plmn-list", "[{'mcc':'999','mnc':'01'}]")] (sender := anNrf) (to := homeNrf) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetPlmnMayBeLeftOutBetweenNrfs.watch : Watch targetPlmnMayBeLeftOutBetweenNrfs where read := nrfMessages "target PLMN between two NRFs"

/-- When services of certain PLMN IDs are looked for in a PLMN that has several, `target-plmn-list` names each of them. The fact "PLMN ID wanted among those of the PLMN" gives them. -/
abbrev wantedPlmnIsNamed : Rule (NrfSent "target PLMN IDs inside a PLMN") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ x.known "PLMN ID wanted among those of the PLMN" ≠ []
  demands x := ∀ n ∈ x.known "PLMN ID wanted among those of the PLMN", paramNames x "target-plmn-list" n = true
  respected := { sent := seeks "UDM" [("target-plmn-list", "[{'mcc':'123','mnc':'46'}]")] [.known "PLMN ID wanted among those of the PLMN" "123-46"] }
  broken := { sent := seeks "UDM" [] [.known "PLMN ID wanted among those of the PLMN" "123-46"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wantedPlmnIsNamed.watch : Watch wantedPlmnIsNamed where read := nrfMessages "target PLMN IDs inside a PLMN"

/-- When an NF that belongs to an SNPN looks for services of another network, SNPN or PLMN, its request names its SNPN in `requester-snpn-list`. -/
abbrev snpnRequesterIsNamed : Rule (NrfSent "SNPN of the requester of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ x.relays = none ∧ x.byNrf = false ∧ isSnpnId x.sent.sender.network = true ∧ otherTargets x ≠ []
  demands x := paramNames x "requester-snpn-list" x.sent.sender.network = true
  respected := { sent := seeks "UDM" [("target-plmn-list", "[{'mcc':'999','mnc':'01'}]"), ("requester-snpn-list", "[{'mcc':'123','mnc':'45','nid':'000007ed9d5'}]")] [.known "target network" "999-01"] { aConsumer with network := "123-45-000007ed9d5" } }
  broken := { sent := seeks "UDM" [("target-plmn-list", "[{'mcc':'999','mnc':'01'}]")] [.known "target network" "999-01"] { aConsumer with network := "123-45-000007ed9d5" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnRequesterIsNamed.watch : Watch snpnRequesterIsNamed where read := nrfMessages "SNPN of the requester of a discovery"

/-- When services of a certain SNPN are looked for, the request names it in `target-snpn`. When the Credentials Holder owns the subscription of the UE in an SNPN scenario, the request names it too: in `target-snpn` if it is an SNPN, in `target-plmn-list` if it is a PLMN. -/
abbrev snpnTargetIsNamed : Rule (NrfSent "SNPN or Credentials Holder that a discovery aims at") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ x.relays = none ∧ x.byNrf = false ∧ ((∃ n ∈ x.known "target network", isSnpnId n = true) ∨ x.known "network of the Credentials Holder" ≠ [])
  demands x := (∀ n ∈ x.known "target network" ++ x.known "network of the Credentials Holder", isSnpnId n = true → paramNames x "target-snpn" n = true) ∧ ∀ n ∈ x.known "network of the Credentials Holder", isPlmn n = true → paramNames x "target-plmn-list" n = true
  respected := { sent := seeks "UDM" [("target-plmn-list", "[{'mcc':'999','mnc':'01'}]")] [.known "network of the Credentials Holder" "999-01"] }
  broken := { sent := seeks "UDM" [] [.known "target network" "123-45-000007ed9d5"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def snpnTargetIsNamed.watch : Watch snpnTargetIsNamed where read := nrfMessages "SNPN or Credentials Holder that a discovery aims at"

/-- A requester that received before the URI of the discovery service of the home NRF, to be used for the discovery, gives it in `hnrf-uri`. -/
abbrev homeNrfUriIsPassedOn : Rule (NrfSent "URI of the home NRF in a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ x.relays = none ∧ x.known "home NRF discovery URI received" ≠ []
  demands x := ∃ u ∈ x.known "home NRF discovery URI received", paramOf x "hnrf-uri" = some u
  respected := { sent := seeks "UDM" [("hnrf-uri", "https://nrf.example.org/nnrf-disc/v1")] [.known "home NRF discovery URI received" "https://nrf.example.org/nnrf-disc/v1"] }
  broken := { sent := seeks "UDM" [] [.known "home NRF discovery URI received" "https://nrf.example.org/nnrf-disc/v1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeNrfUriIsPassedOn.watch : Watch homeNrfUriIsPassedOn where read := nrfMessages "URI of the home NRF in a discovery"

/-- A request for an AUSF or a UDM, in a roaming scenario, or in another one when the HPLMN uses subscription-based routing to a target core network, has the SUPI or the Routing Indicator, or both, if the requester has one of them. -/
abbrev ausfAndUdmAreFoundByUser : Rule (NrfSent "user of a discovery of an AUSF or a UDM") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ targetIs x ["AUSF", "UDM"] = true ∧ (x.known "roaming scenario" = ["true"] ∨ x.known "subscription-based routing in the HPLMN" = ["true"]) ∧
    (x.known "SUPI available" ≠ [] ∨ x.known "Routing Indicator available" ≠ [])
  demands x := (∃ v ∈ x.asked "supi", v ∈ x.known "SUPI available") ∨ ∃ v ∈ x.asked "routing-indicator", v ∈ x.known "Routing Indicator available"
  respected := { sent := seeks "UDM" [("routing-indicator", "0012")] [.known "roaming scenario" "true", .known "Routing Indicator available" "0012"] }
  broken := { sent := seeks "UDM" [] [.known "roaming scenario" "true", .known "SUPI available" "imsi-123450000000001"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ausfAndUdmAreFoundByUser.watch : Watch ausfAndUdmAreFoundByUser where read := nrfMessages "user of a discovery of an AUSF or a UDM"

/-- The numbers, as 29.510 6.2.9 gives them, of the features of NFDiscovery that a requester has to tell: Service-Map, Enh-NF-Discovery, Complete-Profile-Discovery, Allowed-ruleset, Canary-Release, RID-NfGroupId-Mapping, DNN-List-Optimization and Shared-Data. -/
def featuresToTell : List Nat := [6, 10, 31, 38, 40, 44, 46, 47]

/-- A requester that supports one of the features Service-Map, Enh-NF-Discovery, Allowed-ruleset, RID-NfGroupId-Mapping, DNN-List-Optimization, Shared-Data, Canary-Release and Complete-Profile-Discovery (`featuresToTell`) has `requester-features` in its request, with the features of NFDiscovery that it supports. -/
abbrev discoveryFeaturesAreTold : Rule (NrfSent "NFDiscovery features of the requester") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ x.relays = none ∧ ∃ m ∈ x.known "NFDiscovery features supported", ∃ n ∈ featuresToTell, hasFeature m n = true
  demands x := ∃ m ∈ x.known "NFDiscovery features supported", ∃ v ∈ x.asked "requester-features", featureNumbers v = featureNumbers m
  respected := { sent := seeks "UDM" [("requester-features", "20")] [.known "NFDiscovery features supported" "20"] }
  broken := { sent := seeks "UDM" [] [.known "NFDiscovery features supported" "20"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryFeaturesAreTold.watch : Watch discoveryFeaturesAreTold where read := nrfMessages "NFDiscovery features of the requester"

/-- The request is for the host of this URI. -/
def addressedTo (r : Http.Request) (uri : String) : Bool := (Http.Uri.read uri).any fun u => sameText u.authority r.uri.authority

/-- A requester that supports none of these features may also have `requester-features` in its request. -/
abbrev otherFeaturesMayBeTold : Rule (NrfSent "optional NFDiscovery features of the requester") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ x.relays = none ∧ x.known "NFDiscovery features supported" ≠ [] ∧ ∀ m ∈ x.known "NFDiscovery features supported", ∀ n ∈ featuresToTell, hasFeature m n = false
  demands x := hasParam x "requester-features" = true
  respected := { sent := seeks "UDM" [("requester-features", "2")] [.known "NFDiscovery features supported" "2"] }
  broken := { sent := seeks "UDM" [] [.known "NFDiscovery features supported" "2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherFeaturesMayBeTold.watch : Watch otherFeaturesMayBeTold where read := nrfMessages "optional NFDiscovery features of the requester"

/-- A request for one NF instance, or for a list of them, that goes to another NRF than the one that holds the profile has the URI of this one in `nrf-disc-uri`, if an earlier answer gave it to the consumer. -/
abbrev holderOfTheProfileIsNamed : Rule (NrfSent "NRF that holds the profile looked for") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ (hasParam x "target-nf-instance-id" = true ∨ hasParam x "target-nf-instance-id-list" = true) ∧ ∃ u ∈ x.known "discovery URI of the NRF that holds the profile", addressedTo x.request u = false
  demands x := ∃ u ∈ x.known "discovery URI of the NRF that holds the profile", paramOf x "nrf-disc-uri" = some u
  respected := { sent := seeks "UDM" [("target-nf-instance-id", instanceOne), ("nrf-disc-uri", "https://nrf2.example.com/nnrf-disc/v1")] [.known "discovery URI of the NRF that holds the profile" "https://nrf2.example.com/nnrf-disc/v1"] }
  broken := { sent := seeks "UDM" [("target-nf-instance-id", instanceOne)] [.known "discovery URI of the NRF that holds the profile" "https://nrf2.example.com/nnrf-disc/v1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def holderOfTheProfileIsNamed.watch : Watch holderOfTheProfileIsNamed where read := nrfMessages "NRF that holds the profile looked for"

/-! ## What the notes ask of the consumer -/

/-- The flags of PFCP features that have a parameter of their own in the table, each with this parameter. -/
def pfcpCompanions : List (String × String) := [("MPTCP", "atsss-capability"), ("ATSSS_LL", "atsss-capability"), ("UEIP", "upf-ue-ip-addr-ind"), ("RTTL", "redundant-gtpu")]

/-- A consumer that asks for a UPF with `required-pfcp-features` and requires one of the features MPTCP, ATSSS_LL, UEIP and RTTL also has the parameter for this UPF feature (`pfcpCompanions`): `atsss-capability`, `upf-ue-ip-addr-ind` or `redundant-gtpu`, not with the value false. -/
abbrev pfcpFeatureHasItsParameter : Rule (NrfSent "PFCP features required of a UPF") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ hasParam x "required-pfcp-features" = true ∧ ∃ c ∈ pfcpCompanions, c.1 ∈ x.known "PFCP feature required of the UPF"
  demands x := ∀ c ∈ pfcpCompanions, c.1 ∈ x.known "PFCP feature required of the UPF" → ∃ v ∈ x.asked c.2, v ≠ "false"
  respected := { sent := seeks "UPF" [("required-pfcp-features", "000004"), ("upf-ue-ip-addr-ind", "true")] [.known "PFCP feature required of the UPF" "UEIP"] }
  broken := { sent := seeks "UPF" [("required-pfcp-features", "000004")] [.known "PFCP feature required of the UPF" "UEIP"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pfcpFeatureHasItsParameter.watch : Watch pfcpFeatureHasItsParameter where read := nrfMessages "PFCP features required of a UPF"

/-- An AMF that looks for a V-SMF or an I-SMF with `vsmf-support-ind` or `ismf-support-ind` also gives parameters for what it requires of this SMF, such as the slice. -/
abbrev visitedSmfNeedsOtherCriteria : Rule (NrfSent "other criteria for a V-SMF or an I-SMF") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := fromRequester x = true ∧ x.sent.sender.nfType = "AMF" ∧ (x.asked "vsmf-support-ind" = ["true"] ∨ x.asked "ismf-support-ind" = ["true"])
  demands x := ∃ p ∈ x.query, p.1 ∉ ["target-nf-type", "vsmf-support-ind", "ismf-support-ind", "requester-features", "limit", "max-payload-size", "max-payload-size-ext"] ∧ p.1 ∉ (requesterIdentity x.sent.sender).map (·.1)
  respected := { sent := seeks "SMF" [("vsmf-support-ind", "true"), ("snssais", "[{'sst':1}]")] }
  broken := { sent := seeks "SMF" [("vsmf-support-ind", "true")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def visitedSmfNeedsOtherCriteria.watch : Watch visitedSmfNeedsOtherCriteria where read := nrfMessages "other criteria for a V-SMF or an I-SMF"

/-- An AMF that supports subscription-based routing to a target core network, and that received a target PLMN with the SMF selection data, gives this PLMN as Operator Identifier in `dnn` when it looks for an SMF. -/
abbrev targetPlmnIsInTheDnn : Rule (NrfSent "target PLMN in the DNN of an SMF discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := fromRequester x = true ∧ x.sent.sender.nfType = "AMF" ∧ targetIs x ["SMF"] = true ∧ x.known "subscription-based routing supported by the AMF" = ["true"] ∧ x.known "target PLMN of the SMF selection data" ≠ []
  demands x := ∃ n ∈ x.known "target PLMN of the SMF selection data", ∃ v ∈ x.asked "dnn", (dnnParts v).operator = some (operatorIdentifier (networkParts n).1 (networkParts n).2.1)
  respected := { sent := seeks "SMF" [("dnn", "internet.mnc001.mcc999.gprs")] [.known "subscription-based routing supported by the AMF" "true", .known "target PLMN of the SMF selection data" "999-01"] }
  broken := { sent := seeks "SMF" [("dnn", "internet")] [.known "subscription-based routing supported by the AMF" "true", .known "target PLMN of the SMF selection data" "999-01"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def targetPlmnIsInTheDnn.watch : Watch targetPlmnIsInTheDnn where read := nrfMessages "target PLMN in the DNN of an SMF discovery"

/-- In a discovery in another PLMN, `requester-snssais` has the S-NSSAIs of the target PLMN that correspond to those of the requester. -/
abbrev requesterSlicesAreThoseOfTheTarget : Rule (NrfSent "S-NSSAIs of the requester between PLMNs") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ x.relays = none ∧ otherTargets x ≠ [] ∧ hasParam x "requester-snssais" = true ∧ x.known "S-NSSAI of the requester in the target PLMN" ≠ []
  demands x := ∀ s ∈ itemsAsked x "requester-snssais", ∃ v ∈ x.known "S-NSSAI of the requester in the target PLMN", s.same (valueOf v) = true
  respected := { sent := seeks "UDM" [("requester-snssais", "[{'sst':2}]")] [.known "target network" "999-01", .known "S-NSSAI of the requester in the target PLMN" (quotes "{'sst':2}")] }
  broken := { sent := seeks "UDM" [("requester-snssais", "[{'sst':1}]")] [.known "target network" "999-01", .known "S-NSSAI of the requester in the target PLMN" (quotes "{'sst':2}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requesterSlicesAreThoseOfTheTarget.watch : Watch requesterSlicesAreThoseOfTheTarget where read := nrfMessages "S-NSSAIs of the requester between PLMNs"

/-- `requester-nf-instance-fqdn` is only in a request to an NRF of the PLMN of the requester. -/
abbrev requesterDomainStaysInThePlmn : Rule (NrfSent "domain of the requester of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := fromRequester x = true ∧ hasParam x "requester-nf-instance-fqdn" = true
  demands x := ∀ n ∈ x.sent.next, n.network = "" ∨ n.network = x.sent.sender.network
  respected := { sent := seeks "UDM" [("requester-nf-instance-fqdn", "amf1.example.com")] }
  broken := { sent := seeks "UDM" [("requester-nf-instance-fqdn", "amf1.example.com")] (to := homeNrf) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requesterDomainStaysInThePlmn.watch : Watch requesterDomainStaysInThePlmn where read := nrfMessages "domain of the requester of a discovery"

/-- In this release, a consumer uses `home-pub-key-id` only for an AUSF or a UDM of its own PLMN. -/
abbrev homeKeyIsForTheOwnPlmn : Rule (NrfSent "Home Network Public Key in a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.discover] = true ∧ x.relays = none ∧ hasParam x "home-pub-key-id" = true
  demands x := otherTargets x = []
  respected := { sent := seeks "UDM" [("routing-indicator", "0012"), ("home-pub-key-id", "1")] [.known "target network" "123-45"] }
  broken := { sent := seeks "UDM" [("routing-indicator", "0012"), ("home-pub-key-id", "1")] [.known "target network" "999-01"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeKeyIsForTheOwnPlmn.watch : Watch homeKeyIsForTheOwnPlmn where read := nrfMessages "Home Network Public Key in a discovery"

/-- A consumer that looks for the primary or central NSACF of a PLMN, or, when roaming, for the NSACF of the HPLMN, sets `nsac-sai` to "ENTIRE_PLMN". -/
abbrev centralNsacfIsForTheWholePlmn : Rule (NrfSent "NSAC service area of a discovery") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.asksFor [.discover] = true ∧ targetIs x ["NSACF"] = true ∧ hasParam x "nsac-sai" = true ∧ ∃ v ∈ x.known "NSACF looked for", v = "primary or central" ∨ v = "of the HPLMN when roaming"
  demands x := x.asked "nsac-sai" = ["ENTIRE_PLMN"]
  respected := { sent := seeks "NSACF" [("nsac-sai", "ENTIRE_PLMN")] [.known "NSACF looked for" "primary or central"] }
  broken := { sent := seeks "NSACF" [("nsac-sai", "area-1")] [.known "NSACF looked for" "of the HPLMN when roaming"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def centralNsacfIsForTheWholePlmn.watch : Watch centralNsacfIsForTheWholePlmn where read := nrfMessages "NSAC service area of a discovery"

/-- `supi`, `gpsi` and `group-id-list` are used for a P-CSCF only if the NRF supports the feature Enh-PCSCF-Disc, number 54. -/
abbrev pcscfByUserNeedsTheFeature : Rule (NrfSent "P-CSCF discovered by user") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true ∧ targetIs x ["PCSCF"] = true ∧ (∃ p ∈ ["supi", "gpsi", "group-id-list"], hasParam x p = true) ∧ x.known "NFDiscovery features of the NRF" ≠ []
  demands x := ∃ m ∈ x.known "NFDiscovery features of the NRF", hasFeature m 54 = true
  respected := { sent := seeks "PCSCF" [("supi", "imsi-123450000000001")] [.known "NFDiscovery features of the NRF" "20000000000000"] }
  broken := { sent := seeks "PCSCF" [("supi", "imsi-123450000000001")] [.known "NFDiscovery features of the NRF" "20"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcscfByUserNeedsTheFeature.watch : Watch pcscfByUserNeedsTheFeature where read := nrfMessages "P-CSCF discovered by user"

/-- The parameters by which an AMF may find an H-SMF with indirect network sharing. -/
def sharingParameters : List String := ["preferred-locality", "ext-preferred-locality", "preferred-tai", "serving-scope", "preferred-serving-scope"]
/-- The AMF looks for an H-SMF in the network of the participating operator, and has values configured for this. -/
def seeksSharedSmf {a : String} (x : NrfSent a) : Bool := fromRequester x && x.sent.sender.nfType == "AMF" && targetIs x ["SMF"] && x.known "occasion of the discovery" == ["H-SMF with indirect network sharing"]

/-- An AMF that finds the H-SMF of a participating operator with one of `sharingParameters` gives it a value configured for the network of this operator. -/
abbrev sharingValuesAreConfigured : Rule (NrfSent "values for an H-SMF with indirect network sharing") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := seeksSharedSmf x = true ∧ ∃ p ∈ sharingParameters, hasParam x p = true
  demands x := ∀ p ∈ sharingParameters, ∀ v ∈ x.asked p, ∃ c ∈ x.known "value configured for the participating operator's network", sameValue v (quotes c) = true
  respected := { sent := seeks "SMF" [("serving-scope", "area-9")] [.known "occasion of the discovery" "H-SMF with indirect network sharing", .known "value configured for the participating operator's network" "area-9"] }
  broken := { sent := seeks "SMF" [("serving-scope", "area-9")] [.known "occasion of the discovery" "H-SMF with indirect network sharing"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharingValuesAreConfigured.watch : Watch sharingValuesAreConfigured where read := nrfMessages "values for an H-SMF with indirect network sharing"

/-- A use that a note of the table gives as an example or a possibility: who looks for what, on which occasion, and the parameters that it may then give, all together. An empty type stands for any.
From: 29.510 6.2.3.2.3.1 -/
structure NotedUse where
  requester : String := ""
  target : String := ""
  occasion : String
  parameters : List String
def notedUses : List NotedUse := [
  ⟨"AMF", "SMF", "establishment of a PDU session", ["dnn", "snssais", "preferred-tai"]⟩, ⟨"SMF", "UPF", "UPF that serves a TAI", ["preferred-tai"]⟩, ⟨"SMF", "PCSCF", "P-CSCF close to the UPF", ["preferred-locality"]⟩,
  ⟨"SMF", "NEF", "anchor NEF after EPS to 5GS idle mobility", ["nef-id"]⟩, ⟨"AMF", "SMF", "I-SMF after a change of AMF", ["preferred-nf-instances"]⟩, ⟨"SCP", "", "consumer with a default notification subscription", ["notification-type"]⟩,
  ⟨"SMF", "UPF", "UPF for data forwarding in a serving area", ["data-forwarding", "smf-serving-area"]⟩, ⟨"SMF", "UPF", "UPF for data forwarding in a TAI", ["data-forwarding", "tai"]⟩, ⟨"AMF", "SMF", "V-SMF for the full VPLMN", ["preferred-full-plmn"]⟩,
  ⟨"AMF", "SMF", "V-SMF", ["vsmf-support-ind"]⟩, ⟨"AMF", "SMF", "I-SMF", ["ismf-support-ind"]⟩, ⟨"", "", "NF that serves an area", ["serving-scope"]⟩, ⟨"MB_SMF", "AMF", "AMF that serves an MBS service area", ["tai"]⟩,
  ⟨"", "", "NF instance known as overloaded or silent", ["exclude-nfinst-list"]⟩, ⟨"", "", "NF service instance known as overloaded or silent", ["exclude-nfservinst-list"]⟩, ⟨"", "", "NF service set known as overloaded or silent", ["exclude-nfserviceset-list"]⟩,
  ⟨"", "", "NF set known as overloaded or silent", ["exclude-nfset-list"]⟩, ⟨"", "UPF", "UPF of an IPv4 address of a UE", ["ue-ipv4-address"]⟩, ⟨"", "UPF", "UPF of an IPv4 address of a UE in an IP domain", ["ue-ipv4-address", "ip-domain"]⟩,
  ⟨"", "UPF", "UPF of an IPv6 prefix of a UE", ["ue-ipv6-prefix"]⟩, ⟨"AMF", "SMF", "I-SMF for local offloading", ["lom-tai-list"]⟩, ⟨"", "", "collocated NFs", ["preferred-collocated-nf-types"]⟩]
/-- The uses that the notes give for this request. -/
def usesOf {a : String} (x : NrfSent a) : List NotedUse := notedUses.filter fun u =>
  (u.requester == "" || u.requester == x.sent.sender.nfType) && (u.target == "" || targetIs x [u.target]) && (x.known "occasion of the discovery").contains u.occasion

/-- On the occasions that the notes of the table describe, the requester may use the parameters that they name (`notedUses`). -/
abbrev notesLetParametersBeUsed : Rule (NrfSent "parameters that a note of the table suggests") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP"]
  applies x := x.asksFor [.discover] = true ∧ usesOf x ≠ []
  demands x := ∃ u ∈ usesOf x, ∀ p ∈ u.parameters, hasParam x p = true
  respected := { sent := seeks "SMF" [("dnn", "internet"), ("snssais", "[{'sst':1}]"), ("preferred-tai", "{'plmnId':{'mcc':'123','mnc':'45'},'tac':'0001'}")] [.known "occasion of the discovery" "establishment of a PDU session"] }
  broken := { sent := seeks "SMF" [("dnn", "internet")] [.known "occasion of the discovery" "establishment of a PDU session"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notesLetParametersBeUsed.watch : Watch notesLetParametersBeUsed where read := nrfMessages "parameters that a note of the table suggests"

/-- An SMF may ask for a P-CSCF close to the UPF: `preferred-locality` is then the locality of the UPF. A consumer of an NF that is configured with localities, such as an NSACF, an MRF or an EIF, may ask for the locality of the target that it is configured with, or for its own. -/
abbrev localityMayComeFromTheUpf : Rule (NrfSent "origin of the preferred locality") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := fromRequester x = true ∧ (x.sent.sender.nfType = "SMF" ∧ targetIs x ["PCSCF"] = true ∧ x.known "locality of the UPF" ≠ [] ∨ x.known "configured locality of the target NF" ≠ [] ∨ x.known "own locality" ≠ [])
  demands x := ∃ v ∈ x.asked "preferred-locality", v ∈ x.known "locality of the UPF" ++ x.known "configured locality of the target NF" ++ x.known "own locality"
  respected := { sent := seeks "PCSCF" [("preferred-locality", "dc-123")] [.known "locality of the UPF" "dc-123"] { aConsumer with nfType := "SMF" } }
  broken := { sent := seeks "PCSCF" [] [.known "locality of the UPF" "dc-123"] { aConsumer with nfType := "SMF" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localityMayComeFromTheUpf.watch : Watch localityMayComeFromTheUpf where read := nrfMessages "origin of the preferred locality"

/-- With indirect network sharing, an AMF may look for the H-SMF of the participating operator with one of `sharingParameters`. -/
abbrev sharedSmfMayBeFoundByPlace : Rule (NrfSent "H-SMF found by the place of the UE") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := seeksSharedSmf x = true
  demands x := ∃ p ∈ sharingParameters, hasParam x p = true
  respected := { sent := seeks "SMF" [("serving-scope", "area-9")] [.known "occasion of the discovery" "H-SMF with indirect network sharing", .known "value configured for the participating operator's network" "area-9"] }
  broken := { sent := seeks "SMF" [] [.known "occasion of the discovery" "H-SMF with indirect network sharing"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedSmfMayBeFoundByPlace.watch : Watch sharedSmfMayBeFoundByPlace where read := nrfMessages "H-SMF found by the place of the UE"

/-- Where there are UPFs that inspect packets but cannot register it at the NRF, a consumer that asks for packet inspection uses `preferred-upf-packet-inspection-func` rather than `upf-packet-inspection-func`. -/
abbrev packetInspectionShouldBePreferred : Rule (NrfSent "packet inspection where some UPFs cannot register it") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .should
  actors := ["NF service consumer"]
  applies x := fromRequester x = true ∧ x.known "UPFs that cannot register their packet inspection" = ["true"] ∧ (hasParam x "upf-packet-inspection-func" = true ∨ hasParam x "preferred-upf-packet-inspection-func" = true)
  demands x := hasParam x "preferred-upf-packet-inspection-func" = true ∧ hasParam x "upf-packet-inspection-func" = false
  respected := { sent := seeks "UPF" [("preferred-upf-packet-inspection-func", "DPI")] [.known "UPFs that cannot register their packet inspection" "true"] { aConsumer with nfType := "SMF" } }
  broken := { sent := seeks "UPF" [("upf-packet-inspection-func", "DPI")] [.known "UPFs that cannot register their packet inspection" "true"] { aConsumer with nfType := "SMF" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetInspectionShouldBePreferred.watch : Watch packetInspectionShouldBePreferred where read := nrfMessages "packet inspection where some UPFs cannot register it"

/-- When the NRF found only SMFs that serve the DNN and the slice but not the TAI, an AMF that asked with `preferred-tai` inserts an I-SMF in the PDU session: it says so when it asks the SMF for the session. -/
abbrev intermediateSmfIsInserted : Rule (NrfSent "I-SMF when no SMF serves the TAI") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.isRequest = true ∧ x.sent.sender.nfType = "AMF" ∧ x.known "SMF found for the PDU session" = ["serves the DNN and the slice but not the TAI"]
  demands x := x.known "I-SMF inserted in the PDU session" = ["true"]
  respected := { sent := { sender := aConsumer, request := { method := "POST", path := ["nsmf-pdusession", "v1", "sm-contexts"], query := none, headers := [], body := [] }, facts := [.known "SMF found for the PDU session" "serves the DNN and the slice but not the TAI", .known "I-SMF inserted in the PDU session" "true"] } }
  broken := { sent := { sender := aConsumer, request := { method := "POST", path := ["nsmf-pdusession", "v1", "sm-contexts"], query := none, headers := [], body := [] }, facts := [.known "SMF found for the PDU session" "serves the DNN and the slice but not the TAI", .known "I-SMF inserted in the PDU session" "false"] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediateSmfIsInserted.watch : Watch intermediateSmfIsInserted where read := nrfMessages "I-SMF when no SMF serves the TAI"

/-! ## Body and headers of the request -/

/-- A discovery request has no content. -/
abbrev discoveryRequestHasNoBody : Rule (NrfSent "body of a discovery request") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true
  demands x := x.sent.body = []
  respected := { sent := seeks "UDM" }
  broken := { sent := nrfAsk .discover "{}" (query := some (discoveryQuery "UDM" [])) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryRequestHasNoBody.watch : Watch discoveryRequestHasNoBody where read := nrfMessages "body of a discovery request"

/-- A discovery request may have If-None-Match, with the entity tag of an earlier answer, and Accept-Encoding. -/
abbrev discoveryRequestMayHaveHeaders : Rule (NrfSent "headers of a discovery request") where
  sources := [⟨"29.510", "6.2.3.2.3.1"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP", "NRF"]
  applies x := x.asksFor [.discover] = true
  demands x := x.header "if-none-match" ≠ none ∨ x.header "accept-encoding" ≠ none
  respected := { sent := nrfAsk .discover (query := some (discoveryQuery "UDM" [])) (headers := [("if-none-match", "\"v1\"")]) }
  broken := { sent := seeks "UDM" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discoveryRequestMayHaveHeaders.watch : Watch discoveryRequestMayHaveHeaders where read := nrfMessages "headers of a discovery request"

end FiveG.Nrf
