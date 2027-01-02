import FiveG.Nrf.Node

/-! What consumers and NRFs do around a discovery: the reuse of results, partner PLMNs, NRFs of other PLMNs, SCP domain routing information; and tokens, keys and bootstrapping (29.510 5.3.2, 5.4.2, 5.5). -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## Reuse of results -/

/-- Before it asks the NRF for a discovery, a consumer considers whether it can use the results of an earlier search. -/
abbrev reuseIsConsidered : Rule (NrfDecided .considersReuse) where
  sources := [⟨"29.510", "5.3.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.nfType ≠ ""
  demands x := x.done = true
  respected := { nfType := "AMF", done := true }
  broken := { nfType := "AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reuseIsConsidered.watch : Watch reuseIsConsidered where read := nrfDecided .considersReuse

/-- A consumer uses the earlier result again when the query parameters are the same and the validity period of the result is not over. -/
abbrev sameQueryReusesTheResult : Rule (NrfDecided .reusesResult) where
  sources := [⟨"29.510", "5.3.2.2.1"⟩]
  strength := .should
  actors := ["NF service consumer", "SCP"]
  applies x := x.is .sameQuery = true ∧ x.is .resultValid = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.sameQuery, true), (.resultValid, true)], done := true }
  broken := { nfType := "AMF", told := [(.sameQuery, true), (.resultValid, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameQueryReusesTheResult.watch : Watch sameQueryReusesTheResult where read := nrfDecided .reusesResult

/-- A consumer may use an earlier result, still valid, for a query that adds criteria to the earlier one, or that has others; the policy of the operator may bear on this, since a new discovery could give another result. -/
abbrev otherQueriesMayReuseTheResult : Rule (NrfDecided .reusesResult) where
  sources := [⟨"29.510", "5.3.2.2.1"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP"]
  applies x := x.is .resultValid = true ∧ x.is .policyAllows = true ∧ x.isNot .sameQuery = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.resultValid, true), (.policyAllows, true), (.sameQuery, false)], done := true }
  broken := { nfType := "AMF", told := [(.resultValid, true), (.policyAllows, true), (.sameQuery, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherQueriesMayReuseTheResult.watch : Watch otherQueriesMayReuseTheResult where read := nrfDecided .reusesResult

/-- `about`: the earlier result, when the consumer answers the new query with it instead of asking the NRF again. A consumer that uses the result of an earlier query for one with more criteria applies the added criteria itself, because the result may have profiles that do not satisfy them. -/
abbrev reusedResultIsFiltered : Rule (NrfDecided .filtersItself) where
  sources := [⟨"29.510", "5.3.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.about = "reused result" ∧ x.is .extendsQuery = true ∧ x.is .extraCriteria = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "reused result", told := [(.extendsQuery, true), (.extraCriteria, true)], done := true }
  broken := { nfType := "AMF", about := "reused result", told := [(.extendsQuery, true), (.extraCriteria, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reusedResultIsFiltered.watch : Watch reusedResultIsFiltered where read := nrfDecided .filtersItself

/-- An SCP that received complete profiles from the NRF may use them for the service requests of NFs with other data of the requester, such as another NF type, domain or S-NSSAI. -/
abbrev cachedCompleteProfilesMayServe : Rule (NrfDecided .servesOtherRequesters) where
  sources := [⟨"29.510", "5.3.2.2.1"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .completeProfilesCached = true ∧ x.is .requesterAuthorized = true
  demands x := x.done = true
  respected := { kind := .scp, nfType := "SCP", told := [(.completeProfilesCached, true), (.requesterAuthorized, true)], done := true }
  broken := { kind := .scp, nfType := "SCP", told := [(.completeProfilesCached, true), (.requesterAuthorized, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cachedCompleteProfilesMayServe.watch : Watch cachedCompleteProfilesMayServe where read := nrfDecided .servesOtherRequesters

/-- `about`: the service request of an NF with other data of the requester than the query had, such as its NF type or its domain, when the SCP serves it with the cached profiles. An SCP that serves such a request with complete profiles that it cached checks their authorization attributes to be sure that the requesting NF may have access to the service. -/
abbrev cachedAuthorizationIsChecked : Rule (NrfDecided .checksCachedAuthorization) where
  sources := [⟨"29.510", "5.3.2.2.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.about = "request of another requester, served with the cached profiles" ∧ x.is .completeProfilesCached = true
  demands x := x.done = true
  respected := { kind := .scp, nfType := "SCP", about := "request of another requester, served with the cached profiles", told := [(.completeProfilesCached, true)], done := true }
  broken := { kind := .scp, nfType := "SCP", about := "request of another requester, served with the cached profiles", told := [(.completeProfilesCached, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cachedAuthorizationIsChecked.watch : Watch cachedAuthorizationIsChecked where read := nrfDecided .checksCachedAuthorization

/-- An SCP does not serve, with the complete profiles that it cached, a request of an NF to which their authorization attributes refuse the service. -/
abbrev unauthorizedRequesterIsNotServed : Rule (NrfDecided .servesOtherRequesters) where
  sources := [⟨"29.510", "5.3.2.2.1"⟩]
  strength := .must
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .completeProfilesCached = true ∧ x.isNot .requesterAuthorized = true
  demands x := x.done = false
  respected := { kind := .scp, nfType := "SCP", told := [(.completeProfilesCached, true), (.requesterAuthorized, false)], done := false }
  broken := { kind := .scp, nfType := "SCP", told := [(.completeProfilesCached, true), (.requesterAuthorized, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unauthorizedRequesterIsNotServed.watch : Watch unauthorizedRequesterIsNotServed where read := nrfDecided .servesOtherRequesters

/-- A consumer does not send a discovery request while another one with the same query parameters is under way. -/
abbrev sameQueryIsNotSentTwice : Rule (NrfDecided .sendsDiscovery) where
  sources := [⟨"29.510", "5.3.2.2.1"⟩]
  strength := .should
  actors := ["NF service consumer", "SCP"]
  applies x := x.is .sameRequestPending = true
  demands x := x.done = false
  respected := { nfType := "AMF", told := [(.sameRequestPending, true)], done := false }
  broken := { nfType := "AMF", told := [(.sameRequestPending, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameQueryIsNotSentTwice.watch : Watch sameQueryIsNotSentTwice where read := nrfDecided .sendsDiscovery

/-! ## What the NRF does with a query -/

/-- The NRF ignores the parameters of a discovery request, or of a token request, that it does not support. -/
abbrev unsupportedParametersAreIgnored : Rule (NrfDecided .usesParameter) where
  sources := [⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["discovery", "token request"] ∧ x.isNot .parameterSupported = true
  demands x := x.done = false
  respected := { nfType := "NRF", about := "discovery", told := [(.parameterSupported, false)], done := false }
  broken := { nfType := "NRF", about := "discovery", told := [(.parameterSupported, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unsupportedParametersAreIgnored.watch : Watch unsupportedParametersAreIgnored where read := nrfDecided .usesParameter

/-- When the NRF does not support a parameter of a discovery request or of a token request, it goes on with the other ones. -/
abbrev otherParametersAreProcessed : Rule (NrfDecided .processesTheRest) where
  sources := [⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["discovery", "token request"] ∧ x.isNot .parameterSupported = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "discovery", told := [(.parameterSupported, false)], done := true }
  broken := { nfType := "NRF", about := "discovery", told := [(.parameterSupported, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherParametersAreProcessed.watch : Watch otherParametersAreProcessed where read := nrfDecided .processesTheRest

/-- A consumer may use the indication of ignored query parameters to see whether all the NF instances found can be used, that is, whether no parameter that matters to its service logic was ignored. -/
abbrev ignoredParametersMayBeWeighed : Rule (NrfDecided .judgesTheResult) where
  sources := [⟨"29.510", "5.3.2.2.2"⟩]
  strength := .may
  actors := ["NF service consumer", "SCP"]
  applies x := x.nfType ≠ ""
  demands x := x.done = true
  respected := { nfType := "AMF", done := true }
  broken := { nfType := "AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ignoredParametersMayBeWeighed.watch : Watch ignoredParametersMayBeWeighed where read := nrfDecided .judgesTheResult

/-- When the entry of a BSF that matches the query has `serviceScenarioInd`, the NRF leaves out of the profile the entries with another value of it. -/
abbrev bsfEntriesAreOfTheScenario : Rule (NrfDecided .givesBsfEntry) where
  sources := [⟨"29.510", "5.3.2.2.2"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .otherScenario = true
  demands x := x.done = false
  respected := { nfType := "NRF", told := [(.otherScenario, true)], done := false }
  broken := { nfType := "NRF", told := [(.otherScenario, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bsfEntriesAreOfTheScenario.watch : Watch bsfEntriesAreOfTheScenario where read := nrfDecided .givesBsfEntry

/-- To discover an AUSF, a UDM or an SMF of a partner PLMN, the NRF that is asked, and that of the home PLMN, support the routing by subscription to a target core network. -/
abbrev partnerRoutingIsSupported : Rule (NrfDecided .supportsPartnerRouting) where
  sources := [⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["AUSF", "UDM", "SMF"]
  demands x := x.done = true
  respected := { nfType := "NRF", about := "AUSF", done := true }
  broken := { nfType := "NRF", about := "AUSF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partnerRoutingIsSupported.watch : Watch partnerRoutingIsSupported where read := nrfDecided .supportsPartnerRouting

/-- The NRF may be configured with the routing indicators and the SUPI ranges that the AUSFs and UDMs of a partner PLMN serve. -/
abbrev partnerRangesMayBeConfigured : Rule (NrfDecided .hasPartnerConfiguration) where
  sources := [⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.3.2.2.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["routing indicators", "SUPI ranges"]
  demands x := x.done = true
  respected := { nfType := "NRF", about := "routing indicators", done := true }
  broken := { nfType := "NRF", about := "routing indicators", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partnerRangesMayBeConfigured.watch : Watch partnerRangesMayBeConfigured where read := nrfDecided .hasPartnerConfiguration

/-- For the discovery of an AUSF or a UDM with a routing indicator or a SUPI of a configured range, or of an SMF with a DNN whose operator identifier is that of another PLMN, the NRF may ask an NRF of the target PLMN. -/
abbrev partnerNrfMayBeAsked : Rule (NrfDecided .asksPartnerNrf) where
  sources := [⟨"29.510", "5.3.2.2.2"⟩, ⟨"29.510", "5.3.2.2.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["AUSF", "UDM", "SMF"] ∧ x.is .rangeOfPartner = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "AUSF", told := [(.rangeOfPartner, true)], done := true }
  broken := { nfType := "NRF", about := "AUSF", told := [(.rangeOfPartner, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partnerNrfMayBeAsked.watch : Watch partnerNrfMayBeAsked where read := nrfDecided .asksPartnerNrf

/-- By the policy of its operator, the NRF of the home PLMN may leave out of the profiles data that do not directly matter for the discovery request, such as a part of the SUPI ranges or the list of TAIs. -/
abbrev homeNrfMaySimplifyTheResult : Rule (NrfDecided .simplifiesResult) where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .targetInOtherNetwork = true ∧ x.is .oftenNotNeeded = true ∧ x.is .policyAllows = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.targetInOtherNetwork, true), (.oftenNotNeeded, true), (.policyAllows, true)], done := true }
  broken := { nfType := "NRF", told := [(.targetInOtherNetwork, true), (.oftenNotNeeded, true), (.policyAllows, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeNrfMaySimplifyTheResult.watch : Watch homeNrfMaySimplifyTheResult where read := nrfDecided .simplifiesResult

/-! ## NRFs of other PLMNs -/

/-- An NRF whose TLS protection towards the SEPP relies on telescopic FQDNs is configured with a telescopic FQDN of the NRF of the other PLMN. -/
abbrev telescopicNameIsConfigured : Rule (NrfDecided .isConfiguredWith) where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about = "telescopic FQDN of the home NRF" ∧ x.is .telescopicFqdnUsed = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "telescopic FQDN of the home NRF", told := [(.telescopicFqdnUsed, true)], done := true }
  broken := { nfType := "NRF", about := "telescopic FQDN of the home NRF", told := [(.telescopicFqdnUsed, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def telescopicNameIsConfigured.watch : Watch telescopicNameIsConfigured where read := nrfDecided .isConfiguredWith

/-- An NRF whose TLS protection towards the SEPP relies on 3gpp-Sbi-Target-apiRoot is configured with the FQDN of the SEPP, if it reaches it without an SCP. -/
abbrev seppNameIsConfigured : Rule (NrfDecided .isConfiguredWith) where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about = "FQDN of the SEPP" ∧ x.is .targetApiRootUsed = true ∧ x.isNot .scpBeforeSepp = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "FQDN of the SEPP", told := [(.targetApiRootUsed, true), (.scpBeforeSepp, false)], done := true }
  broken := { nfType := "NRF", about := "FQDN of the SEPP", told := [(.targetApiRootUsed, true), (.scpBeforeSepp, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def seppNameIsConfigured.watch : Watch seppNameIsConfigured where read := nrfDecided .isConfiguredWith

/-- An NRF whose TLS protection towards the SEPP relies on 3gpp-Sbi-Target-apiRoot, and that reaches it through an SCP, is configured with the FQDN of this SCP. -/
abbrev scpNameIsConfigured : Rule (NrfDecided .isConfiguredWith) where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about = "FQDN of the SCP" ∧ x.is .targetApiRootUsed = true ∧ x.is .scpBeforeSepp = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "FQDN of the SCP", told := [(.targetApiRootUsed, true), (.scpBeforeSepp, true)], done := true }
  broken := { nfType := "NRF", about := "FQDN of the SCP", told := [(.targetApiRootUsed, true), (.scpBeforeSepp, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpNameIsConfigured.watch : Watch scpNameIsConfigured where read := nrfDecided .isConfiguredWith

/-- When the consumer asks for it, the NRF of the local PLMN determines the target PLMN, as TS 23.540 says, and the URI of the discovery service of the NRF there. -/
abbrev localNrfResolvesTheTarget : Rule (NrfDecided .resolvesTarget) where
  sources := [⟨"29.510", "5.3.2.2.6"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["identity of the target PLMN", "URI of the discovery service there"] ∧ x.is .targetNetworkUnknown = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "identity of the target PLMN", told := [(.targetNetworkUnknown, true)], done := true }
  broken := { nfType := "NRF", about := "identity of the target PLMN", told := [(.targetNetworkUnknown, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localNrfResolvesTheTarget.watch : Watch localNrfResolvesTheTarget where read := nrfDecided .resolvesTarget

/-- What a discovery result says of indirect communication with selection in the target domain is applied to the NF type of the request only, unless the result says that it is for all NF types. -/
abbrev selectionInfoIsForOneType : Rule (NrfDecided .appliesSelectionInfo) where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.about = "other NF type" ∧ x.isNot .infoForAllTypes = true
  demands x := x.done = false
  respected := { nfType := "AMF", about := "other NF type", told := [(.infoForAllTypes, false)], done := false }
  broken := { nfType := "AMF", about := "other NF type", told := [(.infoForAllTypes, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionInfoIsForOneType.watch : Watch selectionInfoIsForOneType where read := nrfDecided .appliesSelectionInfo

/-- What a discovery result says of indirect communication with selection in the target domain holds for the NF type of the request and, if it says so, for all the others. -/
abbrev selectionInfoIsApplied : Rule (NrfDecided .appliesSelectionInfo) where
  sources := [⟨"29.510", "5.3.2.2.3"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := (x.about = "requested NF type" ∨ x.about = "other NF type" ∧ x.is .infoForAllTypes = true)
  demands x := x.done = true
  respected := { kind := .scp, nfType := "SCP", about := "other NF type", told := [(.infoForAllTypes, true)], done := true }
  broken := { kind := .scp, nfType := "SCP", about := "other NF type", told := [(.infoForAllTypes, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectionInfoIsApplied.watch : Watch selectionInfoIsApplied where read := nrfDecided .appliesSelectionInfo

/-! ## SCP domain routing information -/

/-- An NRF that gives SCP domain routing information for the whole network, where SCPs are registered in several NRFs, gets the local information of the other NRFs and aggregates it. -/
abbrev routingInformationIsAggregated : Rule (NrfDecided .joinsLocalRouting) where
  sources := [⟨"29.510", "5.3.2.3"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .scpsInSeveralNrfs = true ∧ x.is .forTheWholeNetwork = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.scpsInSeveralNrfs, true), (.forTheWholeNetwork, true)], done := true }
  broken := { nfType := "NRF", told := [(.scpsInSeveralNrfs, true), (.forTheWholeNetwork, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingInformationIsAggregated.watch : Watch routingInformationIsAggregated where read := nrfDecided .joinsLocalRouting

/-- The NRF notifies each subscriber of the changes of the SCP domain routing information to which it subscribed: that of the network, or that of the SCPs registered in this NRF. -/
abbrev routingChangesAreNotified : Rule (NrfDecided .notifiesRouting) where
  sources := [⟨"29.510", "5.3.2.4"⟩, ⟨"29.510", "5.3.2.5"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["routing information of the network", "local routing information"] ∧ x.is .routingInfoChanged = true ∧ x.isNot .subscriptionExpired = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "routing information of the network", told := [(.routingInfoChanged, true), (.subscriptionExpired, false)], done := true }
  broken := { nfType := "NRF", about := "routing information of the network", told := [(.routingInfoChanged, true), (.subscriptionExpired, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routingChangesAreNotified.watch : Watch routingChangesAreNotified where read := nrfDecided .notifiesRouting

/-! ## Tokens and keys -/

/-- In a PLMN with protection at the transport layer, the consumer uses TLS for the mutual authentication with the NRF, to ask for a token. -/
abbrev tlsAuthenticatesTheTokenRequest : Rule (NrfDecided .authenticatesBy) where
  sources := [⟨"29.510", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.about = "TLS" ∧ x.is .transportProtection = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "TLS", told := [(.transportProtection, true)], done := true }
  broken := { nfType := "AMF", about := "TLS", told := [(.transportProtection, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tlsAuthenticatesTheTokenRequest.watch : Watch tlsAuthenticatesTheTokenRequest where read := nrfDecided .authenticatesBy

/-- In a PLMN without protection at the transport layer, the consumer uses NDS or physical security for the mutual authentication with the NRF, to ask for a token. -/
abbrev ndsAuthenticatesTheTokenRequest : Rule (NrfDecided .authenticatesBy) where
  sources := [⟨"29.510", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.about = "NDS or physical security" ∧ x.isNot .transportProtection = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "NDS or physical security", told := [(.transportProtection, false)], done := true }
  broken := { nfType := "AMF", about := "NDS or physical security", told := [(.transportProtection, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ndsAuthenticatesTheTokenRequest.watch : Watch ndsAuthenticatesTheTokenRequest where read := nrfDecided .authenticatesBy

/-- The NRF may verify that what a token request, a subscription or a discovery request says of the consumer, such as its NF type, matches its public key certificate. -/
abbrev certificateMayBeCompared : Rule (NrfDecided .comparesCertificate) where
  sources := [⟨"29.510", "5.4.2.2.1"⟩, ⟨"29.510", "5.2.2.5.2"⟩, ⟨"29.510", "5.3.2.2.2"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about ∈ ["token request", "subscription", "discovery"]
  demands x := x.done = true
  respected := { nfType := "NRF", about := "token request", done := true }
  broken := { nfType := "NRF", about := "token request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def certificateMayBeCompared.watch : Watch certificateMayBeCompared where read := nrfDecided .comparesCertificate

/-- When the token request matches the certificate of the consumer, the NRF goes on with the other checks of the authorization. -/
abbrev otherChecksFollow : Rule (NrfDecided .makesOtherChecks) where
  sources := [⟨"29.510", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .certificateChecked = true ∧ x.is .certificateMatches = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.certificateChecked, true), (.certificateMatches, true)], done := true }
  broken := { nfType := "NRF", told := [(.certificateChecked, true), (.certificateMatches, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherChecksFollow.watch : Watch otherChecksFollow where read := nrfDecided .makesOtherChecks

/-- When the token request does not match the certificate of the consumer, the NRF makes no other check: it refuses the request at once. -/
abbrev mismatchEndsTheChecks : Rule (NrfDecided .makesOtherChecks) where
  sources := [⟨"29.510", "5.4.2.2.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .certificateChecked = true ∧ x.isNot .certificateMatches = true
  demands x := x.done = false
  respected := { nfType := "NRF", told := [(.certificateChecked, true), (.certificateMatches, false)], done := false }
  broken := { nfType := "NRF", told := [(.certificateChecked, true), (.certificateMatches, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mismatchEndsTheChecks.watch : Watch mismatchEndsTheChecks where read := nrfDecided .makesOtherChecks

/-- Beside the token endpoint, an NRF may offer the endpoint to retrieve the key that validates the signature of a token. -/
abbrev keyRetrievalMayBeOffered : Rule (NrfDecided .offersKeyRetrieval) where
  sources := [⟨"29.510", "5.4.1"⟩, ⟨"29.510", "6.3.7"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true
  demands x := x.done = true
  respected := { nfType := "NRF", done := true }
  broken := { nfType := "NRF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keyRetrievalMayBeOffered.watch : Watch keyRetrievalMayBeOffered where read := nrfDecided .offersKeyRetrieval

/-! ## Bootstrapping -/

/-- An NRF that needs services of an NRF of another PLMN, and has no configured information on their versions, uses the bootstrapping service of that NRF. -/
abbrev unknownVersionsAreBootstrapped : Rule (NrfDecided .bootstraps) where
  sources := [⟨"29.510", "5.5.1"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.about = "another PLMN" ∧ x.is .servicesOfOtherPlmnNeeded = true ∧ x.isNot .versionConfigured = true
  demands x := x.done = true
  respected := { nfType := "NRF", about := "another PLMN", told := [(.servicesOfOtherPlmnNeeded, true), (.versionConfigured, false)], done := true }
  broken := { nfType := "NRF", about := "another PLMN", told := [(.servicesOfOtherPlmnNeeded, true), (.versionConfigured, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownVersionsAreBootstrapped.watch : Watch unknownVersionsAreBootstrapped where read := nrfDecided .bootstraps

/-- The bootstrapping service may be used within a PLMN too, so that the versions of the services of the NRF need not be configured in the NFs. -/
abbrev bootstrappingMayServeInThePlmn : Rule (NrfDecided .bootstraps) where
  sources := [⟨"29.510", "5.5.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NRF", "SCP"]
  applies x := x.about = "the same PLMN" ∧ x.nfType ≠ ""
  demands x := x.done = true
  respected := { nfType := "AMF", about := "the same PLMN", done := true }
  broken := { nfType := "AMF", about := "the same PLMN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bootstrappingMayServeInThePlmn.watch : Watch bootstrappingMayServeInThePlmn where read := nrfDecided .bootstraps

end FiveG.Nrf
