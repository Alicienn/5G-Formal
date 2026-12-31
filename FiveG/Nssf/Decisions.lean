import FiveG.Nssf.Node

/-! What the nodes around the NSSF do beside their messages: which operation serves what, how an NSSF is found, where subscriptions go in roaming, and what is made of an attribute or of its absence (29.531 5 and 6.1.6, 6.2.6). -/
namespace FiveG.Nssf
open FiveG.Sbi

/-! ## Services and operations -/

/-- An NSSF supports both services, Nnssf_NSSelection and Nnssf_NSSAIAvailability. -/
abbrev nssfOffersItsServices : Rule (NssfDecided .offersService) where
  sources := [⟨"29.531", "5.1"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ x.about ∈ ["Nnssf_NSSelection", "Nnssf_NSSAIAvailability"]
  demands x := x.done = true
  respected := { nfType := "NSSF", about := "Nnssf_NSSelection", done := true }
  broken := { nfType := "NSSF", about := "Nnssf_NSSAIAvailability", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssfOffersItsServices.watch : Watch nssfOffersItsServices where read := nssfDecided .offersService

/-- What the operations of the NSSF services are for, as `usesOperation` names it, and which NF does it. `nfType` is empty for any consumer. `roaming`: it is only for roaming, or for Indirect Network Sharing. The operation is the word before the colon.
From: 29.531 5.2.2.2.1, 29.531 5.3.2 -/
structure OperationPurpose where
  purpose : String
  nfType : String := ""
  roaming : Bool := false
deriving DecidableEq

def operationPurposes : List OperationPurpose := [
  ⟨"Get: slice selection information", "AMF", false⟩, ⟨"Get: NRF of the slice instance of a PDU session", "AMF", false⟩, ⟨"Get: slice mapping", "AMF", false⟩, ⟨"Get: NRF of the home PLMN for a PDU session", "NSSF", true⟩,
  ⟨"Get: slice mapping for a PDN connection", "SMF", true⟩, ⟨"Get: identities of slice instances", "NWDAF", false⟩, ⟨"Update: slices supported in each tracking area", "", false⟩, ⟨"Subscribe: notification of events", "", false⟩,
  ⟨"Unsubscribe: end of the notifications", "", false⟩, ⟨"Notify: change of the slices available or restricted", "NSSF", false⟩, ⟨"Notify: replacement of slices and slice instances", "NSSF", false⟩, ⟨"Notify: change of a validity time", "NSSF", false⟩,
  ⟨"Delete: availability information", "", false⟩, ⟨"Options: communication options", "", false⟩]
/-- The row is for this node, in its circumstances. -/
def servesHere (x : NssfDecided .usesOperation) : Bool := operationPurposes.any fun r => r.purpose == x.about && (r.nfType == "" || r.nfType == x.nfType) && (!r.roaming || x.is .roaming || x.is .indirectSharing)

/-- For each purpose of the operations of the NSSF services, the node uses the operation that is for it (`operationPurposes`). Get: an AMF for slice selection information, for the NRF of the slice instance of a PDU session and for a mapping of S-NSSAIs; the NSSF of the serving PLMN, in roaming or with Indirect Network Sharing, for the NRF of the home PLMN for a PDU session; an SMF combined with a PGW-C, in roaming, for the mapping in the establishment of a PDN connection; an NWDAF for the identities of slice instances. A consumer: Update for the slices that it supports in each tracking area, Subscribe and Unsubscribe for the notifications, Delete for its availability information, Options for the communication options. The NSSF: Notify for the changes of slices, their replacement and their validity time. -/
abbrev operationsServeTheirPurpose : Rule (NssfDecided .usesOperation) where
  sources := [⟨"29.531", "5.2.1"⟩, ⟨"29.531", "5.2.2.2.1"⟩, ⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.6"⟩, ⟨"29.531", "5.3.1"⟩, ⟨"29.531", "5.3.2.2.1"⟩, ⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "5.3.2.4.1"⟩,
    ⟨"29.531", "5.3.2.5.1"⟩, ⟨"29.531", "5.3.2.6.1"⟩, ⟨"29.531", "5.3.2.7.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.kind = .nf ∧ servesHere x = true ∧ x.is .needsIt = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "Get: slice mapping", told := [(.needsIt, true)], done := true }
  broken := { nfType := "AMF", about := "Delete: availability information", told := [(.needsIt, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def operationsServeTheirPurpose.watch : Watch operationsServeTheirPurpose where read := nssfDecided .usesOperation

/-- A consumer such as an AMF may use the Update operation also to give the NSSF the NSAGs that belong to the S-NSSAIs that it supports in each tracking area, and to get the NSAGs that are available there. -/
abbrev updateMayCarryGroups : Rule (NssfDecided .usesOperation) where
  sources := [⟨"29.531", "5.3.1"⟩, ⟨"29.531", "5.3.2.2.1"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.byNssf = false ∧ x.about = "Update: NSAGs in each tracking area"
  demands x := x.done = true
  respected := { nfType := "AMF", about := "Update: NSAGs in each tracking area", done := true }
  broken := { nfType := "AMF", about := "Update: NSAGs in each tracking area", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updateMayCarryGroups.watch : Watch updateMayCarryGroups where read := nssfDecided .usesOperation

/-- The procedures in which slice information is retrieved, as `usesGetDuring` names them. The list is not complete, as a note says. -/
def getProcedures : List String := ["registration", "registration with AMF reallocation", "handover from EPS over N26", "mobility registration from EPS", "Xn handover with change of PLMN", "N2 handover with change of PLMN", "UE configuration update",
  "selection of an SMF without roaming or with local breakout", "selection of an SMF for home routed roaming", "establishment of a PDN connection", "slice load analytics of an NWDAF"]

/-- A node that needs slice information in one of the procedures of the list (`getProcedures`) retrieves it with the Get operation: registration, also with AMF reallocation; handover and mobility registration from EPS to 5GS; Xn and N2 handover with change of PLMN; UE configuration update; selection of an SMF, without roaming, with local breakout or home routed; establishment of a PDN connection; slice load analytics of an NWDAF. -/
abbrev getIsUsedInItsProcedures : Rule (NssfDecided .usesGetDuring) where
  sources := [⟨"29.531", "5.2.2.2.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.about ∈ getProcedures ∧ x.is .needsIt = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "registration", told := [(.needsIt, true)], done := true }
  broken := { nfType := "NWDAF", about := "slice load analytics of an NWDAF", told := [(.needsIt, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def getIsUsedInItsProcedures.watch : Watch getIsUsedInItsProcedures where read := nssfDecided .usesGetDuring

/-- The ways to find an NSSF, as `findsNssf` names them. The last two are for the NSSF of the visited PLMN. -/
def nssfDiscoveries : List String := ["same PLMN, by local configuration", "same PLMN, by discovery at the NRF", "home PLMN, by local configuration", "home PLMN, by a self-constructed FQDN"]

/-- A consumer may find the NSSF of its PLMN by local configuration or by discovery at the NRF. The NSSF of a visited PLMN may find the one of the home PLMN by local configuration or with an FQDN that it constructs itself. -/
abbrev nssfMayBeFoundInTwoWays : Rule (NssfDecided .findsNssf) where
  sources := [⟨"29.531", "5.2.1"⟩]
  strength := .may
  actors := ["NF service consumer", "NSSF"]
  applies x := x.kind = .nf ∧ (x.about ∈ nssfDiscoveries.take 2 ∨ x.byNssf = true ∧ x.about ∈ nssfDiscoveries.drop 2)
  demands x := x.done = true
  respected := { nfType := "NSSF", about := "home PLMN, by a self-constructed FQDN", done := true }
  broken := { nfType := "AMF", about := "same PLMN, by discovery at the NRF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nssfMayBeFoundInTwoWays.watch : Watch nssfMayBeFoundInTwoWays where read := nssfDecided .findsNssf

/-! ## Roaming -/

/-- In roaming, an AMF that subscribes to the replacement of slices or of slice instances does so at the NSSF of the serving PLMN, and this NSSF, to which an AMF has subscribed, subscribes in turn at the NSSF of the home PLMN. -/
abbrev replacementIsSubscribedStepByStep : Rule (NssfDecided .subscribesAt) where
  sources := [⟨"29.531", "5.3.1"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.kind = .nf ∧ x.is .roaming = true ∧ (x.nfType = "AMF" ∧ x.about = "NSSF of the serving PLMN" ∧ x.is .needsIt = true ∨ x.byNssf = true ∧ x.about = "NSSF of the home PLMN" ∧ x.is .subscribedToIt = true)
  demands x := x.done = true
  respected := { nfType := "AMF", about := "NSSF of the serving PLMN", told := [(.roaming, true), (.needsIt, true)], done := true }
  broken := { nfType := "NSSF", about := "NSSF of the home PLMN", told := [(.roaming, true), (.subscribedToIt, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacementIsSubscribedStepByStep.watch : Watch replacementIsSubscribedStepByStep where read := nssfDecided .subscribesAt

/-- In roaming, an AMF does not subscribe to the replacement of slices or of slice instances at the NSSF of the home PLMN itself. -/
abbrev amfDoesNotSubscribeAtHome : Rule (NssfDecided .subscribesAt) where
  sources := [⟨"29.531", "5.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.nfType = "AMF" ∧ x.is .roaming = true ∧ x.about = "NSSF of the home PLMN"
  demands x := x.done = false
  respected := { nfType := "AMF", about := "NSSF of the home PLMN", told := [(.roaming, true)], done := false }
  broken := { nfType := "AMF", about := "NSSF of the home PLMN", told := [(.roaming, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfDoesNotSubscribeAtHome.watch : Watch amfDoesNotSubscribeAtHome where read := nssfDecided .subscribesAt

/-- When the NSSF of the home PLMN has notified the replacement of a slice or of a slice instance to the NSSF of the serving PLMN, this one notifies it to the AMF that subscribed. -/
abbrev homeEventsArePassedOn : Rule (NssfDecided .notifies) where
  sources := [⟨"29.531", "5.3.1"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ x.about ∈ ["SNSSAI_REPLACEMENT_REPORT", "NSI_UNAVAILABILITY_REPORT"] ∧ x.is .homeNssfNotified = true ∧ x.is .subscribedToIt = true ∧ x.is .subscriptionExpired = false
  demands x := x.done = true
  respected := { nfType := "NSSF", about := "NSI_UNAVAILABILITY_REPORT", told := [(.homeNssfNotified, true), (.subscribedToIt, true)], done := true }
  broken := { nfType := "NSSF", about := "SNSSAI_REPLACEMENT_REPORT", told := [(.homeNssfNotified, true), (.subscribedToIt, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homeEventsArePassedOn.watch : Watch homeEventsArePassedOn where read := nssfDecided .notifies

/-! ## How the NSSF finds its answer -/

/-- An NSSF that does not know the target AMF set by other means, such as the updates of availability information by the AMFs, may query the NRF for it. -/
abbrev nrfMayBeAskedForTheAmfSet : Rule (NssfDecided .queriesNrf) where
  sources := [⟨"29.531", "5.2.2.2.2"⟩]
  strength := .may
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ x.is .amfSetUnknown = true
  demands x := x.done = true
  respected := { nfType := "NSSF", told := [(.amfSetUnknown, true)], done := true }
  broken := { nfType := "NSSF", told := [(.amfSetUnknown, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nrfMayBeAskedForTheAmfSet.watch : Watch nrfMayBeAskedForTheAmfSet where read := nssfDecided .queriesNrf

/-- An NSSF that knows the target AMF set by other means does not query the NRF for it. -/
abbrev knownAmfSetIsNotAskedFor : Rule (NssfDecided .queriesNrf) where
  sources := [⟨"29.531", "5.2.2.2.2"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ x.isNot .amfSetUnknown = true
  demands x := x.done = false
  respected := { nfType := "NSSF", told := [(.amfSetUnknown, false)], done := false }
  broken := { nfType := "NSSF", told := [(.amfSetUnknown, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def knownAmfSetIsNotAskedFor.watch : Watch knownAmfSetIsNotAskedFor where read := nssfDecided .queriesNrf

/-- An NSSF may use the load of slice instances that an NWDAF provides to leave overloaded slices out of the Allowed NSSAI and out of the Configured NSSAI. -/
abbrev overloadedSlicesMayBeExcluded : Rule (NssfDecided .excludesOverloaded) where
  sources := [⟨"29.531", "6.1.6.2.2"⟩]
  strength := .may
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ x.is .overloaded = true ∧ x.about ∈ ["allowedNssaiList", "configuredNssai"]
  demands x := x.done = true
  respected := { nfType := "NSSF", about := "allowedNssaiList", told := [(.overloaded, true)], done := true }
  broken := { nfType := "NSSF", about := "configuredNssai", told := [(.overloaded, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overloadedSlicesMayBeExcluded.watch : Watch overloadedSlicesMayBeExcluded where read := nssfDecided .excludesOverloaded

/-- A slice that the NSSF excludes because it is overloaded may be put in the S-NSSAIs rejected in the PLMN or in the tracking area. -/
abbrev overloadedSlicesMayBeRejected : Rule (NssfDecided .listsOverloaded) where
  sources := [⟨"29.531", "6.1.6.2.2"⟩]
  strength := .may
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ x.is .overloaded = true ∧ x.about ∈ ["rejectedNssaiInPlmn", "rejectedNssaiInTa"]
  demands x := x.done = true
  respected := { nfType := "NSSF", about := "rejectedNssaiInTa", told := [(.overloaded, true)], done := true }
  broken := { nfType := "NSSF", about := "rejectedNssaiInPlmn", told := [(.overloaded, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def overloadedSlicesMayBeRejected.watch : Watch overloadedSlicesMayBeRejected where read := nssfDecided .listsOverloaded

/-- If the request says that the UE does not support NSSRG and that the UDM asks to give all the subscribed S-NSSAIs to such UEs, the NSSF does not restrict the Configured NSSAI that it gives by the NSSRGs. -/
abbrev configuredSlicesIgnoreTheGroups : Rule (NssfDecided .restrictsConfigured) where
  sources := [⟨"29.531", "5.2.2.2.2"⟩, ⟨"29.531", "5.2.2.2.4"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ x.isNot .ueSupportsNssrg = true ∧ x.is .allSlicesAsked = true
  demands x := x.done = false
  respected := { nfType := "NSSF", told := [(.ueSupportsNssrg, false), (.allSlicesAsked, true)], done := false }
  broken := { nfType := "NSSF", told := [(.ueSupportsNssrg, false), (.allSlicesAsked, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configuredSlicesIgnoreTheGroups.watch : Watch configuredSlicesIgnoreTheGroups where read := nssfDecided .restrictsConfigured

/-! ## What the attributes are for -/

/-- The attributes that tell a consumer what to use, as `usesAttribute` names them. `nrfAmfSet`: the NRF from which it gets the candidate AMFs of the target set. `nrfId`: the NRF at which it selects the NFs and services in the slice instance. `targetAmfSet` and `targetAmfServiceSet`: with the PLMN and the AMF region, what it looks for at the NRF. `nrfAmfSetAccessTokenUri`: where it asks for a token for the services of the NRF, if they require OAuth 2.0. -/
def attributeUses : List String := ["nrfAmfSet", "nrfId", "targetAmfSet", "targetAmfServiceSet", "nrfAmfSetAccessTokenUri"]

/-- A consumer uses the attributes of the slice information for what they are given (`attributeUses`): `nrfAmfSet` to find the candidate AMFs of the target AMF set; `nrfId` to select NFs and services in the slice instance; the target AMF set, with its PLMN and AMF region, and the target AMF service set for a discovery at the NRF; `nrfAmfSetAccessTokenUri` to ask for an access token, if the NRF requires OAuth 2.0. -/
abbrev attributesAreUsedForTheirPurpose : Rule (NssfDecided .usesAttribute) where
  sources := [⟨"29.531", "5.2.2.2.1"⟩, ⟨"29.531", "5.2.2.2.3"⟩, ⟨"29.531", "6.1.6.2.2"⟩, ⟨"29.531", "6.1.6.2.7"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.about ∈ attributeUses ∧ x.is .needsIt = true ∧ (x.about = "nrfAmfSetAccessTokenUri" → x.is .oauthRequired = true)
  demands x := x.done = true
  respected := { nfType := "AMF", about := "nrfId", told := [(.needsIt, true)], done := true }
  broken := { nfType := "AMF", about := "nrfAmfSetAccessTokenUri", told := [(.needsIt, true), (.oauthRequired, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesAreUsedForTheirPurpose.watch : Watch attributesAreUsedForTheirPurpose where read := nssfDecided .usesAttribute

/-- The attributes whose absence means something, as `readsAbsence` names them, for a consumer. `nrfOauth2Required`: the NRF said nothing on its use of OAuth 2.0. `expiry`: the subscription is valid without end. `restrictedSnssaiList`: the S-NSSAIs of the tracking area are restricted for no PLMN. `roamingRestriction`: the restriction is for the PLMNs that are listed. -/
def absentForConsumers : List String := ["nrfOauth2Required", "expiry", "restrictedSnssaiList", "roamingRestriction"]
/-- The same for the NSSF. `defaultConfiguredSnssaiInd`: no Configured NSSAI is required. `nsagSupported`: the UE does not support NSAG. `allAmfSetTaiInd`: the subscription is for the tracking areas that are listed. -/
def absentForNssf : List String := ["defaultConfiguredSnssaiInd", "nsagSupported", "allAmfSetTaiInd"]
/-- For both: an NSAG information without `taiList` and `taiRangeList` is valid in the whole PLMN. -/
def absentMeanings (byNssf : Bool) : List String := "taiList and taiRangeList of an NSAG" :: if byNssf then absentForNssf else absentForConsumers

/-- The receiver gives the absence of an attribute its meaning (`absentMeanings`). A consumer, without `nrfOauth2Required`: the NRF gave no indication on OAuth 2.0; without `expiry`: the subscription has no expiry time; without `restrictedSnssaiList`: nothing is restricted in the tracking area; without `roamingRestriction`: only the home PLMNs listed are concerned. The NSSF, without `defaultConfiguredSnssaiInd`: the Configured NSSAI is not required; without `nsagSupported`: the UE does not support NSAG; without `allAmfSetTaiInd`: only the tracking areas listed are subscribed. Both, without tracking areas in the information on an NSAG: it is valid across the PLMN. -/
abbrev absenceHasItsMeaning : Rule (NssfDecided .readsAbsence) where
  sources := [⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "6.1.6.2.2"⟩, ⟨"29.531", "6.1.6.2.7"⟩, ⟨"29.531", "6.1.6.2.10"⟩, ⟨"29.531", "6.1.6.2.13"⟩, ⟨"29.531", "6.1.6.2.14"⟩, ⟨"29.531", "6.2.6.2.4"⟩,
    ⟨"29.531", "6.2.6.2.5"⟩, ⟨"29.531", "6.2.6.2.8"⟩]
  strength := .must
  actors := ["NF service consumer", "NSSF"]
  applies x := x.kind = .nf ∧ x.about ∈ absentMeanings x.byNssf ∧ x.is .attributeAbsent = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "expiry", told := [(.attributeAbsent, true)], done := true }
  broken := { nfType := "NSSF", about := "nsagSupported", told := [(.attributeAbsent, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absenceHasItsMeaning.watch : Watch absenceHasItsMeaning where read := nssfDecided .readsAbsence

/-- A consumer ignores `homePlmnId` of a restriction if `roamingRestriction` is true, since the restriction is then for all the PLMNs with a roaming agreement; if it is false, the consumer does not ignore it. -/
abbrev homePlmnCountsUnlessAllAreRestricted : Rule (NssfDecided .ignoresHomePlmn) where
  sources := [⟨"29.531", "6.2.6.2.5"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.byNssf = false ∧ nssfSays x.told .allPlmnsRestricted ≠ none
  demands x := some x.done = nssfSays x.told .allPlmnsRestricted
  respected := { nfType := "AMF", told := [(.allPlmnsRestricted, true)], done := true }
  broken := { nfType := "AMF", told := [(.allPlmnsRestricted, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def homePlmnCountsUnlessAllAreRestricted.watch : Watch homePlmnCountsUnlessAllAreRestricted where read := nssfDecided .ignoresHomePlmn

/-! ## Stored information and subscriptions -/

/-- What an accepted request changes in the NSSF, as `makesChange` names it. -/
def storedChanges : List String := ["creates or replaces the availability information of the NF", "updates the availability information of the NF", "deletes the availability information of the NF", "creates the subscription", "modifies the subscription", "deletes the subscription"]

/-- The NSSF makes the change that a request asks for, when it accepts it (`storedChanges`): a PUT creates or replaces the availability information of the NF, a PATCH updates it and a DELETE deletes it; a subscription is created, modified or deleted. -/
abbrev acceptedRequestsAreCarriedOut : Rule (NssfDecided .makesChange) where
  sources := [⟨"29.531", "5.3.2.2.1"⟩, ⟨"29.531", "5.3.2.3.1"⟩, ⟨"29.531", "5.3.2.3.2"⟩, ⟨"29.531", "5.3.2.4.1"⟩, ⟨"29.531", "5.3.2.6.1"⟩, ⟨"29.531", "6.2.3.1"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.byNssf = true ∧ x.about ∈ storedChanges ∧ x.is .succeeded = true
  demands x := x.done = true
  respected := { nfType := "NSSF", about := "creates the subscription", told := [(.succeeded, true)], done := true }
  broken := { nfType := "NSSF", about := "deletes the availability information of the NF", told := [(.succeeded, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptedRequestsAreCarriedOut.watch : Watch acceptedRequestsAreCarriedOut where read := nssfDecided .makesChange

/-- The NSSF does not give the same expiry time to many subscriptions. -/
abbrev expiryTimesAreSpread : Rule (NssfDecided .repeatsExpiry) where
  sources := [⟨"29.531", "5.3.2.3.1"⟩]
  strength := .must
  actors := ["NSSF"]
  applies x := x.byNssf = true
  demands x := x.done = false
  respected := { nfType := "NSSF", done := false }
  broken := { nfType := "NSSF", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiryTimesAreSpread.watch : Watch expiryTimesAreSpread where read := nssfDecided .repeatsExpiry

/-- A consumer whose subscription has expired, and that wants to receive notifications further, creates a new subscription in the NSSF. -/
abbrev expiredSubscriptionIsRenewed : Rule (NssfDecided .subscribesAnew) where
  sources := [⟨"29.531", "5.3.2.3.1"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.is .subscriptionExpired = true ∧ x.is .wantsToGoOn = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.subscriptionExpired, true), (.wantsToGoOn, true)], done := true }
  broken := { nfType := "AMF", told := [(.subscriptionExpired, true), (.wantsToGoOn, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiredSubscriptionIsRenewed.watch : Watch expiredSubscriptionIsRenewed where read := nssfDecided .subscribesAnew

/-- When the expiry time of a subscription is reached, the consumer deletes the representation of the subscription that it may have. -/
abbrev expiredCopyIsDeleted : Rule (NssfDecided .deletesCopy) where
  sources := [⟨"29.531", "6.2.6.2.9"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.is .subscriptionExpired = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.subscriptionExpired, true)], done := true }
  broken := { nfType := "AMF", told := [(.subscriptionExpired, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def expiredCopyIsDeleted.watch : Watch expiredCopyIsDeleted where read := nssfDecided .deletesCopy

/-- A consumer may modify a subscription that it created itself, if the NSSF supports the feature SUMOD. -/
abbrev ownSubscriptionMayBeModified : Rule (NssfDecided .modifiesSubscription) where
  sources := [⟨"29.531", "5.3.2.3.2"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ x.is .featureSupported = true ∧ x.is .ownSubscription = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.featureSupported, true), (.ownSubscription, true)], done := true }
  broken := { nfType := "AMF", told := [(.featureSupported, true), (.ownSubscription, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ownSubscriptionMayBeModified.watch : Watch ownSubscriptionMayBeModified where read := nssfDecided .modifiesSubscription

/-- A consumer does not modify a subscription if the NSSF does not support the feature SUMOD, nor a subscription that another NF created. -/
abbrev otherSubscriptionsAreNotModified : Rule (NssfDecided .modifiesSubscription) where
  sources := [⟨"29.531", "5.3.2.3.2"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.kind = .nf ∧ (x.isNot .featureSupported = true ∨ x.isNot .ownSubscription = true)
  demands x := x.done = false
  respected := { nfType := "AMF", told := [(.ownSubscription, false)], done := false }
  broken := { nfType := "AMF", told := [(.featureSupported, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherSubscriptionsAreNotModified.watch : Watch otherSubscriptionsAreNotModified where read := nssfDecided .modifiesSubscription

end FiveG.Nssf
