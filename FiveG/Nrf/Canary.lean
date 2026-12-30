import FiveG.Nrf.Node

/-! NFs that are tested on a part of the traffic, in Canary Release condition: how they are upgraded, found and selected (29.510 annex D). -/
namespace FiveG.Nrf
open FiveG.Sbi

/-! ## Before and during the upgrade -/

/-- A service instance that is not to stay operative during the upgrade of its software changes its status to UNDISCOVERABLE first. -/
abbrev upgradedInstanceBecomesUndiscoverable : Rule (NrfDecided .changesStatus) where
  sources := [⟨"29.510", "D"⟩]
  strength := .must
  actors := ["NF service producer"]
  applies x := x.about = "UNDISCOVERABLE" ∧ x.is .notKeptOperative = true
  demands x := x.done = true
  respected := { nfType := "SMF", about := "UNDISCOVERABLE", told := [(.notKeptOperative, true)], done := true }
  broken := { nfType := "SMF", about := "UNDISCOVERABLE", told := [(.notKeptOperative, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upgradedInstanceBecomesUndiscoverable.watch : Watch upgradedInstanceBecomesUndiscoverable where read := nrfDecided .changesStatus

/-- A service instance that was made undiscoverable for its upgrade, and that has no session left, may change its status to SUSPENDED, so that no traffic comes to it any more. -/
abbrev emptiedInstanceMayBeSuspended : Rule (NrfDecided .changesStatus) where
  sources := [⟨"29.510", "D"⟩]
  strength := .may
  actors := ["NF service producer"]
  applies x := x.about = "SUSPENDED" ∧ x.is .notKeptOperative = true ∧ x.is .madeUndiscoverable = true ∧ x.isNot .sessionsRemain = true
  demands x := x.done = true
  respected := { nfType := "SMF", about := "SUSPENDED", told := [(.notKeptOperative, true), (.madeUndiscoverable, true), (.sessionsRemain, false)], done := true }
  broken := { nfType := "SMF", about := "SUSPENDED", told := [(.notKeptOperative, true), (.madeUndiscoverable, true), (.sessionsRemain, false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emptiedInstanceMayBeSuspended.watch : Watch emptiedInstanceMayBeSuspended where read := nrfDecided .changesStatus

/-- The operator may deploy distinct service instances in one NF instance: some keep the former software and the status REGISTERED, others have the new software and the status CANARY_RELEASE. -/
abbrev servicesOfTwoReleasesMayStandSideBySide : Rule (NrfDecided .deploysServices) where
  sources := [⟨"29.510", "D"⟩]
  strength := .may
  actors := ["operator"]
  applies x := x.nfType ≠ ""
  demands x := x.done = true
  respected := { nfType := "AMF", done := true }
  broken := { nfType := "AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def servicesOfTwoReleasesMayStandSideBySide.watch : Watch servicesOfTwoReleasesMayStandSideBySide where read := nrfDecided .deploysServices

/-- By its policy, the operator may set `canaryPrecedenceOverPreferred` to true for a producer in Canary Release condition, so that the NRF puts it first whatever the consumers prefer. -/
abbrev precedenceMayBeSet : Rule (NrfDecided .setsPrecedence) where
  sources := [⟨"29.510", "D"⟩]
  strength := .may
  actors := ["operator"]
  applies x := x.is .canaryCondition = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.canaryCondition, true)], done := true }
  broken := { nfType := "AMF", told := [(.canaryCondition, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def precedenceMayBeSet.watch : Watch precedenceMayBeSet where read := nrfDecided .setsPrecedence

/-! ## Discovery -/

/-- In a discovery result, the NRF puts a producer in Canary Release condition whose attribute `canaryPrecedenceOverPreferred` is true before the others, whatever the preferences in the request are. -/
abbrev canariesWithPrecedenceComeFirst : Rule (NrfDecided .prefersCanaries) where
  sources := [⟨"29.510", "D"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .canaryCondition = true ∧ x.is .canaryPrecedence = true ∧ x.is .matchesQuery = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.canaryCondition, true), (.canaryPrecedence, true), (.matchesQuery, true)], done := true }
  broken := { nfType := "NRF", told := [(.canaryCondition, true), (.canaryPrecedence, true), (.matchesQuery, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def canariesWithPrecedenceComeFirst.watch : Watch canariesWithPrecedenceComeFirst where read := nrfDecided .prefersCanaries

/-- After the producers in Canary Release condition with precedence, the NRF puts those that match the preferences of the request. -/
abbrev preferredProducersComeNext : Rule (NrfDecided .ordersRest) where
  sources := [⟨"29.510", "D"⟩]
  strength := .must
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .canaryPrecedence = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.canaryPrecedence, true)], done := true }
  broken := { nfType := "NRF", told := [(.canaryPrecedence, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preferredProducersComeNext.watch : Watch preferredProducersComeNext where read := nrfDecided .ordersRest

/-- The NRF may add, with the least priority, producers that match the discovery request but not its preferences. -/
abbrev otherProducersMayComeLast : Rule (NrfDecided .addsLastChoices) where
  sources := [⟨"29.510", "D"⟩]
  strength := .may
  actors := ["NRF"]
  applies x := x.byNrf = true ∧ x.is .canaryPrecedence = true
  demands x := x.done = true
  respected := { nfType := "NRF", told := [(.canaryPrecedence, true)], done := true }
  broken := { nfType := "NRF", told := [(.canaryPrecedence, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def otherProducersMayComeLast.watch : Watch otherProducersMayComeLast where read := nrfDecided .addsLastChoices

/-! ## Selection -/

/-- The one that selects a producer takes the attributes of the discovered profiles into account. -/
abbrev profilesAreTakenIntoAccount : Rule (NrfDecided .weighsProfile) where
  sources := [⟨"29.510", "D"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.nfType ≠ ""
  demands x := x.done = true
  respected := { nfType := "AMF", done := true }
  broken := { nfType := "AMF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def profilesAreTakenIntoAccount.watch : Watch profilesAreTakenIntoAccount where read := nrfDecided .weighsProfile

/-- A consumer that supports the feature evaluates the selection conditions of a producer in Canary Release condition, be this condition shown by the status or by the flag beside the status REGISTERED. -/
abbrev conditionsAreEvaluated : Rule (NrfDecided .evaluatesConditions) where
  sources := [⟨"29.510", "D"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.is .consumerSupportsCanary = true ∧ x.about ∈ ["NF", "SCP", "SEPP"] ∧ (x.is .canaryStatus = true ∨ x.is .canaryFlag = true)
  demands x := x.done = true
  respected := { nfType := "AMF", about := "NF", told := [(.consumerSupportsCanary, true), (.canaryFlag, true)], done := true }
  broken := { nfType := "AMF", about := "NF", told := [(.consumerSupportsCanary, true), (.canaryFlag, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionsAreEvaluated.watch : Watch conditionsAreEvaluated where read := nrfDecided .evaluatesConditions

/-- A consumer that supports the feature "Canary-Release" looks at `canaryRelease` in the profiles of the producers. -/
abbrev canaryFlagIsLookedAt : Rule (NrfDecided .looksAtCanaryFlag) where
  sources := [⟨"29.510", "D"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.is .consumerSupportsCanary = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.consumerSupportsCanary, true)], done := true }
  broken := { nfType := "AMF", told := [(.consumerSupportsCanary, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def canaryFlagIsLookedAt.watch : Watch canaryFlagIsLookedAt where read := nrfDecided .looksAtCanaryFlag

/-- For a producer in Canary Release condition, the selection conditions take precedence over the attributes of its profile. -/
abbrev conditionsTakePrecedence : Rule (NrfDecided .followsConditions) where
  sources := [⟨"29.510", "D"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.is .canaryCondition = true ∧ x.is .attributesDisagree = true
  demands x := x.done = true
  respected := { nfType := "AMF", told := [(.canaryCondition, true), (.attributesDisagree, true)], done := true }
  broken := { nfType := "AMF", told := [(.canaryCondition, true), (.attributesDisagree, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionsTakePrecedence.watch : Watch conditionsTakePrecedence where read := nrfDecided .followsConditions

/-- An NF in Canary Release condition is not selected when its selection conditions do not match, by one that supports the feature. -/
abbrev canaryNeedsItsConditions : Rule (NrfDecided .selectsCanary) where
  sources := [⟨"29.510", "D"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.about = "NF" ∧ x.is .consumerSupportsCanary = true ∧ x.isNot .conditionsMatch = true
  demands x := x.done = false
  respected := { nfType := "AMF", about := "NF", told := [(.consumerSupportsCanary, true), (.conditionsMatch, false)], done := false }
  broken := { nfType := "AMF", about := "NF", told := [(.consumerSupportsCanary, true), (.conditionsMatch, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def canaryNeedsItsConditions.watch : Watch canaryNeedsItsConditions where read := nrfDecided .selectsCanary

/-- An SCP or a SEPP in Canary Release condition, or a service instance "nsepp-telescopic" with the status CANARY_RELEASE, is not selected when the selection conditions do not match. -/
abbrev canaryRelayNeedsItsConditions : Rule (NrfDecided .selectsCanary) where
  sources := [⟨"29.510", "D"⟩]
  strength := .should
  actors := ["NF service consumer", "SCP", "SEPP"]
  applies x := x.about ∈ ["SCP", "SEPP"] ∧ x.isNot .conditionsMatch = true
  demands x := x.done = false
  respected := { nfType := "AMF", about := "SCP", told := [(.conditionsMatch, false)], done := false }
  broken := { nfType := "AMF", about := "SCP", told := [(.conditionsMatch, false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def canaryRelayNeedsItsConditions.watch : Watch canaryRelayNeedsItsConditions where read := nrfDecided .selectsCanary

/-- When candidates in Canary Release condition whose conditions match stand beside others, the consumer preferably selects one of the former, whatever their locality and their priority are. -/
abbrev matchingCanaryIsPreferred : Rule (NrfDecided .selectsCanary) where
  sources := [⟨"29.510", "D"⟩]
  strength := .should
  actors := ["NF service consumer", "SCP"]
  applies x := x.about = "NF" ∧ x.is .matchingCanaryAvailable = true ∧ x.is .conditionsMatch = true ∧ x.is .consumerSupportsCanary = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "NF", told := [(.matchingCanaryAvailable, true), (.conditionsMatch, true), (.consumerSupportsCanary, true)], done := true }
  broken := { nfType := "AMF", about := "NF", told := [(.matchingCanaryAvailable, true), (.conditionsMatch, true), (.consumerSupportsCanary, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def matchingCanaryIsPreferred.watch : Watch matchingCanaryIsPreferred where read := nrfDecided .selectsCanary

/-- When `exclusiveCanaryReleaseSelection` is true and there is a candidate in Canary Release condition whose conditions match, the consumer selects such a one. -/
abbrev exclusiveSelectionTakesCanaries : Rule (NrfDecided .selectsCanary) where
  sources := [⟨"29.510", "D"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.about = "NF" ∧ x.is .exclusiveCanary = true ∧ x.is .matchingCanaryAvailable = true ∧ x.is .conditionsMatch = true ∧ x.is .consumerSupportsCanary = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "NF", told := [(.exclusiveCanary, true), (.matchingCanaryAvailable, true), (.conditionsMatch, true), (.consumerSupportsCanary, true)], done := true }
  broken := { nfType := "AMF", about := "NF", told := [(.exclusiveCanary, true), (.matchingCanaryAvailable, true), (.conditionsMatch, true), (.consumerSupportsCanary, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exclusiveSelectionTakesCanaries.watch : Watch exclusiveSelectionTakesCanaries where read := nrfDecided .selectsCanary

/-- When `exclusiveCanaryReleaseSelection` is true, the consumer does not select a producer that is not in Canary Release condition. -/
abbrev exclusiveSelectionExcludesOthers : Rule (NrfDecided .selectsOther) where
  sources := [⟨"29.510", "D"⟩]
  strength := .must
  actors := ["NF service consumer", "SCP"]
  applies x := x.is .exclusiveCanary = true ∧ x.is .consumerSupportsCanary = true
  demands x := x.done = false
  respected := { nfType := "AMF", told := [(.exclusiveCanary, true), (.consumerSupportsCanary, true)], done := false }
  broken := { nfType := "AMF", told := [(.exclusiveCanary, true), (.consumerSupportsCanary, true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def exclusiveSelectionExcludesOthers.watch : Watch exclusiveSelectionExcludesOthers where read := nrfDecided .selectsOther

/-- With indirect communication, the SCP may select the producer. -/
abbrev scpMaySelectTheProducer : Rule (NrfDecided .selectsForConsumer) where
  sources := [⟨"29.510", "D"⟩]
  strength := .may
  actors := ["SCP"]
  applies x := x.kind = .scp ∧ x.is .scpSelects = true
  demands x := x.done = true
  respected := { kind := .scp, nfType := "SCP", told := [(.scpSelects, true)], done := true }
  broken := { kind := .scp, nfType := "SCP", told := [(.scpSelects, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpMaySelectTheProducer.watch : Watch scpMaySelectTheProducer where read := nrfDecided .selectsForConsumer

/-- When the SCP selects the producer, the consumer gives it the information that the selection conditions need and that the SCP does not have, such as the identities of the UE. -/
abbrev scpGetsTheInformationOnTheUe : Rule (NrfDecided .givesUeInformation) where
  sources := [⟨"29.510", "D"⟩]
  strength := .must
  actors := ["NF service consumer"]
  applies x := x.about = "any way" ∧ x.is .scpSelects = true ∧ x.is .ueNeededForConditions = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "any way", told := [(.scpSelects, true), (.ueNeededForConditions, true)], done := true }
  broken := { nfType := "AMF", about := "any way", told := [(.scpSelects, true), (.ueNeededForConditions, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def scpGetsTheInformationOnTheUe.watch : Watch scpGetsTheInformationOnTheUe where read := nrfDecided .givesUeInformation

/-- The consumer may give the information on the UE in 3gpp-Sbi-Correlation-Info, or in the discovery headers that have the identities of the UE. -/
abbrev headersMayCarryTheUe : Rule (NrfDecided .givesUeInformation) where
  sources := [⟨"29.510", "D"⟩]
  strength := .may
  actors := ["NF service consumer"]
  applies x := x.about ∈ ["3gpp-Sbi-Correlation-Info", "discovery headers"] ∧ x.is .scpSelects = true ∧ x.is .ueNeededForConditions = true
  demands x := x.done = true
  respected := { nfType := "AMF", about := "3gpp-Sbi-Correlation-Info", told := [(.scpSelects, true), (.ueNeededForConditions, true)], done := true }
  broken := { nfType := "AMF", about := "3gpp-Sbi-Correlation-Info", told := [(.scpSelects, true), (.ueNeededForConditions, true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headersMayCarryTheUe.watch : Watch headersMayCarryTheUe where read := nrfDecided .givesUeInformation

end FiveG.Nrf
