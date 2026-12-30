import FiveG.Pfcp.FeatureReading

/-! Resources and usage per slice, paging policy, event subscription, partial success of a PFD request, energy consumption: 29.244 5.35, 5.36, 5.40, 5.42, 5.43. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## 5.35 Resources per slice -/

/-- What the rule below is about, and when. -/
def resourcesFollowTheSlice.table : List (RuleDeed × List Circumstance) := [(.allocatesPerSlice, [.slicesInForce]), (.allocatesPerInstance, [.slicesNotInForce])]
/-- A UP function that supports the allocation by Network Instance and S-NSSAI, and is configured for it, allocates its resources by both, when the S-NSSAI is available; any other one goes by the Network Instance. -/
abbrev resourcesFollowTheSlice : Rule (Handling [.allocatesPerSlice, .allocatesPerInstance]) where
  sources := [⟨"29.244", "5.35.1"⟩, ⟨"29.244", "7.5.2.1"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.due resourcesFollowTheSlice.table = true
  demands x := x.done = true
  respected := ⟨.allocatesPerSlice, [.slicesInForce], true⟩
  broken := ⟨.allocatesPerInstance, [.slicesNotInForce], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resourcesFollowTheSlice.watch : Watch resourcesFollowTheSlice where read := observe (handlings [.allocatesPerSlice, .allocatesPerInstance])

/-- A UP function may serve PDU sessions that belong to different network slices. -/
abbrev severalSlicesMayBeServed : Rule (Handling [.servesSeveralSlices]) where
  sources := [⟨"29.244", "5.35.1"⟩]
  strength := .may
  actors := ["UP function", "UPF"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.servesSeveralSlices, [], true⟩
  broken := ⟨.servesSeveralSlices, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalSlicesMayBeServed.watch : Watch severalSlicesMayBeServed where read := observe (handlings [.servesSeveralSlices])

/-! ## 5.36 Paging policy -/

/-- For the paging policy differentiation, the SMF provisions one downlink PDR for each Paging Policy Indicator, whose PDI has the code points mapped to it, and a QER for this PDR with the indicator. -/
abbrev eachPagingPolicyHasItsPdr : Rule (GoalSeen [.pagingPolicy]) where
  sources := [⟨"29.244", "5.36.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.ids.length = 1 ∧ 2 ≤ x.value.length ∧ x.eachDownlink (fun p => (x.value.drop 1).all fun c => (filterTosIn x.after p).contains c) = true ∧ x.eachQer (fun q => q.first 158 == some (x.value.take 1)) = true
  respected := wished .pagingPolicy [1] [3, 40, 72] [pdr 1 9 [fromSide 1, ie 23 [2, 0, 40, 252], ie 23 [2, 0, 72, 252]] [farId 1, qerId 1], far 1 2, qer 1 [ie 158 [3]]]
  broken := wished .pagingPolicy [1] [3, 40] [pdr 1 9 [fromSide 1, ie 23 [2, 0, 40, 252]] [farId 1, qerId 1], far 1 2, qer 1 [ie 158 [2]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachPagingPolicyHasItsPdr.watch : Watch eachPagingPolicyHasItsPdr where read := observe (goalsSeen [.pagingPolicy])

/-- A DSCP to PPI Control Information may have DSCP to PPI Mapping Informations, and QFIs that limit the insertion of the indicator to the packets of these QoS flows. -/
abbrev pagingControlMayHave : Rule (RequestOptionTaken [.ppiMapping, .ppiFlows]) where
  sources := [⟨"29.244", "5.36.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.session.request.has 316 = true
  demands x := x.taken = true
  respected := offered .ppiMapping [group 316 [ie 317 [3, 10], ie 124 [5]]]
  broken := offered .ppiFlows [group 316 [ie 317 [3, 10]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingControlMayHave.watch : Watch pagingControlMayHave where read := observe (requestOptions [.ppiMapping, .ppiFlows])

/-! ## 5.40 Event subscription -/

/-- To a PSA that announced UPSBIES, the SMF gives the DNN and the S-NSSAI when it establishes or modifies the PFCP session, so that a subscription can name its target. -/
abbrev anchorShouldKnowDnnAndSlice : Rule (GoalSeen [.subscribableSession]) where
  sources := [⟨"29.244", "5.40"⟩]
  strength := .should
  actors := ["SMF", "CP function"]
  applies x := upHas x.up .eventSubscription = true
  demands x := x.request.has 159 = true ∧ x.request.has 257 = true
  respected := wished .subscribableSession [] [] [ie 159 [1, 97], ie 257 [1]]
  broken := wished .subscribableSession [] [] [ie 159 [1, 97]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorShouldKnowDnnAndSlice.watch : Watch anchorShouldKnowDnnAndSlice where read := observe (goalsSeen [.subscribableSession])

/-! ## 5.42 PFDs that failed -/

/-- Whether a CP function supports the PFD Management with partial success, and announces it with PAPFD in a message that sets up an association, or that updates it with its features.
From: 29.244 5.42 -/
structure PartialPfdsTold where
  supported : Bool
  announced : Bool
deriving DecidableEq
def partialPfdsTold (s : PfcpStep) : List PartialPfdsTold := match s.happens with
  | .passes m _ =>
    let setup := m.message.is .associationSetupRequest || m.message.is .associationSetupResponse && m.message.accepts
    let update := (m.message.is .associationUpdateRequest || m.message.is .associationUpdateResponse) && (m.message.element 89).isSome
    if s.before.side m.source m.target != some .cp || !(setup || update) then [] else ((s.before.node m.source).supportSaid .partialPfds).toList.map fun b => ⟨b, cpHas ((m.message.element 89).getD []) .partialPfdAcceptance⟩
  | _ => []

/-- A CP function that supports the PFD Management with partial success announces it with PAPFD when the association is set up or updated. -/
abbrev partialPfdsAreAnnounced : Rule PartialPfdsTold where
  sources := [⟨"29.244", "5.42"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.supported = true
  demands x := x.announced = true
  respected := ⟨true, true⟩
  broken := ⟨true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialPfdsAreAnnounced.watch : Watch partialPfdsAreAnnounced where read := observe partialPfdsTold

/-- What the rule below is about, and when. -/
def failedPfdsAreRemembered.table : List (RuleDeed × List Circumstance) := [(.knowsThatPfdsFailed, [.pfdsPartlyAccepted]), (.storesTheFailedApplications, [.pfdsPartlyAccepted]), (.logsTheError, [.pfdsPartlyAccepted])]
/-- After a PFD Management Response that accepts the request in part, the CP function considers that not all the PFDs were installed, derives and stores the applications that failed, and logs the error. -/
abbrev failedPfdsAreRemembered : Rule (Handling [.knowsThatPfdsFailed, .storesTheFailedApplications, .logsTheError]) where
  sources := [⟨"29.244", "5.42"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.due failedPfdsAreRemembered.table = true
  demands x := x.done = true
  respected := ⟨.knowsThatPfdsFailed, [.pfdsPartlyAccepted], true⟩
  broken := ⟨.logsTheError, [.pfdsPartlyAccepted], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedPfdsAreRemembered.watch : Watch failedPfdsAreRemembered where read := observe (handlings [.knowsThatPfdsFailed, .storesTheFailedApplications, .logsTheError])

/-- The CP function avoids to provision the PFDs of the applications that failed to other UPFs that do not support PAPFD. -/
abbrev failedPfdsShouldNotGoElsewhere : Rule (Handling [.provisionsFailedPfds]) where
  sources := [⟨"29.244", "5.42"⟩]
  strength := .should
  actors := ["CP function", "SMF"]
  applies x := .upWithoutPartialPfds ∈ x.known
  demands x := x.done = false
  respected := ⟨.provisionsFailedPfds, [.upWithoutPartialPfds], false⟩
  broken := ⟨.provisionsFailedPfds, [.upWithoutPartialPfds], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedPfdsShouldNotGoElsewhere.watch : Watch failedPfdsShouldNotGoElsewhere where read := observe (handlings [.provisionsFailedPfds])

/-! ## 5.43 Energy consumption -/

/-- For the energy consumption of a PDU session or of a service data flow, the SMF provisions PDRs with a URR that measures the volume. -/
abbrev energyNeedsVolumes : Rule (GoalSeen [.energyVolumes]) where
  sources := [⟨"29.244", "5.43"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachUrr (measures · 2) = true
  respected := wished .energyVolumes [1] [] [pdr 1 9 [fromSide 1] [farId 1, urrId 1], far 1 2, urr 1 2 [2, 0, 0]]
  broken := wished .energyVolumes [1] [] [pdr 1 9 [fromSide 1] [farId 1, urrId 1], far 1 2, urr 1 1 [2, 0, 0]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def energyNeedsVolumes.watch : Watch energyNeedsVolumes where read := observe (goalsSeen [.energyVolumes])

/-- When the user plane path changes, the SMF asks for an immediate usage report of the URRs for the energy consumption, with a Query URR for each or with QAURR. -/
abbrev pathChangeAsksForUsage : Rule (GoalSeen [.volumesAtPathChange]) where
  sources := [⟨"29.244", "5.43"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.ids ≠ [] ∧ (x.request.bit 49 3 = true ∨ ∀ i ∈ x.ids, (x.request.contents 77).any (fun o => ((elementsOf o).first 81).any (number · == i)) = true)
  respected := wished .volumesAtPathChange [1] [] [urr 1 2 [2, 0, 0]] (some [group 77 [urrId 1]])
  broken := wished .volumesAtPathChange [1] [] [urr 1 2 [2, 0, 0]] (some [])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pathChangeAsksForUsage.watch : Watch pathChangeAsksForUsage where read := observe (goalsSeen [.volumesAtPathChange])

/-- When the PDU session is no longer served in 5GS over 3GPP access, the SMF may suspend the URRs for the energy consumption, with INAM, or remove them. -/
abbrev energyMeasurementMayStop : Rule (GoalSeen [.energyNoLonger]) where
  sources := [⟨"29.244", "5.43"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.ids ≠ [] ∧ ∀ i ∈ x.ids, (ruleWith x.after 6 i).all (·.elements.bit 100 2) = true
  respected := wished .energyNoLonger [1] [] [urr 1 2 [2, 0, 0]] (some [group 13 [urrId 1, ie 100 [2]]])
  broken := wished .energyNoLonger [1] [] [urr 1 2 [2, 0, 0]] (some [])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def energyMeasurementMayStop.watch : Watch energyMeasurementMayStop where read := observe (goalsSeen [.energyNoLonger])

/-- Only the traffic over 3GPP access in 5GS counts for the information on the energy consumption. -/
abbrev onlyAccess3gppCounts : Rule (Handling [.countsForTheEnergy]) where
  sources := [⟨"29.244", "5.43"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := .notIn3gppAccess ∈ x.known
  demands x := x.done = false
  respected := ⟨.countsForTheEnergy, [.notIn3gppAccess], false⟩
  broken := ⟨.countsForTheEnergy, [.notIn3gppAccess], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyAccess3gppCounts.watch : Watch onlyAccess3gppCounts where read := observe (handlings [.countsForTheEnergy])

end FiveG.Pfcp
