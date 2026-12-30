import FiveG.Pfcp.PolicyControl
import FiveG.Pfcp.UsageRules

/-! Ethernet traffic, for 5GC: Ethernet PDU sessions and their packet filters, ARP and IPv6 Neighbour Solicitation, reporting of the MAC addresses of the UE, relocation of the PDU session anchor, and VLAN tags (29.244 5.13). What an Ethernet Packet Filter has in common with an SDF filter, in 5.13.3A and 5.13.4, is in `DetectionRules.lean`. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Sessions and filters -/

/-- For an Ethernet PDU session, the SMF has the PDN Type IE set to "Ethernet" in the PFCP Session Establishment Request, and provisions PDRs with Ethernet Packet Filters or an Ethernet PDU Session Information. -/
abbrev ethernetSessionSaysItsType : Rule (GoalSeen [.ethernetSession]) where
  sources := [⟨"29.244", "5.13.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = true ∧ (x.request.first 113).any (lowBits · == 5) = true ∧ (pdrsIn x.after).any (fun p => let d := detection x.after p; d.has 132 || d.has 142) = true
  respected := { goal := .ethernetSession, ids := [1], establishes := true, request := [(113, [5])], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 142 [1])]⟩] }
  broken := { goal := .ethernetSession, ids := [1], establishes := true, request := [(113, [1])], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 142 [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ethernetSessionSaysItsType.watch : Watch ethernetSessionSaysItsType where read := observe (goalsSeen [.ethernetSession])

/-- What an Ethernet Packet Filter may match: source or destination MAC address, Ethertype, C-TAG, S-TAG, an IP packet filter.
From: 29.244 5.13.1 -/
inductive EthernetOption where
  | macAddress
  | ethertype
  | customerTag
  | serviceTag
  | ipFilter
deriving DecidableEq
/-- The Ethernet Packet Filters that a message gives for a PDR. -/
def filtersGiven (g : RuleGiven) : List Elements := ((g.sent.inside 2).contents 132).map elementsOf
def EthernetOption.taken (o : EthernetOption) (g : RuleGiven) : Bool := (filtersGiven g).any (·.has (match o with | .macAddress => 133 | .ethertype => 136 | .customerTag => 134 | .serviceTag => 135 | .ipFilter => 23))
/-- An IP packet filter comes with an Ethertype for IPv4 (0x0800) or IPv6 (0x86DD), in the same filter. -/
def EthernetOption.isOpen (o : EthernetOption) (g : RuleGiven) : Bool := o != .ipFilter || (filtersGiven g).all fun f => !f.has 23 || f.first 136 == some [8, 0] || f.first 136 == some [134, 221]
def ethernetOptions : PfcpStep → List (OptionTaken EthernetOption) := optionsTaken 1 [.macAddress, .ethertype, .customerTag, .serviceTag, .ipFilter] EthernetOption.taken

/-- An Ethernet Packet Filter may have any combination of source or destination MAC addresses, the Ethertype, the VID, PCP and DEI fields of a C-TAG or an S-TAG, and, if the Ethertype is the one of IPv4 or IPv6, an IP packet filter. -/
abbrev ethernetFilterMayMatch : Rule (OptionTaken EthernetOption) where
  sources := [⟨"29.244", "5.13.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := filtersGiven x.given ≠ [] ∧ x.option.isOpen x.given = true
  demands x := x.taken = true
  respected := ⟨.ethertype, true, { sent := [(2, ie 132 (ie 136 [8, 0] ++ ie 23 [2, 0, 40, 252]))], rule := [(2, ie 132 (ie 136 [8, 0] ++ ie 23 [2, 0, 40, 252]))] }⟩
  broken := ⟨.macAddress, false, { sent := [(2, ie 132 (ie 136 [8, 0]))], rule := [(2, ie 132 (ie 136 [8, 0]))] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ethernetFilterMayMatch.watch : Watch ethernetFilterMayMatch where read := observe ethernetOptions

/-- An Ethernet Packet Filter has an IP packet filter only if its Ethertype indicates an IPv4 or IPv6 payload. -/
abbrev ipFilterNeedsItsEthertype : Rule (OptionTaken EthernetOption) where
  sources := [⟨"29.244", "5.13.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.taken = true
  demands x := x.option.isOpen x.given = true
  respected := ⟨.ethertype, true, { sent := [(2, ie 132 (ie 136 [8, 0] ++ ie 23 [2, 0, 40, 252]))], rule := [(2, ie 132 (ie 136 [8, 0] ++ ie 23 [2, 0, 40, 252]))] }⟩
  broken := ⟨.ipFilter, true, { sent := [(2, ie 132 (ie 136 [8, 6] ++ ie 23 [2, 0, 40, 252]))], rule := [(2, ie 132 (ie 136 [8, 6] ++ ie 23 [2, 0, 40, 252]))] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ipFilterNeedsItsEthertype.watch : Watch ipFilterNeedsItsEthertype where read := observe ethernetOptions

def sessionTraffic (s : PfcpStep) : List SessionTraffic := match s.happens with
  | .acts _ (.comparesSessionTraffic x) => [x]
  | _ => []

/-- The Ethernet PDU Session Information in a downlink PDR matches the downlink Ethernet packets of the PDU session: where the N6 interface is for this PDU session alone, all the traffic from it; where more than one PDU session shares it, the traffic with the MAC addresses, C-TAG or S-TAG that the UE used in the uplink. -/
abbrev sessionInformationMatchesItsTraffic : Rule SessionTraffic where
  sources := [⟨"29.244", "5.13.1"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.matched = (x.fromInterface && (x.oneToOne || x.used))
  respected := ⟨false, true, true, true⟩
  broken := ⟨false, true, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionInformationMatchesItsTraffic.watch : Watch sessionInformationMatchesItsTraffic where read := observe sessionTraffic

/-- The VLAN identifier of a C-TAG or S-TAG. -/
def vlanOf (o : Octets) : Nat := (o.getD 1 0).toNat / 16 * 256 + (o.getD 2 0).toNat
def tagsCompared (s : PfcpStep) : List TagCompared := match s.happens with
  | .acts _ (.comparesTag x) => [x]
  | _ => []

/-- An Ethernet packet matches a filter whose C-TAG or S-TAG has only some fields when its tag has the values of all these fields, whatever the values of the others. -/
abbrev tagMatchesItsSpecifiedFields : Rule TagCompared where
  sources := [⟨"29.244", "5.13.1"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.matched = ((!bitOf x.filter 1 1 || (x.filter.getD 1 0).toNat % 8 == x.priority) && (!bitOf x.filter 1 2 || bitOf x.filter 2 4 == x.dropEligible) && (!bitOf x.filter 1 3 || vlanOf x.filter == x.vlan))
  respected := ⟨[1, 5, 0], 5, true, 77, true⟩
  broken := ⟨[1, 5, 0], 5, true, 77, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tagMatchesItsSpecifiedFields.watch : Watch tagMatchesItsSpecifiedFields where read := observe tagsCompared

/-- What the SMF asks with rules: a FAR with a Proxying IE, a URR for the MAC addresses, an Ethernet Context Information, or a FAR towards itself. -/
def asksTheAnchor (x : SessionAsked) : Bool := x.request.has 254 || x.after.any fun r => r.kind == 3 && (((forwardingOf r).has 137) || destinationOf r == some 3) || r.kind == 6 && armed r.elements 2 4

/-- For an Ethernet PDU session, the SMF may also request a UPF that is the PDU session anchor to redirect ARP or IPv6 Neighbour Solicitation traffic to it, or to respond to it from the local cache; to report the MAC addresses, and VLAN tags, that the UE uses as source; and to update its list of these addresses when the anchor is relocated. -/
abbrev anchorMayBeAskedForMore : Rule SessionAsked where
  sources := [⟨"29.244", "5.13.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := (pdrsIn x.after).any (fun p => let d := detection x.after p; d.has 132 || d.has 142) = true
  demands x := asksTheAnchor x = true
  respected := { after := [⟨1, 1, [(2, ie 20 [0] ++ ie 132 (ie 136 [8, 6])), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 137 [1])]⟩] }
  broken := { after := [⟨1, 1, [(2, ie 20 [1] ++ ie 142 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorMayBeAskedForMore.watch : Watch anchorMayBeAskedForMore where read := observe sessionsAsked

/-! ## ARP and IPv6 Neighbour Solicitation -/

/-- The PDR for ARP has an Ethernet Packet Filter with the Ethertype 0x0806, the one for IPv6 Neighbour Solicitation an Application ID. -/
def GoalSeen.resolution {goals : List RuleGoal} (x : GoalSeen goals) (pdr : SessionRule) : Bool :=
  if x.goal == .arpToSmf || x.goal == .arpByUpf then (ethernetFilters x.after pdr).any fun f => f.first 136 == some [8, 6] else (detection x.after pdr).has 24
/-- The FAR forwards to the SMF, or has the bit ARP or INS of the Proxying IE. -/
def GoalSeen.resolvedBy {goals : List RuleGoal} (x : GoalSeen goals) (far : SessionRule) : Bool := match x.goal with
  | .arpByUpf => (forwardingOf far).bit 137 1
  | .neighbourByUpf => (forwardingOf far).bit 137 2
  | _ => acts far 1 2 && destinationOf far == some 3

/-- For ARP, the SMF provisions a PDR with an Ethernet Packet Filter that has the Ethertype 0x0806; for IPv6 Neighbour Solicitation, a PDR whose PDI has an Application ID that matches this traffic. When the SMF is to respond, the PDR is associated with a FAR that forwards the traffic to the SMF; when the UPF is to respond, with a FAR whose Proxying IE has the bit ARP, or for IPv6 Neighbour Solicitation the bit INS, set to 1. -/
abbrev addressResolutionHasItsRules : Rule (GoalSeen [.arpToSmf, .neighbourToSmf, .arpByUpf, .neighbourByUpf]) where
  sources := [⟨"29.244", "5.13.2"⟩, ⟨"29.244", "5.13.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => x.resolution p && (farsOf x.after p).any x.resolvedBy) = true
  respected := { goal := .arpToSmf, ids := [1], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 132 (ie 136 [8, 6])), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [3])]⟩] }
  broken := { goal := .neighbourByUpf, ids := [1], after := [⟨1, 1, [(2, ie 20 [0] ++ ie 24 [97]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 137 [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressResolutionHasItsRules.watch : Watch addressResolutionHasItsRules where read := observe (goalsSeen [.arpToSmf, .neighbourToSmf, .arpByUpf, .neighbourByUpf])

/-- The UPF forwards ARP or IPv6 Neighbour Solicitation to the SMF if the SMF requires it, and responds to it from the local cache if the SMF requires that. -/
abbrev addressResolutionGoesWhereAsked : Rule (Handling [.forwardsAddressResolution, .answersAddressResolution]) where
  sources := [⟨"29.244", "5.13.1"⟩, ⟨"29.244", "5.13.2"⟩, ⟨"29.244", "5.13.3"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.calledFor [(.forwardsAddressResolution, [.redirectedToSmf]), (.answersAddressResolution, [.leftToUpf])] = true
  demands x := x.done = true
  respected := ⟨.forwardsAddressResolution, [.redirectedToSmf], true⟩
  broken := ⟨.answersAddressResolution, [.leftToUpf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressResolutionGoesWhereAsked.watch : Watch addressResolutionGoesWhereAsked where read := observe (handlings [.forwardsAddressResolution, .answersAddressResolution])

/-- When the SMF has ARP or IPv6 Neighbour Solicitation traffic forwarded to itself, it responds to it as TS 23.501 says. -/
abbrev smfAnswersWhatItRedirected : Rule (Handling [.answersForTheCache]) where
  sources := [⟨"29.244", "5.13.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := .redirectedToSmf ∈ x.known
  demands x := x.done = true
  respected := ⟨.answersForTheCache, [.redirectedToSmf], true⟩
  broken := ⟨.answersForTheCache, [.redirectedToSmf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfAnswersWhatItRedirected.watch : Watch smfAnswersWhatItRedirected where read := observe (handlings [.answersForTheCache])

/-! ## MAC addresses of the UE -/

/-- The SMF has the UPF report the MAC addresses of the UE with a URR whose reporting trigger is MAC Addresses Reporting, associated to the PDR for the uplink traffic of the PDU session, in a PFCP Session Establishment or Modification Request. It stops this only in a Modification Request, after which no such URR is associated to this PDR. -/
abbrev macReportingHasItsUrr : Rule (GoalSeen [.macReporting, .macReportingOff]) where
  sources := [⟨"29.244", "5.13.5"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := if x.goal = .macReporting then x.eachPdr (fun p => sideOf p == some 0) = true ∧ x.eachUrr (armed · 2 4) = true else x.establishes = false ∧ ∀ i ∈ x.ids, ∀ p ∈ ruleWith x.after 1 i, ∀ u ∈ urrsOf x.after p, armed u.elements 2 4 = false
  respected := { goal := .macReporting, ids := [1], after := [⟨1, 1, [(2, ie 20 [0]), (81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [4]), (37, [0, 8, 0])]⟩] }
  broken := { goal := .macReportingOff, ids := [1], after := [⟨1, 1, [(2, ie 20 [0]), (81, [0, 0, 0, 1])]⟩, ⟨6, 1, [(62, [4]), (37, [0, 8, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macReportingHasItsUrr.watch : Watch macReportingHasItsUrr where read := observe (goalsSeen [.macReporting, .macReportingOff])

/-- In a URR for the reporting of MAC addresses, the SMF may give an Ethernet Inactivity Timer, so that the UPF detects and reports when no user plane packets come for a MAC address of the UE. -/
abbrev absentAddressesMayBeReported : Rule (RuleAsked 6) where
  sources := [⟨"29.244", "5.13.5"⟩, ⟨"23.501", "5.8.2.12"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := armed x.given.rule 2 4 = true
  demands x := x.given.sent.has 146 = true
  respected := ⟨{ sent := [(62, [4]), (37, [0, 24, 0]), (149, [0, 0, 0, 9]), (146, [0, 0, 0, 60])], rule := [(62, [4]), (37, [0, 24, 0]), (149, [0, 0, 0, 9]), (146, [0, 0, 0, 60])] }⟩
  broken := ⟨{ sent := [(62, [4]), (37, [0, 8, 0])], rule := [(62, [4]), (37, [0, 8, 0])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def absentAddressesMayBeReported.watch : Watch absentAddressesMayBeReported where read := observe (rulesAsked 6)

/-- The SMF gives an Ethernet Inactivity Timer only in a URR with the reporting trigger MAC Addresses Reporting. -/
abbrev ethernetTimerGoesWithTheTrigger : Rule (RuleAsked 6) where
  sources := [⟨"29.244", "5.13.5"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.given.sent.has 146 = true
  demands x := armed x.given.rule 2 4 = true
  respected := ⟨{ sent := [(62, [4]), (37, [0, 8, 0]), (146, [0, 0, 0, 60])], rule := [(62, [4]), (37, [0, 8, 0]), (146, [0, 0, 0, 60])] }⟩
  broken := ⟨{ sent := [(62, [2]), (37, [2, 0, 0]), (146, [0, 0, 0, 60])], rule := [(62, [2]), (37, [2, 0, 0]), (146, [0, 0, 0, 60])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ethernetTimerGoesWithTheTrigger.watch : Watch ethernetTimerGoesWithTheTrigger where read := observe (rulesAsked 6)

/-- When asked to report the MAC addresses of the UE, with their VLAN tags if any, the UPF reports at once those that it knows for the PDU session, then the new ones that it detects, and those that are removed because no traffic came during the Ethernet Inactivity Timer, if this timer is provisioned. -/
abbrev macAddressesAreReported : Rule (Handling [.reportsMacAddresses]) where
  sources := [⟨"29.244", "5.13.5"⟩, ⟨"23.501", "5.8.2.12"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := .askedWithKnown ∈ x.known ∨ .newAddress ∈ x.known ∨ .addressGone ∈ x.known
  demands x := x.done = true
  respected := ⟨.reportsMacAddresses, [.newAddress], true⟩
  broken := ⟨.reportsMacAddresses, [.askedWithKnown], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macAddressesAreReported.watch : Watch macAddressesAreReported where read := observe (handlings [.reportsMacAddresses])

/-! ## Relocation of the anchor -/

/-- If the UPF supports the relocation of the Ethernet PDU session anchor, the SMF may request it, during this procedure, to update its list of MAC addresses, with VLAN tags if any, by an Ethernet Context Information in a PFCP Session Modification Request. -/
abbrev addressesMayBeHandedOver : Rule (RequestOptionTaken [.ethernetContext]) where
  sources := [⟨"29.244", "5.13.6"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.session.establishes = false ∧ x.session.up.any (upHas · .anchorRelocation) = true
  demands x := x.taken = true
  respected := ⟨.ethernetContext, true, { up := some [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], request := [(254, ie 144 [1])], after := [] }⟩
  broken := ⟨.ethernetContext, false, { up := some [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], after := [] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def addressesMayBeHandedOver.watch : Watch addressesMayBeHandedOver where read := observe (requestOptions [.ethernetContext])

/-- The SMF sends Ethernet Context Information only in a PFCP Session Modification Request and only to a UPF that indicated support of the Ethernet PDU session anchor relocation. -/
abbrev handedOverAddressesNeedTheFeature : Rule (RequestOptionTaken [.ethernetContext]) where
  sources := [⟨"29.244", "5.13.6"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.taken = true
  demands x := x.session.establishes = false ∧ x.session.up.all (upHas · .anchorRelocation) = true
  respected := ⟨.ethernetContext, true, { up := some [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], request := [(254, ie 144 [1])], after := [] }⟩
  broken := ⟨.ethernetContext, true, { request := [(254, ie 144 [1])], after := [] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handedOverAddressesNeedTheFeature.watch : Watch handedOverAddressesNeedTheFeature where read := observe (requestOptions [.ethernetContext])

/-- When this information comes, the UPF considers these MAC addresses, and their VLAN tags, as associated to the PDU session. -/
abbrev handedOverAddressesAreAssociated : Rule (Handling [.associatesTheAddresses]) where
  sources := [⟨"29.244", "5.13.6"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.associatesTheAddresses, [], true⟩
  broken := ⟨.associatesTheAddresses, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handedOverAddressesAreAssociated.watch : Watch handedOverAddressesAreAssociated where read := observe (handlings [.associatesTheAddresses])

/-- The UPF may then assist in the update of the forwarding tables of the Ethernet switches in the DN. -/
abbrev switchesMayBeUpdated : Rule (Handling [.updatesTheSwitches]) where
  sources := [⟨"29.244", "5.13.6"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.updatesTheSwitches, [], true⟩
  broken := ⟨.updatesTheSwitches, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def switchesMayBeUpdated.watch : Watch switchesMayBeUpdated where read := observe (handlings [.updatesTheSwitches])

/-! ## VLAN tags -/

def tagsAllowed (s : PfcpStep) : List TagAllowed := match s.happens with
  | .acts _ (.checksTag x) => [x]
  | _ => []

/-- When there are allowed VLAN tags for a PDU session, its Ethernet packets are allowed only if their outer VLAN tag, the one closest to the source MAC address, is one of them. -/
abbrev onlyAllowedTagsPass : Rule TagAllowed where
  sources := [⟨"29.244", "5.13.7"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.allowed ≠ []
  demands x := x.passed = true → ∃ t ∈ x.outer, t ∈ x.allowed
  respected := ⟨[7, 8], some 7, true⟩
  broken := ⟨[7, 8], some 9, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyAllowedTagsPass.watch : Watch onlyAllowedTagsPass where read := observe tagsAllowed

/-- All the C-TAGs (134) or S-TAGs (135) in the Ethernet Packet Filters of these PDRs. -/
def GoalSeen.tags {goals : List RuleGoal} (x : GoalSeen goals) (type : Nat) : List Octets := x.ids.flatMap fun i => (ruleWith x.after 1 i).toList.flatMap fun p => (ethernetFilters x.after p).flatMap (·.contents type)

/-- The SMF decides whether the allowed VLAN tags, 16 at most, are C-TAGs or S-TAGs, and provisions them accordingly in the C-TAG or S-TAG of the Ethernet Packet Filters. -/
abbrev allowedTagsAreInTheFilters : Rule (GoalSeen [.allowedTags]) where
  sources := [⟨"29.244", "5.13.7"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => (ethernetFilters x.after p).any fun f => (bitOf x.value 1 1 && f.has 134) || (bitOf x.value 1 2 && f.has 135)) = true ∧ (bitOf x.value 1 1 = decide (x.tags 134 ≠ [])) ∧ (bitOf x.value 1 2 = decide (x.tags 135 ≠ [])) ∧ (typesIn ((x.tags 134).map fun o => (vlanOf o, []))).length ≤ 16 ∧ (typesIn ((x.tags 135).map fun o => (vlanOf o, []))).length ≤ 16
  respected := { goal := .allowedTags, ids := [1], value := [1], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 132 (ie 134 [4, 0, 7]))]⟩] }
  broken := { goal := .allowedTags, ids := [1], value := [2], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 132 (ie 134 [4, 0, 7]))]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowedTagsAreInTheFilters.watch : Watch allowedTagsAreInTheFilters where read := observe (goalsSeen [.allowedTags])

/-- The C-TAG and the S-TAG that a FAR inserts, at the end of its Outer Header Creation. -/
def insertedTags (far : SessionRule) : Option Octets × Option Octets := match (forwardingOf far).first 84 with
  | some o => let c := bitOf o 1 7; let s := bitOf o 1 8
    (if c then some ((o.drop (o.length - (if s then 6 else 3))).take 3) else none, if s then some (o.drop (o.length - 3)) else none)
  | none => (none, none)
/-- The downlink PDR matches the tags that the uplink FAR inserts, and removes them: 7 for one tag, 8 for two. -/
def handlesTags {goals : List RuleGoal} (x : GoalSeen goals) (far down : SessionRule) : Bool :=
  let (c, s) := insertedTags far
  let has (type : Nat) (tag : Option Octets) := tag.all fun t => (ethernetFilters x.after down).any fun f => (f.first type).any (vlanOf · == vlanOf t)
  c.isSome == bitOf x.value 1 1 && s.isSome == bitOf x.value 1 2 && has 134 c && has 135 s && (down.elements.first 95).any fun o => o.take 1 == [if c.isSome && s.isSome then 8 else 7]

/-- For VLAN handling, the SMF provisions an uplink FAR whose Outer Header Creation inserts a C-TAG, an S-TAG or both, and a downlink PDR whose Ethernet Packet Filter has the tags inserted in the uplink, and whose Outer Header Removal removes them. -/
abbrev vlanHandlingHasItsRules : Rule (GoalSeen [.vlanHandling]) where
  sources := [⟨"29.244", "5.13.7"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := (x.pdr 0).any (fun u => (farsOf x.after u).any fun f => (x.pdr 1).any (handlesTags x f)) = true
  respected := { goal := .vlanHandling, ids := [1, 2], value := [2], after := [⟨1, 1, [(2, ie 20 [0]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1] ++ ie 132 (ie 135 [4, 0, 7])), (95, [7])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1] ++ ie 84 [128, 0, 4, 0, 7])]⟩] }
  broken := { goal := .vlanHandling, ids := [1, 2], value := [2], after := [⟨1, 1, [(2, ie 20 [0]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1] ++ ie 132 (ie 135 [4, 0, 7]))]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [1] ++ ie 84 [128, 0, 4, 0, 7])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def vlanHandlingHasItsRules.watch : Watch vlanHandlingHasItsRules where read := observe (goalsSeen [.vlanHandling])

/-- For an Ethernet PDU session with both a list of allowed VLAN tags and VLAN handling information, the SMF provisions a downlink PDR with the S-TAG of the VLAN handling instructions and the allowed VLAN tag as C-TAG. -/
abbrev handledAndAllowedTagsGoTogether : Rule (GoalSeen [.vlanHandlingAndTags]) where
  sources := [⟨"29.244", "5.13.7"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => (ethernetFilters x.after p).any fun f => f.has 134 && f.has 135) = true
  respected := { goal := .vlanHandlingAndTags, ids := [1], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 132 (ie 134 [4, 0, 7] ++ ie 135 [4, 0, 9]))]⟩] }
  broken := { goal := .vlanHandlingAndTags, ids := [1], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 132 (ie 135 [4, 0, 9]))]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handledAndAllowedTagsGoTogether.watch : Watch handledAndAllowedTagsGoTogether where read := observe (goalsSeen [.vlanHandlingAndTags])

end FiveG.Pfcp
