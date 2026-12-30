import FiveG.Pfcp.RuleReading
import FiveG.Pfcp.DetectionRules
import FiveG.Pfcp.UsageRules

/-! Forwarding, buffering, QoS enforcement, multi-access and session reporting rules, a combined SGW/PGW, and rules that cannot be activated (29.244 5.2.1 for the treatment of packets, 5.2.3 to 5.2.9). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## What a FAR asks -/

/-- For the flags of the Apply Action with parameters: the octet and bit of the flag, and the type of the parameters in the FAR: FORW and Forwarding Parameters, DUPL and Duplicating Parameters, DFRT and Redundant Transmission Forwarding Parameters, FSSM and MBS Multicast Parameters, MBSU and MBS Unicast Parameters. -/
def actionParameters : List (Nat × Nat × Nat) := [(1, 2, 4), (1, 5, 5), (1, 8, 270), (2, 4, 301), (2, 5, 302)]

/-- A FAR that asks to forward, to duplicate, to duplicate for redundant transmission, or to forward MBS session data by multicast or unicast transport has the parameters for it: the Forwarding, Duplicating or Redundant Transmission Forwarding Parameters, the MBS Multicast or Unicast Parameters. -/
abbrev actionsHaveTheirParameters : Rule (RuleAsked 3) where
  sources := [⟨"29.244", "5.2.3.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := (actionParameters.all fun t => !(x.given.rule.first 44).any (bitOf · t.1 t.2.1) || x.given.rule.has t.2.2) = true
  respected := ⟨{ sent := [(44, [2, 0]), (4, ie 42 [0])], rule := [(44, [2, 0]), (4, ie 42 [0])] }⟩
  broken := ⟨{ sent := [(44, [16, 0])], rule := [(44, [16, 0])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def actionsHaveTheirParameters.watch : Watch actionsHaveTheirParameters where read := observe (rulesAsked 3)

/-- Forwarding, buffering and duplicating parameters may remain configured in the FAR whatever its Apply Action says. -/
abbrev parametersMayStay : Rule (RuleAsked 3) where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := [(1, 2), (1, 3), (1, 5)].any (fun t => !(x.given.rule.first 44).any (bitOf · t.1 t.2)) = true
  demands x := [(1, 2, 4), (1, 3, 88), (1, 5, 5)].any (fun t => !(x.given.rule.first 44).any (bitOf · t.1 t.2.1) && x.given.rule.has t.2.2) = true
  respected := ⟨{ created := false, sent := [(44, [4, 0])], rule := [(44, [4, 0]), (4, ie 42 [0])] }⟩
  broken := ⟨{ sent := [(44, [2, 0]), (4, ie 42 [0])], rule := [(44, [2, 0]), (4, ie 42 [0])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def parametersMayStay.watch : Watch parametersMayStay where read := observe (rulesAsked 3)

/-- What a FAR may ask or have. The first ones are the flags of the Apply Action: DROP, FORW, FSSM, MBSU, BUFF, NOCP, DDPN, BDPN, DUPL, IPMA, IPMD, DFRT, EDRT. `bufferingRule`: it names a BAR. `headerEnrichment`, `headerHandling`, `linkedEndpoint`: a Header Enrichment, a Header Handling Control Rule, a Linked Traffic Endpoint ID.
From: 29.244 5.2.3.1, 29.244 5.2.4.1 -/
inductive FarOption where
  | drop
  | forward
  | multicast
  | unicast
  | buffer
  | notifyFirst
  | notifyDiscarded
  | notifyBuffered
  | duplicate
  | acceptJoin
  | denyJoin
  | redundantCopies
  | noRedundantCopies
  | bufferingRule
  | headerEnrichment
  | headerHandling
  | linkedEndpoint
deriving DecidableEq
def FarOption.all : List FarOption := [.drop, .forward, .multicast, .unicast, .buffer, .notifyFirst, .notifyDiscarded, .notifyBuffered, .duplicate, .acceptJoin, .denyJoin, .redundantCopies, .noRedundantCopies, .bufferingRule, .headerEnrichment, .headerHandling, .linkedEndpoint]
def FarOption.taken (o : FarOption) (g : RuleGiven) : Bool :=
  let flag (k b : Nat) := (g.sent.first 44).any (bitOf · k b)
  let forwarding := g.sent.inside 4 ++ g.sent.inside 11
  match o with
  | .drop => flag 1 1 | .forward => flag 1 2 | .multicast => flag 2 4 | .unicast => flag 2 5 | .buffer => flag 1 3 | .notifyFirst => flag 1 4 | .notifyDiscarded => flag 2 3 | .notifyBuffered => flag 2 2
  | .duplicate => flag 1 5 | .acceptJoin => flag 1 6 | .denyJoin => flag 1 7 | .redundantCopies => flag 1 8 | .noRedundantCopies => flag 2 1
  | .bufferingRule => g.sent.has 88 | .headerEnrichment => forwarding.has 98 | .headerHandling => forwarding.has 361 | .linkedEndpoint => forwarding.has 131
/-- What needs a feature of the UP function: DDPN and BDPN need DDDS, the Header Enrichment HEEU, the Header Handling Control Rule USHPH, the Linked Traffic Endpoint ID PDIU. -/
def FarOption.isOpen (o : FarOption) (g : RuleGiven) : Bool := match o with
  | .notifyDiscarded | .notifyBuffered => g.supports .dropNotification
  | .headerEnrichment => g.supports .headerEnrichment
  | .headerHandling => g.supports .headerHandling
  | .linkedEndpoint => g.supports .pdiOptimization
  | _ => true
/-- The other actions with which an action may be asked for: NOCP and BDPN with BUFF, DFRT and EDRT with FORW, DDPN with DROP or BUFF, DUPL with DROP, FORW, BUFF or NOCP. -/
def FarOption.fits (o : FarOption) (g : RuleGiven) : Bool :=
  let flag (b : Nat) := (g.sent.first 44).any (bitOf · 1 b)
  match o with
  | .notifyFirst | .notifyBuffered => flag 3
  | .redundantCopies | .noRedundantCopies => flag 2
  | .notifyDiscarded => flag 1 || flag 3
  | .duplicate => flag 1 || flag 2 || flag 3 || flag 4
  | _ => true
def farOptions : PfcpStep → List (OptionTaken FarOption) := optionsTaken 3 FarOption.all FarOption.taken

/-- With the flags of the Apply Action, the CP function may ask the UP function to drop, forward or buffer packets, to forward MBS session data by multicast or unicast transport, to notify it about the first downlink packet buffered, or, if DDDS is supported, about the first one discarded or buffered for each service data flow, to duplicate packets, to accept or deny requests to join an IP multicast group, to duplicate packets for redundant transmission and to eliminate such duplicates. It may ask for a notification of the first packet buffered only when it asks to buffer, for redundant transmission or elimination only when it asks to forward, for a notification of the first packet discarded with dropping or buffering, and for duplication with dropping, forwarding, buffering or a notification. The FAR may name a BAR; it may have header enrichment information if the UP function supports HEEU, Header Handling Control Rules if it supports USHPH, and a Linked Traffic Endpoint ID if it supports the PDI Optimization. -/
abbrev farMayAsk : Rule (OptionTaken FarOption) where
  sources := [⟨"29.244", "5.2.3.1"⟩, ⟨"29.244", "5.2.4.1"⟩, ⟨"29.244", "5.28.1"⟩, ⟨"29.244", "5.34.2.2"⟩, ⟨"29.244", "5.41.1"⟩, ⟨"29.244", "8.2.26"⟩, ⟨"23.501", "5.8.2.19.2"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.option.isOpen x.given = true ∧ x.option.fits x.given = true
  demands x := x.taken = true
  respected := ⟨.buffer, true, { sent := [(44, [4, 0])], rule := [(44, [4, 0])] }⟩
  broken := ⟨.notifyFirst, false, { sent := [(44, [4, 0])], rule := [(44, [4, 0])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def farMayAsk.watch : Watch farMayAsk where read := observe farOptions

/-- The CP function sets DDPN or BDPN only if the UP function supports the DDDS feature, and gives header enrichment information, a Header Handling Control Rule or a Linked Traffic Endpoint ID only if it supports HEEU, USHPH or the PDI Optimization. -/
abbrev farOptionsNeedTheirFeature : Rule (OptionTaken FarOption) where
  sources := [⟨"29.244", "5.2.3.1"⟩, ⟨"29.244", "5.28.1"⟩, ⟨"29.244", "5.41.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.taken = true
  demands x := x.option.isOpen x.given = true
  respected := ⟨.buffer, true, { sent := [(44, [4, 0])], rule := [(44, [4, 0])] }⟩
  broken := ⟨.notifyBuffered, true, { sent := [(44, [4, 2])], rule := [(44, [4, 2])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def farOptionsNeedTheirFeature.watch : Watch farOptionsNeedTheirFeature where read := observe farOptions

/-- The CP function may ask to duplicate packets that are to be dropped, forwarded or buffered; and it may ask to forward packets and also to duplicate them for redundant transmission, or to eliminate the duplicates used for it. -/
abbrev actionsMayBeCombined : Rule (RuleAsked 3) where
  sources := [⟨"29.244", "5.2.3.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.given.sent.has 44 = true
  demands x := (x.given.sent.first 44).any (fun o => bitOf o 1 5 && (bitOf o 1 1 || bitOf o 1 2 || bitOf o 1 3) || bitOf o 1 2 && (bitOf o 1 8 || bitOf o 2 1)) = true
  respected := ⟨{ sent := [(44, [18, 0]), (4, ie 42 [0]), (5, ie 42 [4]), (88, [1])], rule := [(44, [18, 0]), (4, ie 42 [0]), (5, ie 42 [4]), (88, [1])] }⟩
  broken := ⟨{ sent := [(44, [2, 0])], rule := [(44, [2, 0])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def actionsMayBeCombined.watch : Watch actionsMayBeCombined where read := observe (rulesAsked 3)

/-- The contents of the Apply Action of the FARs. -/
def actionsOf (rules : List SessionRule) : List (Option Octets) := (rules.filter (·.kind == 3)).map (·.elements.first 44)

/-- A modification of an Ethernet, multi-access session that uses at once all that the rules on whole sessions allow: it updates a Traffic Endpoint, changes a marking and names a predefined URR; two FARs with one BAR, two MARs with the same FARs, one QER for both directions, two URRs linked to a third. -/
def everyOptionAtOnce : SessionAsked := {
  request := [(129, ie 131 [4] ++ ie 22 [98]), (10, ie 108 [0, 0, 0, 1] ++ ie 11 (ie 30 [48, 252])), (9, ie 56 [0, 1] ++ ie 81 [128, 0, 0, 1])]
  before := [⟨127, 4, [(21, [1, 0, 0, 0, 1, 10, 0, 0, 2]), (22, [97])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 137 [1] ++ ie 30 [40, 252]), (88, [1])]⟩]
  after := [⟨127, 4, [(21, [1, 0, 0, 0, 1, 10, 0, 0, 2]), (22, [98])]⟩, ⟨1, 1, [(2, ie 20 [0] ++ ie 131 [4] ++ ie 132 (ie 136 [8, 6])), (108, [0, 0, 0, 1]), (81, [128, 0, 0, 1]), (109, [0, 0, 0, 1])]⟩,
    ⟨1, 2, [(2, ie 20 [1] ++ ie 142 [1] ++ ie 24 [97]), (170, [0, 1]), (109, [0, 0, 0, 1])]⟩, ⟨1, 3, [(2, ie 20 [1] ++ ie 142 [1]), (170, [0, 2]), (81, [0, 0, 0, 1])]⟩,
    ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 137 [1] ++ ie 30 [48, 252]), (88, [1])]⟩, ⟨3, 2, [(44, [12, 0]), (88, [1])]⟩, ⟨85, 1, []⟩, ⟨7, 1, [(25, [0])]⟩,
    ⟨165, 1, [(171, [0]), (172, [1]), (166, ie 108 [0, 0, 0, 1]), (167, ie 108 [0, 0, 0, 2])]⟩, ⟨165, 2, [(171, [1]), (172, [1]), (166, ie 108 [0, 0, 0, 1]), (167, ie 108 [0, 0, 0, 2])]⟩,
    ⟨6, 1, [(62, [2]), (37, [128, 0, 0]), (82, [0, 0, 0, 9])]⟩, ⟨6, 2, [(62, [2]), (37, [128, 0, 0]), (82, [0, 0, 0, 9])]⟩, ⟨6, 9, [(62, [2]), (37, [2, 0, 0])]⟩] }

/-- A PFCP session may have several FARs, with different flags in their Apply Action, for example to forward the downlink packets of some PDRs and buffer those of others. -/
abbrev farsMayDiffer : Rule SessionAsked where
  sources := [⟨"29.244", "5.2.3.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := actionsOf x.after ≠ []
  demands x := someTwo (· != ·) (actionsOf x.after) = true
  respected := everyOptionAtOnce
  broken := { after := [⟨3, 1, [(44, [2, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def farsMayDiffer.watch : Watch farsMayDiffer where read := observe sessionsAsked

/-- When the FAR has header enrichment information, the UP function uses it to enrich the header of the uplink traffic. -/
abbrev headerShouldBeEnriched : Rule (Handling [.enrichesTheHeader]) where
  sources := [⟨"29.244", "5.2.3.1"⟩]
  strength := .should
  actors := ["UP function"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.enrichesTheHeader, [], true⟩
  broken := ⟨.enrichesTheHeader, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def headerShouldBeEnriched.watch : Watch headerShouldBeEnriched where read := observe (handlings [.enrichesTheHeader])

/-! ## What the UP function does with packets -/

/-- The flag of the Apply Action for each treatment. -/
def Treatment.place : Treatment → Nat × Nat
  | .drops => (1, 1) | .forwards => (1, 2) | .buffers => (1, 3) | .duplicates => (1, 5) | .acceptsJoin => (1, 6) | .deniesJoin => (1, 7)
  | .copiesForRedundancy => (1, 8) | .eliminatesCopies => (2, 1) | .multicasts => (2, 4) | .replicates => (2, 5)
def Treatment.all : List Treatment := [.drops, .forwards, .buffers, .duplicates, .acceptsJoin, .deniesJoin, .copiesForRedundancy, .eliminatesCopies, .multicasts, .replicates]
def packetsTreated (s : PfcpStep) : List PacketTreated := match s.happens with
  | .acts _ (.treatsPacket x) => [x]
  | _ => []
/-- What the flags ask; a packet to be buffered may be discarded, when the time or the number of packets for buffering is exceeded. -/
def PacketTreated.follows (x : PacketTreated) : Bool :=
  let asked := Treatment.all.filter fun t => bitOf x.asked t.place.1 t.place.2
  let is (l : List Treatment) := Treatment.all.all fun t => l.contains t == x.treatments.contains t
  is asked || asked.contains .buffers && is (.drops :: asked.filter (· != .buffers))

/-- The UP function treats a packet as the Apply Action of the FAR says: forward, duplicate, drop, buffer, accept or deny a request to join an IP multicast group, forward or replicate MBS session data, duplicate for redundant transmission or eliminate such duplicates. It uses the forwarding, buffering or duplicating parameters when the Apply Action asks to forward, buffer or duplicate, whatever parameters the FAR still has. -/
abbrev packetsAreTreatedAsTheFarSays : Rule PacketTreated where
  sources := [⟨"29.244", "5.2.1"⟩, ⟨"29.244", "5.2.3.1"⟩, ⟨"29.244", "5.13.1"⟩, ⟨"29.244", "5.24.2.3"⟩, ⟨"29.244", "5.24.2.4"⟩, ⟨"29.244", "8.2.26"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.follows = true ∧ x.forwarding = bitOf x.asked 1 2 ∧ x.buffering = bitOf x.asked 1 3 ∧ x.duplicating = bitOf x.asked 1 5
  respected := { asked := [18, 0], treatments := [.duplicates, .forwards], forwarding := true, duplicating := true }
  broken := { asked := [4, 0], treatments := [.forwards], forwarding := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetsAreTreatedAsTheFarSays.watch : Watch packetsAreTreatedAsTheFarSays where read := observe packetsTreated

def downlinkArrivals (s : PfcpStep) : List DownlinkArrival := match s.happens with
  | .acts _ (.seesArrival x) => [x]
  | _ => []
/-- The UP function has to notify the CP function about the packet. -/
def DownlinkArrival.calls (x : DownlinkArrival) : Bool :=
  if x.flag != .nocp then x.firstOfService else if x.durationRuns then x.extendedPolicy && x.firstOfFlow else if x.epc then x.firstOfFar else x.firstOfFlow

/-- With NOCP, the UP function notifies the CP function about the first downlink packet for a FAR in EPC, and about the first one for each QoS flow of a FAR in 5GC; with DDPN and BDPN, about the first one discarded or buffered for each service data flow. While a DL Buffering Duration runs, it sends no further notification for NOCP, unless the BAR has EDBN set to 1: then it notifies the first packet buffered for each QoS flow of the FAR. -/
abbrev firstPacketIsNotified : Rule DownlinkArrival where
  sources := [⟨"29.244", "5.2.3.1"⟩, ⟨"29.244", "5.2.4.1"⟩, ⟨"29.244", "5.2.4.2"⟩, ⟨"29.244", "5.28.1"⟩, ⟨"29.244", "5.34.2.3"⟩, ⟨"29.244", "7.5.4.11"⟩, ⟨"29.244", "7.5.9.2"⟩, ⟨"29.244", "8.2.26"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.flag = .nocp ∨ x.durationRuns = false
  demands x := x.notified = x.calls
  respected := { flag := .nocp, firstOfFar := false, firstOfFlow := true, firstOfService := true, notified := true }
  broken := { flag := .nocp, firstOfFar := false, firstOfFlow := true, firstOfService := true, durationRuns := true, notified := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstPacketIsNotified.watch : Watch firstPacketIsNotified where read := observe downlinkArrivals

/-- A Downlink Data Report that a UP function sends. `reported`: the PDR IDs in it; `own`: those of the session. `sizeAsked`: a BAR of the session has RDSI set to 1 in the MT-EDT or MT-SDT Control Information. `size`: the report has the DL Data Packets Size, by itself or in a Downlink Data Service Information.
From: 29.244 5.2.3.1, 29.244 5.2.4.1 -/
structure DownlinkReported where
  reported : List Nat
  own : List Nat
  sizeAsked : Bool := false
  size : Bool := false
deriving DecidableEq
def downlinkReported (s : PfcpStep) : List DownlinkReported := match s.happens with
  | .passes m _ => if !(m.message.is .sessionReportRequest) || !m.message.all.bit 39 1 then [] else
    (s.before.contentFor m).toList.map fun c =>
      let r := m.message.all.inside 83
      { reported := (r.contents 56).map number, own := (pdrsIn c.rules).map (·.id)
        sizeAsked := c.rules.any fun b => b.kind == 85 && (b.elements.bit 249 1 || b.elements.bit 347 1)
        size := r.has 250 || (r.contents 45).any (bitOf · 1 3) }
  | _ => []

/-- The PFCP Session Report Request about a downlink packet has a Downlink Data Report that identifies the PDRs for which such packets were received. -/
abbrev downlinkReportNamesItsPdrs : Rule DownlinkReported where
  sources := [⟨"29.244", "5.2.3.1"⟩, ⟨"29.244", "5.28.1"⟩, ⟨"29.244", "5.34.2.3"⟩, ⟨"23.501", "5.8.2.19.2"⟩, ⟨"23.501", "5.8.5.15"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.reported ≠ [] ∧ ∀ i ∈ x.reported, i ∈ x.own
  respected := { reported := [2], own := [1, 2] }
  broken := { reported := [], own := [1, 2] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def downlinkReportNamesItsPdrs.watch : Watch downlinkReportNamesItsPdrs where read := observe downlinkReported

/-- When the BAR has an MT-EDT Control Information, or an MT-SDT Control Information, that asks for it, the UP function reports the sum of the DL Data Packets Size in its Downlink Data Report. -/
abbrev packetSizesAreReported : Rule DownlinkReported where
  sources := [⟨"29.244", "5.2.4.1"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.sizeAsked = true
  demands x := x.size = true
  respected := { reported := [2], own := [1, 2], sizeAsked := true, size := true }
  broken := { reported := [2], own := [1, 2], sizeAsked := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetSizesAreReported.watch : Watch packetSizesAreReported where read := observe downlinkReported

/-- The Downlink Data Service Information in a Downlink Data Report. `reported`: the PDR IDs of the report. `services`: each Downlink Data Service Information. `sizePerFlow`: a BAR of the session has RDSI set to 1 in the MT-SDT Control Information.
From: 29.244 7.5.8.2 -/
structure ServiceInformationReported where
  reported : List Nat
  services : List Octets := []
  sizePerFlow : Bool := false
deriving DecidableEq
def serviceInformationReported (s : PfcpStep) : List ServiceInformationReported := match s.happens with
  | .passes m _ => if !(m.message.is .sessionReportRequest) || !m.message.all.bit 39 1 then [] else
    (s.before.contentFor m).toList.map fun c =>
      let r := m.message.all.inside 83
      { reported := (r.contents 56).map number, services := r.contents 45, sizePerFlow := c.rules.any fun b => b.kind == 85 && b.elements.bit 347 1 }
  | _ => []

/-- When the MT-SDT Control Information of the BAR asks for it, the UPF reports the sum of the DL Data Packets Size for each QoS flow: each Downlink Data Service Information has the QFI and the size for it. -/
abbrev sizesAreReportedForEachFlow : Rule ServiceInformationReported where
  sources := [⟨"29.244", "5.2.4.1"⟩, ⟨"29.244", "7.5.8.2"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.sizePerFlow = true
  demands x := x.services ≠ [] ∧ x.services.all (fun o => bitOf o 1 2 && bitOf o 1 3) = true
  respected := { reported := [2], services := [[6, 5, 4, 0]], sizePerFlow := true }
  broken := { reported := [2], services := [[4, 4, 0]], sizePerFlow := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sizesAreReportedForEachFlow.watch : Watch sizesAreReportedForEachFlow where read := observe serviceInformationReported

/-- A Downlink Data Report with Downlink Data Service Information has as many of them as PDR IDs. -/
abbrev oneServiceInformationForEachPdr : Rule ServiceInformationReported where
  sources := [⟨"29.244", "7.5.8.2"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.services ≠ []
  demands x := x.services.length = x.reported.length
  respected := { reported := [2, 3], services := [[2, 5], [2, 6]] }
  broken := { reported := [2, 3], services := [[2, 5]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneServiceInformationForEachPdr.watch : Watch oneServiceInformationForEachPdr where read := observe serviceInformationReported

/-- With several PDR IDs in a Downlink Data Report, the Downlink Data Service Information of each is at the same place in the order as its PDR ID. -/
abbrev serviceInformationFollowsItsPdr : Rule (Handling [.ordersTheServiceInformation]) where
  sources := [⟨"29.244", "7.5.8.2"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := .severalPdrsReported ∈ x.known
  demands x := x.done = true
  respected := ⟨.ordersTheServiceInformation, [.severalPdrsReported], true⟩
  broken := ⟨.ordersTheServiceInformation, [.severalPdrsReported], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceInformationFollowsItsPdr.watch : Watch serviceInformationFollowsItsPdr where read := observe (handlings [.ordersTheServiceInformation])

/-- With Paging Policy Differentiation, for a session of an IP type, the UP function copies into the Paging Policy Indication, for each PDR and each packet that triggers a Downlink Data Notification, the DSCP that the inner IP packet has in its TOS or TC. -/
abbrev pagingPolicyCopiesTheDscp : Rule (Handling [.copiesTheDscpIntoThePpi]) where
  sources := [⟨"29.244", "7.5.8.2"⟩, ⟨"29.244", "8.2.27"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := .pagedByPolicy ∈ x.known
  demands x := x.done = true
  respected := ⟨.copiesTheDscpIntoThePpi, [.pagedByPolicy], true⟩
  broken := ⟨.copiesTheDscpIntoThePpi, [.pagedByPolicy], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingPolicyCopiesTheDscp.watch : Watch pagingPolicyCopiesTheDscp where read := observe (handlings [.copiesTheDscpIntoThePpi])

/-! ## Buffering -/

/-- What a BAR may have. `notificationDelay`: the Downlink Data Notification Delay; `duration`, `suggestedCount`: the DL Buffering Duration and the DL Buffering Suggested Packet Count; `bufferedPackets`: the Suggested Buffering Packets Count; `earlyData`, `smallData`: the MT-EDT and MT-SDT Control Information; `extendedPolicy`: the Extended DL Buffering Notification Policy.
From: 29.244 5.2.4.1, 29.244 5.2.4.2 -/
inductive BarOption where
  | notificationDelay
  | duration
  | suggestedCount
  | bufferedPackets
  | earlyData
  | smallData
  | extendedPolicy
deriving DecidableEq
def BarOption.all : List BarOption := [.notificationDelay, .duration, .suggestedCount, .bufferedPackets, .earlyData, .smallData, .extendedPolicy]
def BarOption.taken (o : BarOption) (g : RuleGiven) : Bool := g.sent.has (match o with | .notificationDelay => 46 | .duration => 47 | .suggestedCount => 48 | .bufferedPackets => 140 | .earlyData => 249 | .smallData => 347 | .extendedPolicy => 346)
/-- When the option is open. The DL Buffering Duration goes in a PFCP Session Report Response with DLBD, and in a PFCP Session Modification Request with DBDM; the Suggested Packet Count in the former, and in the latter with DBDM. -/
def BarOption.isOpen (o : BarOption) (g : RuleGiven) : Bool := match o with
  | .notificationDelay => g.epc && g.supports .notificationDelay
  | .duration => g.carrier == .sessionReportResponse && g.supports .bufferingDuration || g.carrier == .sessionModificationRequest && g.supports .bufferingInModification
  | .suggestedCount => g.carrier == .sessionReportResponse || g.carrier == .sessionModificationRequest && g.supports .bufferingInModification
  | .bufferedPackets => g.supports .packetBuffering
  | .earlyData => g.on.contains .sxa && g.supports .earlyData && g.carrier != .sessionReportResponse
  | .smallData => g.fiveG && g.supports .smallData && g.carrier != .sessionReportResponse
  | .extendedPolicy => g.supports .extendedNotification && g.rule.has 47
def barOptions : PfcpStep → List (OptionTaken BarOption) := optionsTaken 85 BarOption.all BarOption.taken

/-- The CP function may give and change in a BAR: for EPC, a Downlink Data Notification Delay, if the UP function supports it; the DL Buffering Duration, in a PFCP Session Report Response with DLBD, in a Modification Request with DBDM, and with it an Extended DL Buffering Notification Policy if EDBNC is supported; the DL Buffering Suggested Packet Count, in a Report Response, and in a Modification Request with DBDM; the Suggested Buffering Packets Count with UDBC, when the BAR is created, modified, or in a Report Response; the MT-EDT Control Information for an SGW-U with MT-EDT, and the MT-SDT Control Information for a UPF with MT-SDT, when it is created and modified. -/
abbrev barMayHave : Rule (OptionTaken BarOption) where
  sources := [⟨"29.244", "5.2.4.1"⟩, ⟨"29.244", "5.2.4.2"⟩, ⟨"29.244", "5.28.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.option.isOpen x.given = true
  demands x := x.taken = true
  respected := ⟨.suggestedCount, true, { carrier := .sessionReportResponse, created := false, sent := [(48, [9])], rule := [(48, [9])] }⟩
  broken := ⟨.suggestedCount, false, { carrier := .sessionReportResponse, created := false, sent := [], rule := [] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barMayHave.watch : Watch barMayHave where read := observe barOptions

/-- The CP function gives these parameters of a BAR only in the messages and with the features of the UP function for which they are defined: the Downlink Data Notification Delay only for EPC with DDND, the DL Buffering Duration only with DLBD in a PFCP Session Report Response and with DBDM in a Modification Request, the DL Buffering Suggested Packet Count in a Modification Request only with DBDM, the Suggested Buffering Packets Count only with UDBC, the MT-EDT and MT-SDT Control Information only with these features, and the Extended DL Buffering Notification Policy only with EDBNC and together with a DL Buffering Duration. -/
abbrev barOptionsNeedTheirCondition : Rule (OptionTaken BarOption) where
  sources := [⟨"29.244", "5.2.4.1"⟩, ⟨"29.244", "5.2.4.2"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.taken = true
  demands x := x.option.isOpen x.given = true
  respected := ⟨.suggestedCount, true, { carrier := .sessionReportResponse, created := false, sent := [(48, [9])], rule := [(48, [9])] }⟩
  broken := ⟨.bufferedPackets, true, { sent := [(140, [9])], rule := [(140, [9])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barOptionsNeedTheirCondition.watch : Watch barOptionsNeedTheirCondition where read := observe barOptions

/-- At most one BAR is created for a PFCP session. -/
abbrev atMostOneBar : Rule SessionAsked where
  sources := [⟨"29.244", "5.2.4.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.after.any (·.kind == 85) = true
  demands x := (x.after.filter (·.kind == 85)).length = 1
  respected := { after := [⟨3, 1, [(44, [4, 0]), (88, [1])]⟩, ⟨3, 2, [(44, [4, 0]), (88, [1])]⟩, ⟨85, 1, []⟩] }
  broken := { after := [⟨3, 1, [(44, [4, 0]), (88, [1])]⟩, ⟨85, 1, []⟩, ⟨85, 2, []⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atMostOneBar.watch : Watch atMostOneBar where read := observe sessionsAsked

/-- The same BAR may be associated with all the FARs of a PFCP session, so that all its service data flows share one buffer. -/
abbrev barMayServeAllFars : Rule SessionAsked where
  sources := [⟨"29.244", "5.2.4.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.after.any (·.kind == 85) = true
  demands x := 2 ≤ (x.after.filter (·.kind == 3)).length ∧ ∀ b ∈ x.after, b.kind = 85 → ∀ f ∈ x.after, f.kind = 3 → (f.elements.contents 88).map number = [b.id]
  respected := { after := [⟨3, 1, [(44, [4, 0]), (88, [1])]⟩, ⟨3, 2, [(44, [4, 0]), (88, [1])]⟩, ⟨85, 1, []⟩] }
  broken := { after := [⟨3, 1, [(44, [4, 0]), (88, [1])]⟩, ⟨3, 2, [(44, [2, 0])]⟩, ⟨85, 1, []⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def barMayServeAllFars.watch : Watch barMayServeAllFars where read := observe sessionsAsked

def notificationsDelayed (s : PfcpStep) : List NotificationDelayed := match s.happens with
  | .acts _ (.delaysNotification x) => [x]
  | _ => []

/-- With a Downlink Data Notification Delay, the UP function sends the PFCP Session Report Request only after this delay from the downlink data packet. -/
abbrev notificationWaitsForTheDelay : Rule NotificationDelayed where
  sources := [⟨"29.244", "5.2.4.2"⟩, ⟨"29.244", "7.5.2.6"⟩, ⟨"29.244", "7.5.4.11"⟩, ⟨"29.244", "7.5.9.2"⟩, ⟨"29.244", "8.2.28"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.delay ≤ x.waited
  respected := ⟨100, 104⟩
  broken := ⟨100, 20⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notificationWaitsForTheDelay.watch : Watch notificationWaitsForTheDelay where read := observe notificationsDelayed

/-- When the BAR has a Suggested Buffering Packets Count, the UP function discards the packets that come beyond it. Nothing is asked here for the packets within it: their number is only suggested. -/
abbrev excessPacketsAreDiscarded : Rule (Handling [.discardsBeyondTheSuggestedCount]) where
  sources := [⟨"29.244", "7.5.2.6"⟩, ⟨"29.244", "7.5.4.11"⟩, ⟨"29.244", "7.5.9.2"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := .moreThanTheSuggestedCount ∈ x.known
  demands x := x.done = true
  respected := ⟨.discardsBeyondTheSuggestedCount, [.moreThanTheSuggestedCount], true⟩
  broken := ⟨.discardsBeyondTheSuggestedCount, [.moreThanTheSuggestedCount], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excessPacketsAreDiscarded.watch : Watch excessPacketsAreDiscarded where read := observe (handlings [.discardsBeyondTheSuggestedCount])

/-- When the UP function has these duties for buffering. -/
def bufferingDuties : List (RuleDeed × List Circumstance) := [(.deletesTheBufferingParameters, [.extendedBufferingEnds]), (.stopsBuffering, [.newInstruction]), (.keepsTheBufferedPackets, [.newInstruction])]

/-- When extended buffering ends, the UP function stops applying the DL Buffering Duration and the DL Buffering Suggested Packet Count, and deletes them from the BAR without being asked. When a new instruction comes from the CP function, it stops buffering, and either drops or forwards the packets buffered, but does not keep them. -/
abbrev bufferingEnds : Rule (Handling [.deletesTheBufferingParameters, .stopsBuffering, .keepsTheBufferedPackets]) where
  sources := [⟨"29.244", "5.2.4.2"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.calledFor bufferingDuties = true
  demands x := x.done = decide (x.deed ≠ .keepsTheBufferedPackets)
  respected := ⟨.stopsBuffering, [.newInstruction], true⟩
  broken := ⟨.keepsTheBufferedPackets, [.newInstruction], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferingEnds.watch : Watch bufferingEnds where read := observe (handlings [.deletesTheBufferingParameters, .stopsBuffering, .keepsTheBufferedPackets])

/-- When the UP function can be configured with extended buffering, the AMF, MME or SGSN asks for it, and the CP function wishes further reports for data of other QoS flows or bearers, it may keep the extended buffering time for itself, without provisioning it, and go on setting NOCP to 1. If it did, and the user plane connection is still not established when this time expires, it may ask with DROBU to drop the buffered data. -/
abbrev cpMayKeepTheBufferingTime : Rule (Handling [.keepsTheBufferingTime, .asksToDropTheBuffer]) where
  sources := [⟨"29.244", "5.2.4.3"⟩, ⟨"29.244", "7.5.4.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := if x.deed = .keepsTheBufferingTime then .upBuffersForLong ∈ x.known ∧ .longBufferingAsked ∈ x.known ∧ .wantsFurtherReports ∈ x.known else .keptTheTime ∈ x.known ∧ .stillNoConnection ∈ x.known
  demands x := x.done = true
  respected := ⟨.keepsTheBufferingTime, [.upBuffersForLong, .longBufferingAsked, .wantsFurtherReports], true⟩
  broken := ⟨.asksToDropTheBuffer, [.keptTheTime, .stillNoConnection], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpMayKeepTheBufferingTime.watch : Watch cpMayKeepTheBufferingTime where read := observe (handlings [.keepsTheBufferingTime, .asksToDropTheBuffer])

/-! ## QoS enforcement -/

/-- To have QoS enforced for user plane traffic, the CP function provisions QERs for the PFCP session. -/
abbrev qosNeedsAQer : Rule (GoalSeen [.qosEnforced]) where
  sources := [⟨"29.244", "5.2.5.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.eachQer (fun _ => true) = true
  respected := { goal := .qosEnforced, ids := [1], after := [⟨1, 1, [(109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0])]⟩] }
  broken := { goal := .qosEnforced, ids := [1], after := [⟨1, 1, []⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosNeedsAQer.watch : Watch qosNeedsAQer where read := observe (goalsSeen [.qosEnforced])

/-- What a QER may ask. `flowMarking`, `serviceClass`: a DL Flow Level Marking with the ToS or Traffic Class, or with the Service Class Indicator. `reflective`: the Reflective QoS Indication set to 1. `rateStatus`: a Packet Rate Status; `statusReport`: the flag RCSR of the QER Control Indications.
From: 29.244 5.2.5.2, 29.244 5.4.15.2 -/
inductive QerOption where
  | gating
  | maximumBitRate
  | guaranteedBitRate
  | packetRate
  | flowMarking
  | serviceClass
  | reflective
  | rateStatus
  | statusReport
deriving DecidableEq
def QerOption.all : List QerOption := [.gating, .maximumBitRate, .guaranteedBitRate, .packetRate, .flowMarking, .serviceClass, .reflective, .rateStatus, .statusReport]
def QerOption.taken (o : QerOption) (g : RuleGiven) : Bool := match o with
  | .gating => g.sent.has 25 | .maximumBitRate => g.sent.has 26 | .guaranteedBitRate => g.sent.has 27 | .packetRate => g.sent.has 94
  | .flowMarking => g.sent.bit 97 1 | .serviceClass => g.sent.bit 97 2 | .reflective => g.sent.bit 123 1 | .rateStatus => g.sent.has 193 | .statusReport => g.sent.bit 251 1
/-- Reflective QoS is for 5GC; the marking of applications by a TDF and the Service Class Indicator for the GERAN are for EPC; the packet rate is enforced over Sxb and N4, and its status goes with it. -/
def QerOption.isOpen (o : QerOption) (g : RuleGiven) : Bool := match o with
  | .reflective => g.fiveG
  | .serviceClass | .flowMarking => g.epc
  | .packetRate => g.fiveG || g.on.contains .sxb
  | .rateStatus | .statusReport => (g.fiveG || g.on.contains .sxb) && g.rule.has 94
  | _ => true
def qerOptions : PfcpStep → List (OptionTaken QerOption) := optionsTaken 7 QerOption.all QerOption.taken

/-- In a QER, the CP function may ask for gating control, for MBR, GBR or packet rate enforcement, for DL flow level marking for application detection, for Service Class Indicator marking, and for 5GC for reflective QoS. A QER with a Packet Rate, over Sxb or N4, may also have a Packet Rate Status and the flag RCSR. -/
abbrev qerMayAsk : Rule (OptionTaken QerOption) where
  sources := [⟨"29.244", "5.2.5.2"⟩, ⟨"29.244", "5.4.15.2"⟩, ⟨"29.244", "7.5.2.5"⟩, ⟨"29.244", "7.5.4.5"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.option.isOpen x.given = true
  demands x := x.taken = true
  respected := ⟨.gating, true, { sent := [(25, [0]), (26, [0, 0, 0, 0, 9, 0, 0, 0, 0, 9])], rule := [(25, [0]), (26, [0, 0, 0, 0, 9, 0, 0, 0, 0, 9])] }⟩
  broken := ⟨.guaranteedBitRate, false, { sent := [(25, [0]), (26, [0, 0, 0, 0, 9, 0, 0, 0, 0, 9])], rule := [(25, [0]), (26, [0, 0, 0, 0, 9, 0, 0, 0, 0, 9])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qerMayAsk.watch : Watch qerMayAsk where read := observe qerOptions

/-- The CP function asks for reflective QoS in a QER only for 5GC, for Service Class Indicator marking and for the marking of applications by a TDF only for EPC, and for the enforcement of a packet rate only over Sxb or N4; a Packet Rate Status or the flag RCSR goes with a Packet Rate. -/
abbrev qerOptionsNeedTheirCondition : Rule (OptionTaken QerOption) where
  sources := [⟨"29.244", "5.2.5.2"⟩, ⟨"29.244", "5.4.15.2"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.taken = true
  demands x := x.option.isOpen x.given = true
  respected := ⟨.reflective, true, { sent := [(25, [0]), (123, [1])], rule := [(25, [0]), (123, [1])] }⟩
  broken := ⟨.reflective, true, { on := [.sxb], sent := [(25, [0]), (123, [1])], rule := [(25, [0]), (123, [1])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qerOptionsNeedTheirCondition.watch : Watch qerOptionsNeedTheirCondition where read := observe qerOptions

/-- To use Reflective QoS for an SDF, the SMF sets the Reflective QoS Indication to 1 in the QER associated to the downlink PDR for this SDF. -/
abbrev reflectiveQosHasItsIndication : Rule (GoalSeen [.reflectiveQos]) where
  sources := [⟨"29.244", "5.2.5.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachQer (·.bit 123 1) = true
  respected := { goal := .reflectiveQos, ids := [1], after := [⟨1, 1, [(2, ie 20 [1]), (109, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [0] ++ ie 124 [1])]⟩, ⟨7, 1, [(25, [0]), (123, [1])]⟩] }
  broken := { goal := .reflectiveQos, ids := [1], after := [⟨1, 1, [(2, ie 20 [1]), (109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0]), (123, [0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reflectiveQosHasItsIndication.watch : Watch reflectiveQosHasItsIndication where read := observe (goalsSeen [.reflectiveQos])

/-- With Reflective QoS, the SMF may also have the uplink QoS flow binding verified for the SDF, by uplink PDRs with a QFI. -/
abbrev reflectiveQosMayBeVerified : Rule (GoalSeen [.reflectiveQos]) where
  sources := [⟨"29.244", "5.2.5.3"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := (pdrsIn x.after).any (fun p => sideOf p == some 0 && (detection x.after p).has 124) = true
  respected := { goal := .reflectiveQos, ids := [1], after := [⟨1, 1, [(2, ie 20 [1]), (109, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [0] ++ ie 124 [1])]⟩, ⟨7, 1, [(25, [0]), (123, [1])]⟩] }
  broken := { goal := .reflectiveQos, ids := [1], after := [⟨1, 1, [(2, ie 20 [1]), (109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0]), (123, [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reflectiveQosMayBeVerified.watch : Watch reflectiveQosMayBeVerified where read := observe (goalsSeen [.reflectiveQos])

/-- To stop Reflective QoS for an SDF, the SMF asks the UPF, in a PFCP Session Modification Request, to stop applying it to the downlink traffic, for example with the Reflective QoS Indication set to 0 in the QER of the downlink PDR, or by taking this QER from the PDR. -/
abbrev reflectiveQosIsStopped : Rule (GoalSeen [.noReflectiveQos]) where
  sources := [⟨"29.244", "5.2.5.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = false ∧ x.ids ≠ [] ∧ ∀ i ∈ x.ids, ∀ p ∈ ruleWith x.after 1 i, ∀ q ∈ qersOf x.after p, q.elements.bit 123 1 = false
  respected := { goal := .noReflectiveQos, ids := [1], after := [⟨1, 1, [(2, ie 20 [1]), (109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0]), (123, [0])]⟩] }
  broken := { goal := .noReflectiveQos, ids := [1], after := [⟨1, 1, [(2, ie 20 [1]), (109, [0, 0, 0, 1])]⟩, ⟨7, 1, [(25, [0]), (123, [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reflectiveQosIsStopped.watch : Watch reflectiveQosIsStopped where read := observe (goalsSeen [.noReflectiveQos])

/-- After Reflective QoS has ended for an SDF whose uplink QoS flow binding was verified, and an operator configurable time has passed, the SMF updates the uplink PDRs so that they no longer verify the binding of this traffic to the QFI. -/
abbrev verificationEndsAfterReflectiveQos : Rule (GoalSeen [.noVerification]) where
  sources := [⟨"29.244", "5.2.5.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = false ∧ x.ids ≠ [] ∧ ∀ i ∈ x.ids, ∀ p ∈ ruleWith x.after 1 i, (detection x.after p).has 124 = false
  respected := { goal := .noVerification, ids := [2], after := [⟨1, 2, [(2, ie 20 [0])]⟩] }
  broken := { goal := .noVerification, ids := [2], after := [⟨1, 2, [(2, ie 20 [0] ++ ie 124 [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def verificationEndsAfterReflectiveQos.watch : Watch verificationEndsAfterReflectiveQos where read := observe (goalsSeen [.noVerification])

/-! ## Combined SGW/PGW -/

/-- Over a combined Sxa/Sxb association, all the functionalities specified for Sxa and for Sxb are supported, possibly at the same time. -/
abbrev bothGatewaysAreSupported : Rule (Handling [.supportsBothGateways]) where
  sources := [⟨"29.244", "5.2.6"⟩]
  strength := .must
  actors := ["CP function", "UP function"]
  applies x := .combinedSxaSxb ∈ x.known
  demands x := x.done = true
  respected := ⟨.supportsBothGateways, [.combinedSxaSxb], true⟩
  broken := ⟨.supportsBothGateways, [.combinedSxaSxb], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothGatewaysAreSupported.watch : Watch bothGatewaysAreSupported where read := observe (handlings [.supportsBothGateways])

/-- Over a combined Sxa/Sxb association, a single PFCP session may support the functions of an SGW-U and a PGW-U, and the CP function may provision for it, at the same time, PDRs, QERs, URRs, FARs and a BAR, and, in one message or for the session, parameters that apply to Sxa and to Sxb. -/
abbrev oneSessionMayServeBothGateways : Rule (Handling [.servesBothGateways]) where
  sources := [⟨"29.244", "5.2.6"⟩]
  strength := .may
  actors := ["CP function"]
  applies x := .combinedSxaSxb ∈ x.known
  demands x := x.done = true
  respected := ⟨.servesBothGateways, [.combinedSxaSxb], true⟩
  broken := ⟨.servesBothGateways, [.combinedSxaSxb], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneSessionMayServeBothGateways.watch : Watch oneSessionMayServeBothGateways where read := observe (handlings [.servesBothGateways])

/-! ## Multi-access -/

/-- A UPF that supports the ATSSS feature supports the Multi-Access Rule. -/
abbrev atsssNeedsTheMar : Rule (Handling [.supportsTheMar]) where
  sources := [⟨"29.244", "5.2.7.1"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := .atsssSupported ∈ x.known
  demands x := x.done = true
  respected := ⟨.supportsTheMar, [.atsssSupported], true⟩
  broken := ⟨.supportsTheMar, [.atsssSupported], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atsssNeedsTheMar.watch : Watch atsssNeedsTheMar where read := observe (handlings [.supportsTheMar])

/-- For an MA PDU session, the SMF provisions in a PDU Session Anchor with the ATSSS feature one and only one MAR for every downlink PDR for non-GBR traffic, and for every downlink PDR for GBR traffic if the Steering Mode is "Redundant". -/
abbrev multiAccessPdrHasOneMar : Rule (GoalSeen [.multiAccess]) where
  sources := [⟨"29.244", "5.2.7.1"⟩, ⟨"29.244", "5.20.1"⟩, ⟨"29.244", "5.20.4.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => (p.elements.contents 170).length == 1 && !(marsOf x.after p).isEmpty) = true
  respected := { goal := .multiAccess, ids := [1], after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [1]), (166, ie 108 [0, 0, 0, 1])]⟩] }
  broken := { goal := .multiAccess, ids := [1], after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiAccessPdrHasOneMar.watch : Watch multiAccessPdrHasOneMar where read := observe (goalsSeen [.multiAccess])

/-- The forwarding action information for the 3GPP and the non-3GPP access. -/
def accessesOf (mar : Elements) : List Elements := (mar.contents 166 ++ mar.contents 167).map elementsOf
/-- The Steering Mode: 0 Active-Standby, 1 Smallest Delay, 2 Load Balancing, 3 Priority-based, 4 Redundant. -/
def modeOf (mar : Elements) : Option Nat := (mar.first 172).map lowBits
/-- The Steering Functionality, 0 for ATSSS-LL. -/
def functionalityOf (mar : Elements) : Option Nat := (mar.first 171).map lowBits

/-- A MAR gives the Steering Functionality, the Steering Mode, and access specific forwarding action information, with a FAR ID for each access, a Weight if the Steering Mode is Load Balancing, and a Priority if it is Active-Standby or Priority-based. -/
abbrev marSaysHowToSteer : Rule (RuleAsked 165) where
  sources := [⟨"29.244", "5.2.7.1"⟩, ⟨"23.501", "5.8.5.8"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.given.created = true
  demands x := (functionalityOf x.given.sent).isSome = true ∧ (modeOf x.given.sent).isSome = true ∧ accessesOf x.given.sent ≠ [] ∧ ∀ a ∈ accessesOf x.given.sent, a.has 108 = true ∧ (modeOf x.given.sent = some 2 → a.has 173 = true) ∧ (modeOf x.given.sent ∈ [some 0, some 3] → a.has 174 = true)
  respected := ⟨{ sent := [(171, [0]), (172, [2]), (166, ie 108 [0, 0, 0, 1] ++ ie 173 [60]), (167, ie 108 [0, 0, 0, 2] ++ ie 173 [40])], rule := [(171, [0]), (172, [2]), (166, ie 108 [0, 0, 0, 1] ++ ie 173 [60]), (167, ie 108 [0, 0, 0, 2] ++ ie 173 [40])] }⟩
  broken := ⟨{ sent := [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1]), (167, ie 108 [0, 0, 0, 2])], rule := [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1]), (167, ie 108 [0, 0, 0, 2])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marSaysHowToSteer.watch : Watch marSaysHowToSteer where read := observe (rulesAsked 165)

/-- What a MAR may have. `redundant`: the Steering Mode "Redundant"; `thresholds`: Thresholds; `accessPriority`: a Priority "Primary" or "Secondary"; `autonomousBalance`, `ueAssistance`: these flags of the Steering Mode Indicator; `usagePerAccess`: URR IDs for an access.
From: 29.244 5.2.7.1 -/
inductive MarOption where
  | redundant
  | thresholds
  | accessPriority
  | autonomousBalance
  | ueAssistance
  | usagePerAccess
deriving DecidableEq
def MarOption.all : List MarOption := [.redundant, .thresholds, .accessPriority, .autonomousBalance, .ueAssistance, .usagePerAccess]
def MarOption.taken (o : MarOption) (g : RuleGiven) : Bool := match o with
  | .redundant => modeOf g.sent == some 4 | .thresholds => g.sent.has 288
  | .accessPriority => (accessesOf g.sent).any fun a => (a.first 174).any fun p => lowBits p == 5 || lowBits p == 6
  | .autonomousBalance => g.sent.bit 289 1 | .ueAssistance => g.sent.bit 289 2 | .usagePerAccess => (accessesOf g.sent).any (·.has 81)
/-- When the option is open. The split percentages of Load Balancing are fixed when no Steering Mode Indicator allows to adjust them. With "Redundant", the Thresholds have the RTT or the Packet Loss Rate, not both. -/
def MarOption.isOpen (o : MarOption) (g : RuleGiven) : Bool := match o with
  | .redundant => (functionalityOf g.rule).all (· != 0) && g.supports .redundantSteering
  | .thresholds => match modeOf g.rule with
    | some 2 => !(g.rule.bit 289 1 || g.rule.bit 289 2) | some 3 => true | some 4 => !(g.rule.bit 288 1 && g.rule.bit 288 2) | _ => false
  | .accessPriority => modeOf g.rule == some 4
  | .autonomousBalance | .ueAssistance => modeOf g.rule == some 2
  | .usagePerAccess => true
def marOptions : PfcpStep → List (OptionTaken MarOption) := optionsTaken 165 MarOption.all MarOption.taken

/-- A MAR may have the Steering Mode "Redundant" when the functionality is not ATSSS-LL and the UPF supports REDSM; Thresholds, with the RTT, the Packet Loss Rate or both, for Load Balancing with fixed percentages and for Priority-based, and with one of the two for Redundant; the Priority "Primary" or "Secondary" for Redundant; for Load Balancing, the flag that lets the UPF adjust the steering by its own decisions, or the one that lets it do so by the assistance data of the UE; and URR IDs for separate usage reports for each access. -/
abbrev marMayHave : Rule (OptionTaken MarOption) where
  sources := [⟨"29.244", "5.2.7.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.option.isOpen x.given = true
  demands x := x.taken = true
  respected := ⟨.usagePerAccess, true, { sent := [(171, [0]), (172, [1]), (166, ie 108 [0, 0, 0, 1] ++ ie 81 [0, 0, 0, 1])], rule := [(171, [0]), (172, [1]), (166, ie 108 [0, 0, 0, 1] ++ ie 81 [0, 0, 0, 1])] }⟩
  broken := ⟨.autonomousBalance, false, { sent := [(171, [0]), (172, [2]), (166, ie 108 [0, 0, 0, 1] ++ ie 173 [60])], rule := [(171, [0]), (172, [2]), (166, ie 108 [0, 0, 0, 1] ++ ie 173 [60])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marMayHave.watch : Watch marMayHave where read := observe marOptions

/-- The SMF sets the Steering Mode "Redundant" only if the functionality is not ATSSS-LL and the UPF supports REDSM. It gives Thresholds only for Load Balancing with fixed percentages, Priority-based and Redundant, with not both values for the last one; the Priority "Primary" or "Secondary" only for Redundant; and the flags of the Steering Mode Indicator only for Load Balancing. -/
abbrev marOptionsNeedTheirCondition : Rule (OptionTaken MarOption) where
  sources := [⟨"29.244", "5.2.7.1"⟩, ⟨"29.244", "5.20.3.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.taken = true
  demands x := x.option.isOpen x.given = true
  respected := ⟨.thresholds, true, { sent := [(171, [0]), (172, [3]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [3]), (288, [1, 0, 9])], rule := [(171, [0]), (172, [3]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [3]), (288, [1, 0, 9])] }⟩
  broken := ⟨.redundant, true, { sent := [(171, [0]), (172, [4]), (166, ie 108 [0, 0, 0, 1])], rule := [(171, [0]), (172, [4]), (166, ie 108 [0, 0, 0, 1])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marOptionsNeedTheirCondition.watch : Watch marOptionsNeedTheirCondition where read := observe marOptions

def marsIn (rules : List SessionRule) : List SessionRule := rules.filter (·.kind == 165)

/-- A PFCP session may have several MARs, for different PDRs, with a different steering functionality or steering mode or both. -/
abbrev severalMarsMayBeProvisioned : Rule SessionAsked where
  sources := [⟨"29.244", "5.2.7.1"⟩, ⟨"29.244", "5.20.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := marsIn x.after ≠ []
  demands x := someTwo (fun a b => modeOf a.elements != modeOf b.elements || functionalityOf a.elements != functionalityOf b.elements) (marsIn x.after) = true
  respected := { after := [⟨165, 1, [(171, [0]), (172, [1]), (166, ie 108 [0, 0, 0, 1])]⟩, ⟨165, 2, [(171, [1]), (172, [1]), (166, ie 108 [0, 0, 0, 1])]⟩] }
  broken := { after := [⟨165, 1, [(171, [0]), (172, [1]), (166, ie 108 [0, 0, 0, 1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalMarsMayBeProvisioned.watch : Watch severalMarsMayBeProvisioned where read := observe sessionsAsked

/-- The FAR IDs of a MAR. -/
def farsOfMar (mar : SessionRule) : List Octets := (accessesOf mar.elements).flatMap (·.contents 108)

/-- Different MARs of one PFCP session may be associated with the same FARs. -/
abbrev marsMayShareFars : Rule SessionAsked where
  sources := [⟨"29.244", "5.2.7.1"⟩, ⟨"29.244", "5.20.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := 2 ≤ (marsIn x.after).length
  demands x := someTwo (fun a b => (farsOfMar a).any (farsOfMar b).contains) (marsIn x.after) = true
  respected := { after := [⟨165, 1, [(171, [0]), (172, [1]), (166, ie 108 [0, 0, 0, 1])]⟩, ⟨165, 2, [(171, [1]), (172, [1]), (166, ie 108 [0, 0, 0, 1])]⟩] }
  broken := { after := [⟨165, 1, [(171, [0]), (172, [1]), (166, ie 108 [0, 0, 0, 1])]⟩, ⟨165, 2, [(171, [1]), (172, [1]), (166, ie 108 [0, 0, 0, 2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marsMayShareFars.watch : Watch marsMayShareFars where read := observe sessionsAsked

/-- When different steering functionalities serve different packet flows of a PDU session, the SMF provisions a separate downlink PDR for the packet flows of each of them, each with a MAR of its own that has this functionality: ATSSS-LL for traffic that is not subject to MPTCP or MPQUIC steering. -/
abbrev eachFunctionalityHasItsPdr : Rule (GoalSeen [.separateSteering]) where
  sources := [⟨"29.244", "5.2.7.1"⟩, ⟨"29.244", "5.20.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := twice x.ids = false ∧ x.ids.length = x.value.length ∧ x.eachPdr (fun p => (marsOf x.after p).length == 1) = true ∧ x.ids.map (fun i => ((ruleWith x.after 1 i).bind fun p => (marsOf x.after p).head?).bind fun m => functionalityOf m.elements) = x.value.map (fun o => some o.toNat) ∧ twice (x.ids.map fun i => (ruleWith x.after 1 i).bind fun p => p.elements.first 170) = false
  respected := { goal := .separateSteering, ids := [1, 2], value := [1, 0], after := [⟨1, 1, [(170, [0, 1])]⟩, ⟨1, 2, [(170, [0, 2])]⟩, ⟨165, 1, [(171, [1])]⟩, ⟨165, 2, [(171, [0])]⟩] }
  broken := { goal := .separateSteering, ids := [1, 2], value := [1, 0], after := [⟨1, 1, [(170, [0, 1])]⟩, ⟨1, 2, [(170, [0, 1])]⟩, ⟨165, 1, [(171, [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachFunctionalityHasItsPdr.watch : Watch eachFunctionalityHasItsPdr where read := observe (goalsSeen [.separateSteering])

/-- The UPF distributes the downlink traffic over the two accesses by the instructions of the MAR and the feedback that it receives from the UE in the user plane. -/
abbrev trafficIsDistributedByTheMar : Rule (Handling [.distributesByTheMar]) where
  sources := [⟨"29.244", "5.2.7.1"⟩, ⟨"29.244", "5.20.2.1"⟩, ⟨"29.244", "5.20.2A.1"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.distributesByTheMar, [], true⟩
  broken := ⟨.distributesByTheMar, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficIsDistributedByTheMar.watch : Watch trafficIsDistributedByTheMar where read := observe (handlings [.distributesByTheMar])

/-- With the autonomous load-balance flag, the Weights are default percentages, and the UPF may determine its own ones, to maximize the bandwidth in the downlink. -/
abbrev upfMayChooseItsPercentages : Rule (Handling [.choosesItsPercentages]) where
  sources := [⟨"29.244", "5.2.7.1"⟩, ⟨"29.244", "7.5.2.8"⟩, ⟨"23.501", "5.8.5.8"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies x := .autonomousBalance ∈ x.known
  demands x := x.done = true
  respected := ⟨.choosesItsPercentages, [.autonomousBalance], true⟩
  broken := ⟨.choosesItsPercentages, [.autonomousBalance], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfMayChooseItsPercentages.watch : Watch upfMayChooseItsPercentages where read := observe (handlings [.choosesItsPercentages])

/-- With the autonomous load-balance flag, the UPF takes the Weights of the MAR as default percentages. -/
abbrev weightsAreDefaultPercentages : Rule (Handling [.takesTheWeightsAsDefault]) where
  sources := [⟨"29.244", "7.5.2.8"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := .autonomousBalance ∈ x.known ∧ .weightsGiven ∈ x.known
  demands x := x.done = true
  respected := ⟨.takesTheWeightsAsDefault, [.autonomousBalance, .weightsGiven], true⟩
  broken := ⟨.takesTheWeightsAsDefault, [.autonomousBalance, .weightsGiven], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def weightsAreDefaultPercentages.watch : Watch weightsAreDefaultPercentages where read := observe (handlings [.takesTheWeightsAsDefault])

/-- With the UE-assistance flag, the UE may inform the UPF how it decided to distribute the uplink traffic of the matching SDF. -/
abbrev ueMayTellItsSplit : Rule (Handling [.tellsItsSplit]) where
  sources := [⟨"29.244", "5.2.7.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := .ueAssistance ∈ x.known
  demands x := x.done = true
  respected := ⟨.tellsItsSplit, [.ueAssistance], true⟩
  broken := ⟨.tellsItsSplit, [.ueAssistance], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueMayTellItsSplit.watch : Watch ueMayTellItsSplit where read := observe (handlings [.tellsItsSplit])

/-! ## Session reporting rules -/

/-- The events for which an SRR has control information: the change of access availability, QoS monitoring per QoS flow, traffic parameter measurement.
From: 29.244 5.2.8.1 -/
inductive SrrOption where
  | accessAvailability
  | qosMonitoring
  | trafficParameters
deriving DecidableEq
def SrrOption.taken (o : SrrOption) (g : RuleGiven) : Bool := g.sent.any fun e => e.1 == (match o with | .accessAvailability => 216 | .qosMonitoring => 242 | .trafficParameters => 323) && !e.2.isEmpty

/-- The CP function may provision SRRs to have the UP function detect and report events that are not tied to specific PDRs or to the measurement of traffic usage: the change of the availability of an access for an MA PDU session, QoS monitoring per QoS flow, also for UE level measurements, and traffic parameter measurement per QoS flow. -/
abbrev srrMayAsk : Rule (OptionTaken SrrOption) where
  sources := [⟨"29.244", "5.2.8.1"⟩, ⟨"29.244", "5.20.4.2"⟩, ⟨"29.244", "5.24.4.1"⟩, ⟨"29.244", "5.37.2"⟩, ⟨"29.244", "5.39.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.taken = true
  respected := ⟨.qosMonitoring, true, { sent := [(242, [1])], rule := [(242, [1])] }⟩
  broken := ⟨.accessAvailability, false, { sent := [(242, [1])], rule := [(242, [1])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srrMayAsk.watch : Watch srrMayAsk where read := observe (optionsTaken 212 [.accessAvailability, .qosMonitoring, .trafficParameters] SrrOption.taken)

/-- An SRR has control information that identifies the events that the UPF is to detect and report. -/
abbrev srrNamesItsEvents : Rule (RuleAsked 212) where
  sources := [⟨"29.244", "5.2.8.2.1"⟩, ⟨"29.244", "5.37.2"⟩, ⟨"29.244", "5.39.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.given.created = true
  demands x := [216, 242, 323].any x.given.sent.has = true
  respected := ⟨{ sent := [(242, [1])], rule := [(242, [1])] }⟩
  broken := ⟨{ sent := [], rule := [] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srrNamesItsEvents.watch : Watch srrNamesItsEvents where read := observe (rulesAsked 212)

/-- When QoS monitoring events are to be reported directly to a consumer, the SRR has the Direct Reporting Information; for UE level measurements, it has the Reporting Control Information, so that the measurements go to the trace collection entity. -/
abbrev srrSaysWhereReportsGo : Rule (GoalSeen [.directReporting, .collectedMeasurements]) where
  sources := [⟨"29.244", "5.2.8.2.1"⟩, ⟨"29.244", "5.33.5"⟩, ⟨"29.244", "5.39.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.ids ≠ [] ∧ ∀ i ∈ x.ids, (ruleWith x.after 212 i).any (·.elements.has (if x.goal = .directReporting then 295 else 389)) = true
  respected := { goal := .directReporting, ids := [1], after := [⟨212, 1, [(242, [1]), (295, [1])]⟩] }
  broken := { goal := .collectedMeasurements, ids := [1], after := [⟨212, 1, [(242, [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srrSaysWhereReportsGo.watch : Watch srrSaysWhereReportsGo where read := observe (goalsSeen [.directReporting, .collectedMeasurements])

/-- The CP function may modify an SRR in a PFCP Session Modification Request. -/
abbrev srrMayBeModified : Rule (RequestOptionTaken [.changesSrr]) where
  sources := [⟨"29.244", "5.2.8.2.1"⟩, ⟨"29.244", "5.37.2"⟩, ⟨"29.244", "5.39.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.session.before.any (·.kind == 212) = true
  demands x := x.taken = true
  respected := ⟨.changesSrr, true, { before := [⟨212, 1, [(242, [1])]⟩], after := [⟨212, 1, [(242, [2])]⟩] }⟩
  broken := ⟨.changesSrr, false, { before := [⟨212, 1, [(242, [1])]⟩], after := [⟨212, 1, [(242, [1])]⟩] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srrMayBeModified.watch : Watch srrMayBeModified where read := observe (requestOptions [.changesSrr])

/-- To stop the detection and reporting of events, the CP function may remove the SRR, or, if the SRR controls different types of events, update it with the control information for the events to stop with a null length. -/
abbrev eventsMayBeStopped : Rule (GoalSeen [.eventsStopped]) where
  sources := [⟨"29.244", "5.2.8.2.1"⟩, ⟨"29.244", "5.39.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.ids ≠ [] ∧ ∀ i ∈ x.ids, (ruleWith x.after 212 i).isNone = true ∨ (rulesBy (·.update) x.request).any (fun u => u.kind == 212 && u.id == i && u.elements.contains (number x.value, [])) = true
  respected := { goal := .eventsStopped, ids := [1], value := [0, 242], request := [(213, ie 215 [1] ++ ie 242 [])], after := [⟨212, 1, [(216, [1])]⟩] }
  broken := { goal := .eventsStopped, ids := [1], value := [0, 242], after := [⟨212, 1, [(216, [1]), (242, [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventsMayBeStopped.watch : Watch eventsMayBeStopped where read := observe (goalsSeen [.eventsStopped])

/-- When the CP function has asked so, the UP function stops detecting and reporting the corresponding events. -/
abbrev stoppedEventsAreNotReported : Rule (Handling [.detectsAStoppedEvent]) where
  sources := [⟨"29.244", "5.2.8.2.1"⟩, ⟨"29.244", "5.37.2"⟩, ⟨"29.244", "5.39.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := x.done = false
  respected := ⟨.detectsAStoppedEvent, [], false⟩
  broken := ⟨.detectsAStoppedEvent, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stoppedEventsAreNotReported.watch : Watch stoppedEventsAreNotReported where read := observe (handlings [.detectsAStoppedEvent])

/-- When a provisioned event occurs, the UP function generates a Session Report for the SRR and sends it to the CP function with the PFCP Session Report procedure, unless Direct Reporting to a consumer applies, or the Reporting Control Information sends the reports to the trace collection entity. -/
abbrev eventIsReportedToTheCpFunction : Rule (Handling [.reportsToTheCpFunction]) where
  sources := [⟨"29.244", "5.2.8.3.1"⟩, ⟨"29.244", "5.37.3"⟩, ⟨"29.244", "5.39.4"⟩, ⟨"23.501", "5.8.5.12"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := .directReporting ∉ x.known ∧ .toTheCollector ∉ x.known
  demands x := x.done = true
  respected := ⟨.reportsToTheCpFunction, [], true⟩
  broken := ⟨.reportsToTheCpFunction, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eventIsReportedToTheCpFunction.watch : Watch eventIsReportedToTheCpFunction where read := observe (handlings [.reportsToTheCpFunction])

/-! ## Rules that cannot be activated -/

/-- A response that accepts a request to establish or modify a session in part. `failed`: the rule that the UP function could not apply, as Rule ID Type and Rule ID. `told`: in each Partial Failure Information, the Failed Rule ID and the Failure Cause.
From: 29.244 5.2.9 -/
structure PartialAnswer where
  failed : Option (Nat × Nat) := none
  told : List (Option (Nat × Nat) × Option Nat)
deriving DecidableEq
def partialAnswers (s : PfcpStep) : List PartialAnswer := match s.happens with
  | .passes m (some _) => if !((m.message.is .sessionEstablishmentResponse || m.message.is .sessionModificationResponse) && m.message.cause == some 3) then [] else
    [⟨(s.before.node m.source).failedRule, (m.message.all.contents 272).map fun o => let l := elementsOf o; ((l.first 114).map readFailedRule, (l.first 19).map number)⟩]
  | _ => []

/-- When the UP function accepts an establishment or a modification partially, the response, with the cause "Request partially accepted", has a Partial Failure Information that identifies the rules that it could not activate and the cause of the failure. -/
abbrev partialAnswerNamesTheRules : Rule PartialAnswer where
  sources := [⟨"29.244", "5.2.9"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.told ≠ [] ∧ (∀ t ∈ x.told, t.1.isSome = true ∧ t.2.isSome = true) ∧ ∀ f ∈ x.failed, some f ∈ x.told.map (·.1)
  respected := ⟨some (0, 2), [(some (0, 2), some 73)]⟩
  broken := ⟨some (0, 2), []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialAnswerNamesTheRules.watch : Watch partialAnswerNamesTheRules where read := observe partialAnswers

/-- If the CP function does not support the PSUCC feature, the UP function rejects an establishment or modification of a PFCP session when at least one rule cannot be applied. -/
abbrev failureIsRefusedWithoutTheFeature : Rule SessionAnswer where
  sources := [⟨"29.244", "5.2.9"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.failed.isSome = true ∧ x.partialAnnounced = some false
  demands x := x.refused = true
  respected := { request := .sessionModificationRequest, failed := some (1, 4), partialAnnounced := some false, cause := 73, failedRule := some (1, 4) }
  broken := { request := .sessionEstablishmentRequest, failed := some (0, 2), partialAnnounced := some false, cause := 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureIsRefusedWithoutTheFeature.watch : Watch failureIsRefusedWithoutTheFeature where read := observe sessionAnswers

/-- After a response that accepts a request partially, the CP function considers that not all rules were activated, and determines from the Partial Failure Information which ones failed. -/
abbrev failedRulesAreFound : Rule (Handling [.findsTheFailedRules]) where
  sources := [⟨"29.244", "5.2.9"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.findsTheFailedRules, [], true⟩
  broken := ⟨.findsTheFailedRules, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedRulesAreFound.watch : Watch failedRulesAreFound where read := observe (handlings [.findsTheFailedRules])

/-! ## The PDRs of a FAR that eliminates redundant packets -/

/-- A FAR that a request creates or updates, with the PDRs that name it. `action`: its Apply Action. `detections`: what each of these PDRs detects, with what its Traffic Endpoints say.
From: 29.244 5.2.3.1 -/
structure FarWithItsPdrs where
  action : Octets
  detections : List Elements
deriving DecidableEq
def farsWithTheirPdrs (s : PfcpStep) : List FarWithItsPdrs := match s.happens with
  | .passes m _ => match rulesGiven 3 s with
    | [] => []
    | g :: _ => ((rulesBy (·.create) m.message.all ++ rulesBy (·.update) m.message.all).filter (·.kind == 3)).filterMap fun r => (ruleWith g.session 3 r.id).map fun far =>
        { action := (far.elements.first 44).getD [], detections := ((pdrsIn g.session).filter fun p => (p.elements.contents 108).any (number · == r.id)).map (detection g.session) }
  | _ => []

/-- When a FAR asks to eliminate redundant packets, the PDRs that name it have the Redundant Transmission Detection Parameters. -/
abbrev eliminationHasItsDetection : Rule FarWithItsPdrs where
  sources := [⟨"29.244", "5.2.3.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := bitOf x.action 2 1 = true
  demands x := x.detections.all (·.has 255) = true
  respected := ⟨[2, 1], [ie 20 [0] ++ group 255 [ie 21 [1, 0, 0, 0, 9, 10, 0, 1, 2]] |> elementsOf]⟩
  broken := ⟨[2, 1], [elementsOf (ie 20 [0])]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eliminationHasItsDetection.watch : Watch eliminationHasItsDetection where read := observe farsWithTheirPdrs

end FiveG.Pfcp
