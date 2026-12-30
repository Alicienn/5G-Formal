import FiveG.Pfcp.ServiceReading

/-! Access traffic steering, switching and splitting: which UPF serves an MA PDU session, its tunnels, its steering functionalities and their proxies (5.20.1 to 5.20.3). -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## MA PDU sessions and their tunnels -/

/-- Each deed with the circumstances that call for it. -/
def accessesMayBeCombinedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.servesBothAccesses, [[.bothInFiveG], [.threeGppInEpc, .ueSupportsTheCombination], [.nonThreeGppInEpc, .ueSupportsTheCombination]])]
/-- An MA PDU session may have both accesses connected to 5GC or, if the UE supports it, either one of them connected to EPC and the other to 5GC. -/
abbrev accessesMayBeCombined : Rule (Service [.servesBothAccesses]) where
  sources := [⟨"29.244", "5.20.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.calledFor accessesMayBeCombinedCases = true
  demands x := x.done = true
  respected := ⟨.servesBothAccesses, [.bothInFiveG], true⟩
  broken := ⟨.servesBothAccesses, [.bothInFiveG], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessesMayBeCombined.watch : Watch accessesMayBeCombined where read := observe (services [.servesBothAccesses])

/-- An MA PDU session combines no accesses but these: both in 5GC, or one of them in EPC with a UE that supports it. -/
abbrev combinationNeedsTheUe : Rule (Service [.servesBothAccesses]) where
  sources := [⟨"29.244", "5.20.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.done = true
  demands x := x.calledFor accessesMayBeCombinedCases = true
  respected := ⟨.servesBothAccesses, [.bothInFiveG], true⟩
  broken := ⟨.servesBothAccesses, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def combinationNeedsTheUe.watch : Watch combinationNeedsTheUe where read := observe (services [.servesBothAccesses])

/-- Each deed with the circumstances that call for it. -/
def nonThreeGppAccessMayBeOfAnyKindCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.usesTheNonThreeGppAccess, [[.untrustedAccess], [.trustedAccess], [.wirelineAccess]])]
/-- When the non-3GPP access is connected to 5GC, its network may be untrusted, trusted, or a wireline 5G access network. -/
abbrev nonThreeGppAccessMayBeOfAnyKind : Rule (Service [.usesTheNonThreeGppAccess]) where
  sources := [⟨"29.244", "5.20.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.calledFor nonThreeGppAccessMayBeOfAnyKindCases = true
  demands x := x.done = true
  respected := ⟨.usesTheNonThreeGppAccess, [.untrustedAccess], true⟩
  broken := ⟨.usesTheNonThreeGppAccess, [.untrustedAccess], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonThreeGppAccessMayBeOfAnyKind.watch : Watch nonThreeGppAccessMayBeOfAnyKind where read := observe (services [.usesTheNonThreeGppAccess])

/-- One packet flow of an MA PDU session uses one steering functionality only, also when the session uses several for different flows. -/
abbrev eachFlowHasOneFunctionality : Rule (Service [.steersAFlowInTwoWays]) where
  sources := [⟨"29.244", "5.20.1"⟩]
  strength := .must
  actors := ["SMF", "CP function", "UPF", "UP function"]
  applies x := x.calledFor [(.steersAFlowInTwoWays, [[.flowOfAnMaSession]])] = true
  demands x := x.done = false
  respected := ⟨.steersAFlowInTwoWays, [.flowOfAnMaSession], false⟩
  broken := ⟨.steersAFlowInTwoWays, [.flowOfAnMaSession], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachFlowHasOneFunctionality.watch : Watch eachFlowHasOneFunctionality where read := observe (services [.steersAFlowInTwoWays])

/-- With MPTCP steering, the UE and the MPTCP proxy of the UPF may communicate by MPTCP; with an MPQUIC-based functionality, the UE and the QUIC proxy of the UPF by QUIC. -/
abbrev proxyMaySpeakWithTheUe : Rule (Service [.speaksTheMultipathProtocol]) where
  sources := [⟨"29.244", "5.20.1"⟩]
  strength := .may
  actors := ["UPF", "UP function", "UE"]
  applies x := x.calledFor [(.speaksTheMultipathProtocol, [[.mptcpUsed], [.mpquicUsed]])] = true
  demands x := x.done = true
  respected := ⟨.speaksTheMultipathProtocol, [.mptcpUsed], true⟩
  broken := ⟨.speaksTheMultipathProtocol, [.mptcpUsed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proxyMaySpeakWithTheUe.watch : Watch proxyMaySpeakWithTheUe where read := observe (services [.speaksTheMultipathProtocol])

/-- For an MA PDU session, the SMF, in home routed roaming the H-SMF, selects as PDU session anchor a UPF that announced at least one steering functionality, MPTCP, ATSSS-LL, MPQUIC-UDP, MPQUIC-IP or MPQUIC-E, and REDSM if the Redundant steering mode is needed. -/
abbrev anchorSupportsTheSteering : Rule (AimSeen [.multiAccessSession]) where
  sources := [⟨"29.244", "5.20.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.message = .sessionEstablishmentRequest
  demands x := [UpFeature.mptcp, .lowLayerSteering, .mpquicUdp, .mpquicIp, .mpquicEthernet].any x.supports = true ∧ (x.value = [1] → x.supports .redundantSteering = true)
  respected := { aim := .multiAccessSession, value := [1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 0, 1, 0, 0, 1], after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  broken := { aim := .multiAccessSession, value := [1], message := .sessionEstablishmentRequest, up := [0, 0, 0, 0, 1], after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def anchorSupportsTheSteering.watch : Watch anchorSupportsTheSteering where read := observe (aimsSeen [.multiAccessSession])

/-- The steering of an MA PDU session after a request of the SMF. `pdnType`: the PDN Type, 5 for Ethernet. `used`: the steering functionalities of its MARs, each once: 0 ATSSS-LL, 1 MPTCP, 2 MPQUIC-UDP, 3 MPQUIC-IP, 4 MPQUIC-E. `activated`: the MPQUIC-based ones that this request activates.
From: 29.244 5.20.1, 29.244 5.20.2A.1 -/
structure SteeringUsed where
  pdnType : Nat
  used : List Nat
  activated : List Nat
deriving DecidableEq
/-- The MPQUIC-based functionalities in the control information of these elements. -/
def mpquicAsked (l : Elements) : List Nat := [1, 2, 3].filterMap fun b => if (l.inside 220).bit 330 b then some (b + 1) else none
def steeringUsed (s : PfcpStep) : List SteeringUsed := match s.happens with
  | .passes m _ => if !isRequest m.message then [] else
    let l := m.message.all
    let old := if m.message.is .sessionEstablishmentRequest then none else s.before.contentFor m
    let pdnType := (l.first 113).or (old.bind (·.own.first 113))
    (pdnType.map fun t => ⟨lowBits t, ((marsIn (rulesAfter ((old.map (·.rules)).getD []) l)).filterMap fun r => functionalityOf r.elements).eraseDups, mpquicAsked l⟩).toList
  | _ => []
/-- For an Ethernet MA PDU session, the steering functionality is either ATSSS-LL or MPQUIC-E; MPQUIC-E serves only an Ethernet one, and MPTCP, MPQUIC-UDP and MPQUIC-IP only an IP one. -/
abbrev steeringFitsTheSession : Rule (SteeringUsed) where
  sources := [⟨"29.244", "5.20.1"⟩, ⟨"29.244", "5.20.2A.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.used ≠ []
  demands x := (x.pdnType = 5 → x.used = [0] ∨ x.used = [4]) ∧ ∀ f ∈ x.used ++ x.activated, if f = 4 then x.pdnType = 5 else f ∈ [1, 2, 3] → x.pdnType ∈ [1, 2, 3]
  respected := ⟨5, [0], [4]⟩
  broken := ⟨5, [0, 1], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringFitsTheSession.watch : Watch steeringFitsTheSession where read := observe steeringUsed

/-- A MAR with a FAR for the 3GPP access and another one for the non-3GPP access, both in the session. -/
def leadsToTwoFars (rules : List SessionRule) (m : SessionRule) : Bool :=
  let a := (m.elements.inside 166).first 108; let b := (m.elements.inside 167).first 108
  a != b && [a, b].all fun o => o.any fun i => (ruleWith rules 3 (number i)).isSome
/-- With two accesses, both in 5GC or one of them in EPC, the SMF gives the anchor an uplink PDR for each access, each with a local F-TEID that the UPF is to allocate, and a MAR for the downlink PDR with two different FARs, one for each access. In EPC the FAR is the one towards the EPS bearer of the QoS flow. -/
abbrev eachAccessHasItsTunnel : Rule (AimSeen [.eachAccessAnchored, .oneAccessInEpc]) where
  sources := [⟨"29.244", "5.20.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.ids.length = 3 ∧ twice x.ids = false ∧ (x.ids.take 2).all (fun i => (x.numbered i).any fun p => (detection x.after p).any fun e => e.1 == 21 && choosesFteid e.2) = true ∧ ((x.pdr 2).bind fun p => (marsOf x.after p).head?).any (fun m => leadsToTwoFars x.after m) = true
  respected := { aim := .eachAccessAnchored, ids := [1, 2, 3], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 3])]⟩, ⟨1, 2, [(2, ie 20 [0] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 3])]⟩, ⟨1, 3, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩, ⟨3, 3, [(44, [2, 0]), (4, ie 42 [1])]⟩] }
  broken := { aim := .eachAccessAnchored, ids := [1, 2, 3], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 3])]⟩, ⟨1, 2, [(2, ie 20 [0]), (95, [0]), (108, [0, 0, 0, 3])]⟩, ⟨1, 3, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩, ⟨3, 3, [(44, [2, 0]), (4, ie 42 [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def eachAccessHasItsTunnel.watch : Watch eachAccessHasItsTunnel where read := observe (aimsSeen [.eachAccessAnchored, .oneAccessInEpc])

/-- Each deed with the circumstances that call for it. -/
def tunnelFitsItsCoreCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.usesThisTunnel, [[.accessInFiveG, .overN3OrN9], [.accessInEpc, .overS5S8], [.accessInEpc, .overS2b]])]
/-- The tunnels of the accesses of an MA PDU session go over N3 or N9 for an access connected to 5GC, and over S5-U, S8-U or S2b-U for one connected to EPC. -/
abbrev tunnelFitsItsCore : Rule (Service [.usesThisTunnel]) where
  sources := [⟨"29.244", "5.20.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.done = true
  demands x := x.calledFor tunnelFitsItsCoreCases = true
  respected := ⟨.usesThisTunnel, [.accessInFiveG, .overN3OrN9], true⟩
  broken := ⟨.usesThisTunnel, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tunnelFitsItsCore.watch : Watch tunnelFitsItsCore where read := observe (services [.usesThisTunnel])

/-- Each deed with the circumstances that call for it. -/
def dedicatedBearersMayHaveTheirTunnelsCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.addsTunnelsForBearers, [[.accessInEpc]]), (.addsPdrsAndFarsForBearers, [[.accessInEpc]])]
/-- For the access connected to EPC, there may be several tunnels over S5-U, S8-U or S2b-U, for the dedicated bearers, and more than two uplink PDRs and downlink FARs be provisioned. -/
abbrev dedicatedBearersMayHaveTheirTunnels : Rule (Service [.addsTunnelsForBearers, .addsPdrsAndFarsForBearers]) where
  sources := [⟨"29.244", "5.20.1"⟩]
  strength := .may
  actors := ["SMF", "CP function", "PGW-C"]
  applies x := x.calledFor dedicatedBearersMayHaveTheirTunnelsCases = true
  demands x := x.done = true
  respected := ⟨.addsTunnelsForBearers, [.accessInEpc], true⟩
  broken := ⟨.addsTunnelsForBearers, [.accessInEpc], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dedicatedBearersMayHaveTheirTunnels.watch : Watch dedicatedBearersMayHaveTheirTunnels where read := observe (services [.addsTunnelsForBearers, .addsPdrsAndFarsForBearers])

/-- For each PDR, its bearer and the FAR ID of its MAR for the access in EPC. -/
def epcFars {l : List ServiceAim} (x : AimSeen l) : List (UInt8 × Option Octets) := (x.value.drop 1).zip (x.ids.map fun i => ((x.numbered i).bind fun p => (marsOf x.after p).head?).bind fun m => (m.elements.inside (if x.value.head? == some 1 then 166 else 167)).first 108)
/-- In the MARs of an MA PDU session with an access in EPC, the FAR for this access is the one towards the EPS bearer to which the QoS flow is mapped: downlink PDRs for flows on different bearers have different ones. -/
abbrev marLeadsToTheBearerOfItsFlow : Rule (AimSeen [.flowsOnBearers]) where
  sources := [⟨"29.244", "5.20.1"⟩]
  strength := .must
  actors := ["SMF", "CP function", "PGW-C"]
  applies _ := True
  demands x := x.ids.length + 1 = x.value.length ∧ ∀ a ∈ epcFars x, a.2 ≠ none ∧ ∀ b ∈ epcFars x, a.1 ≠ b.1 → a.2 ≠ b.2
  respected := { aim := .flowsOnBearers, ids := [1, 2, 3], value := [2, 5, 5, 6], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1]), (170, [0, 2])]⟩, ⟨1, 3, [(2, ie 20 [1]), (170, [0, 3])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨165, 2, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨165, 3, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 3] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩, ⟨3, 3, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 3, 10, 0, 1, 3])]⟩] }
  broken := { aim := .flowsOnBearers, ids := [1, 2, 3], value := [2, 5, 5, 6], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1]), (170, [0, 2])]⟩, ⟨1, 3, [(2, ie 20 [1]), (170, [0, 3])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨165, 2, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨165, 3, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩, ⟨3, 3, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 3, 10, 0, 1, 3])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def marLeadsToTheBearerOfItsFlow.watch : Watch marLeadsToTheBearerOfItsFlow where read := observe (aimsSeen [.flowsOnBearers])

/-- MARs of different downlink PDRs may refer to the same FAR for the access in EPC when their QoS flows are mapped to the same EPS bearer. -/
abbrev flowsOfOneBearerMayShareTheFar : Rule (AimSeen [.flowsOnBearers]) where
  sources := [⟨"29.244", "5.20.1"⟩]
  strength := .may
  actors := ["SMF", "CP function", "PGW-C"]
  applies x := twice (x.value.drop 1) = true
  demands x := someTwo (fun a b => a.1 == b.1 && a.2 == b.2) (epcFars x) = true
  respected := { aim := .flowsOnBearers, ids := [1, 2, 3], value := [2, 5, 5, 6], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1]), (170, [0, 2])]⟩, ⟨1, 3, [(2, ie 20 [1]), (170, [0, 3])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨165, 2, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨165, 3, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 3] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩, ⟨3, 3, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 3, 10, 0, 1, 3])]⟩] }
  broken := { aim := .flowsOnBearers, ids := [1, 2, 3], value := [2, 5, 5, 6], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [1]), (170, [0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1]), (170, [0, 2])]⟩, ⟨1, 3, [(2, ie 20 [1]), (170, [0, 3])]⟩, ⟨165, 1, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 1] ++ ie 174 [2])]⟩, ⟨165, 2, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 2] ++ ie 174 [2])]⟩, ⟨165, 3, [(171, [0]), (172, [0]), (166, ie 108 [0, 0, 0, 1] ++ ie 174 [1]), (167, ie 108 [0, 0, 0, 3] ++ ie 174 [2])]⟩, ⟨3, 1, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 1, 10, 0, 1, 1])]⟩, ⟨3, 2, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 2, 10, 0, 1, 2])]⟩, ⟨3, 3, [(44, [2, 0]), (4, ie 42 [0] ++ ie 84 [1, 0, 0, 0, 0, 3, 10, 0, 1, 3])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowsOfOneBearerMayShareTheFar.watch : Watch flowsOfOneBearerMayShareTheFar where read := observe (aimsSeen [.flowsOnBearers])


/-! ## Steering functionalities and multipath proxies -/

/-- The request activates this steering functionality, by the flag of its control information. -/
def steeringAsked (l : Elements) (functionality : Nat) : Bool := let c := l.inside 220
  if functionality = 0 then c.bit 223 1 else if functionality = 1 then c.bit 222 1 else c.bit 330 (functionality - 1)
/-- An MPQUIC-based functionality can be asked only if the UPF announced it. -/
def steeringPossible {l : List ServiceAim} (x : AimSeen l) (functionality : Nat) : Bool :=
  if functionality = 2 then x.supports .mpquicUdp else if functionality = 3 then x.supports .mpquicIp else if functionality = 4 then x.supports .mpquicEthernet else true
/-- To activate the steering functionalities that an MA PDU session needs, the SMF gives the UPF in the PFCP Session Establishment Request the MPTCP Control Information, the ATSSS-LL Control Information, and, for each MPQUIC-based functionality that the UPF announced, the MPQUIC Control Information with its flag. -/
abbrev neededSteeringIsActivated : Rule (AimSeen [.steeringNeeded]) where
  sources := [⟨"29.244", "5.20.2.1"⟩, ⟨"29.244", "5.20.2.2"⟩, ⟨"29.244", "5.20.2A.1"⟩, ⟨"29.244", "5.20.2A.2"⟩, ⟨"29.244", "5.20.3.1"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.message = .sessionEstablishmentRequest ∧ ∀ f ∈ x.value, steeringAsked x.request f.toNat = steeringPossible x f.toNat
  respected := { aim := .steeringNeeded, value := [1, 2, 3], message := .sessionEstablishmentRequest, up := [0, 0, 0, 128, 0, 0, 128, 0, 0, 16], request := [(220, ie 222 [1] ++ ie 330 [3] ++ ie 224 [1, 0])], after := [] }
  broken := { aim := .steeringNeeded, value := [1, 2, 3], message := .sessionEstablishmentRequest, up := [0, 0, 0, 128, 0, 0, 128, 0, 0, 16], request := [(220, ie 222 [1] ++ ie 330 [1])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededSteeringIsActivated.watch : Watch neededSteeringIsActivated where read := observe (aimsSeen [.steeringNeeded])

/-- The SMF asks for MPQUIC-UDP, MPQUIC-IP or MPQUIC-E only if the UPF announced this very feature. -/
abbrev mpquicNeedsItsFeature : Rule (Asked 220) where
  sources := [⟨"29.244", "5.20.2A.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := mpquicAsked x.asked ≠ []
  demands x := ∀ f ∈ mpquicAsked x.asked, x.allows (if f = 2 then .mpquicUdp else if f = 3 then .mpquicIp else .mpquicEthernet) = true
  respected := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 0, 0, 128], asked := [(220, ie 330 [1])] }
  broken := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 1], asked := [(220, ie 330 [1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mpquicNeedsItsFeature.watch : Watch mpquicNeedsItsFeature where read := observe (asked 220 (·.has 220))

/-- Besides one steering functionality, the SMF may activate the PMF functionality, and MPTCP and MPQUIC together, for the same PFCP session. -/
abbrev steeringMayBeCombined : Rule (Asked 220) where
  sources := [⟨"29.244", "5.20.2.2"⟩, ⟨"29.244", "5.20.2A.2"⟩, ⟨"29.244", "5.20.3.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.request = .sessionEstablishmentRequest
  demands x := (x.asked.inside 220).has 224 = true ∨ steeringAsked x.asked 1 = true ∧ mpquicAsked x.asked ≠ []
  respected := { request := .sessionEstablishmentRequest, asked := [(220, ie 222 [1] ++ ie 330 [3] ++ ie 224 [1, 0])] }
  broken := { request := .sessionEstablishmentRequest, asked := [(220, ie 222 [1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def steeringMayBeCombined.watch : Watch steeringMayBeCombined where read := observe (asked 220 (·.has 220))

/-- The SMF may send updated MPTCP, MPQUIC, ATSSS-LL and PMF Control Information in a PFCP Session Modification Request, for example after the PCF updated the ATSSS rules. -/
abbrev atsssControlMayBeUpdated : Rule (Service [.changesTheAtsssControl]) where
  sources := [⟨"29.244", "5.20.2.2"⟩, ⟨"29.244", "5.20.2A.2"⟩, ⟨"29.244", "5.20.3.1"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.calledFor [(.changesTheAtsssControl, [[.steeringRulesUpdated]])] = true
  demands x := x.done = true
  respected := ⟨.changesTheAtsssControl, [.steeringRulesUpdated], true⟩
  broken := ⟨.changesTheAtsssControl, [.steeringRulesUpdated], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atsssControlMayBeUpdated.watch : Watch atsssControlMayBeUpdated where read := observe (services [.changesTheAtsssControl])

/-- The UPF allocates the resources for the functionalities that the PFCP Session Establishment Request activates, and returns in its response the MPTCP Parameters for MPTCP, the ATSSS-LL Parameters for ATSSS-LL, the MPQUIC Parameters for the MPQUIC-based ones, and the PMF Parameters for the PMF. -/
abbrev atsssParametersAreReturned : Rule (Answered 220) where
  sources := [⟨"29.244", "5.20.2.1"⟩, ⟨"29.244", "5.20.2.2"⟩, ⟨"29.244", "5.20.2A.1"⟩, ⟨"29.244", "5.20.2A.2"⟩, ⟨"29.244", "5.20.3.1"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.request = .sessionEstablishmentRequest
  demands x := (steeringAsked x.asked 0 = true → (x.given.inside 221).has 226 = true) ∧ (steeringAsked x.asked 1 = true → (x.given.inside 221).has 225 = true) ∧ (mpquicAsked x.asked ≠ [] → (x.given.inside 221).has 331 = true) ∧ ((x.asked.inside 220).bit 224 1 = true → (x.given.inside 221).has 227 = true)
  respected := { request := .sessionEstablishmentRequest, asked := [(113, [1]), (220, ie 222 [1] ++ ie 330 [3] ++ ie 224 [1, 0])], given := [(221, group 225 [ie 228 [2, 1, 0, 80, 10, 0, 0, 1], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]] ++ group 331 [ie 332 [2, 4, 0, 80, 2, 2, 2, 2], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]] ++ group 227 [ie 230 [2, 10, 0, 0, 1, 0, 80, 0, 81]])] }
  broken := { request := .sessionEstablishmentRequest, asked := [(113, [1]), (220, ie 222 [1] ++ ie 330 [3] ++ ie 224 [1, 0])], given := [(221, group 225 [ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atsssParametersAreReturned.watch : Watch atsssParametersAreReturned where read := observe (answered 220 (·.has 220))

/-- The Create PDR of an uplink PDR for traffic to which MPTCP or MPQUIC applies has a Multipath Applicable Indication, with the flag MTAI for MPTCP and MQAI for MPQUIC. -/
abbrev uplinkPdrSaysMultipath : Rule (AimSeen [.multipathUplink]) where
  sources := [⟨"29.244", "5.20.2.2"⟩, ⟨"29.244", "5.20.2A.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachPdr (fun p => [1, 2].all fun b => !bitOf x.value 1 b || p.elements.bit 265 b) = true
  respected := { aim := .multipathUplink, ids := [1], value := [1], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 3]), (265, [1])]⟩, ⟨3, 3, [(44, [2, 0]), (4, ie 42 [1])]⟩] }
  broken := { aim := .multipathUplink, ids := [1], value := [2], message := .sessionEstablishmentRequest, after := [⟨1, 1, [(2, ie 20 [0] ++ ie 21 [5]), (95, [0]), (108, [0, 0, 0, 3]), (265, [1])]⟩, ⟨3, 3, [(44, [2, 0]), (4, ie 42 [1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uplinkPdrSaysMultipath.watch : Watch uplinkPdrSaysMultipath where read := observe (aimsSeen [.multipathUplink])

/-- Each deed with the circumstances that call for it. -/
def multipathTrafficGoesThroughTheProxyCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.proxiesTheConnection, [[.mptcpUsed], [.mpquicUsed]]), (.handsToTheProxy, [[.mptcpTraffic]]), (.usesTheSessionEntry, [[.mptcpTraffic], [.mpquicTraffic]])]
/-- With MPTCP or an MPQUIC-based steering functionality, the proxy in the UPF stands between the UE and the remote host. The UPF hands the MPTCP traffic that it detects to the MPTCP Proxy, and each proxy handles the packets with its stored session entry. -/
abbrev multipathTrafficGoesThroughTheProxy : Rule (Service [.proxiesTheConnection, .handsToTheProxy, .usesTheSessionEntry]) where
  sources := [⟨"29.244", "5.20.2.3"⟩, ⟨"29.244", "5.20.2.4"⟩, ⟨"29.244", "5.20.2A.3"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.calledFor multipathTrafficGoesThroughTheProxyCases = true
  demands x := x.done = true
  respected := ⟨.proxiesTheConnection, [.mptcpUsed], true⟩
  broken := ⟨.proxiesTheConnection, [.mptcpUsed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multipathTrafficGoesThroughTheProxy.watch : Watch multipathTrafficGoesThroughTheProxy where read := observe (services [.proxiesTheConnection, .handsToTheProxy, .usesTheSessionEntry])

def proxyEntries (s : PfcpStep) : List ProxyEntry := match s.happens with | .acts _ (.storesProxyEntry x) => [x] | _ => []
/-- What the entry has to hold. -/
def ProxyEntry.needed (x : ProxyEntry) : List ProxyItem :=
  let source : List ProxyItem := if x.routable then [.routableAddress, .sourcePort] else [.ueAddress, .sourcePort]
  match x.protocol with
  | .mptcp => [.linkAddresses, .remoteHost] ++ source
  | .mpquicUdp => [.linkAddresses, .proxyAddress, .flowId, .remoteHost, .ueAddress] ++ source
  | .mpquicIp | .mpquicEthernet => [.linkAddresses, .proxyAddress, .flowId]
/-- Once a multipath connection is set up, the proxy stores a session entry. For MPTCP: the link-specific addresses and ports, the address of the remote host and its port, and, with its port, the address that it uses for the translation, the one of the UE or an N6 routable one. For MPQUIC: the link-specific addresses and ports, the address and port of the proxy, and the QFI; for MPQUIC-UDP also the remote host, and the address and port used towards it, the one of the UE, with a routable one if its own is not. -/
abbrev proxyStoresItsEntry : Rule (ProxyEntry) where
  sources := [⟨"29.244", "5.20.2.3"⟩, ⟨"29.244", "5.20.2A.3"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := ∀ i ∈ x.needed, i ∈ x.stored
  respected := ⟨.mptcp, true, [.linkAddresses, .remoteHost, .routableAddress, .sourcePort]⟩
  broken := ⟨.mpquicUdp, false, [.linkAddresses, .proxyAddress, .remoteHost, .flowId]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proxyStoresItsEntry.watch : Watch proxyStoresItsEntry where read := observe proxyEntries

/-- For MPTCP and for the MPQUIC-based functionalities, a UPF may use an N6 routable IP address for the IP translation instead of the address of the UE. -/
abbrev routableAddressMayBeUsed : Rule (Service [.translatesWithARoutableAddress]) where
  sources := [⟨"29.244", "5.20.2.3"⟩, ⟨"29.244", "5.20.2A.3"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies x := x.calledFor [(.translatesWithARoutableAddress, [[.mptcpUsed], [.mpquicUsed]])] = true
  demands x := x.done = true
  respected := ⟨.translatesWithARoutableAddress, [.mptcpUsed], true⟩
  broken := ⟨.translatesWithARoutableAddress, [.mptcpUsed], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def routableAddressMayBeUsed.watch : Watch routableAddressMayBeUsed where read := observe (services [.translatesWithARoutableAddress])

/-- Each deed with the circumstances that call for it. -/
def multipathTrafficMayBeDetectedCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.detectsMultipathByThePdr, [[.uplinkMultipath]]), (.detectsMultipathByItsAddresses, [[.uplinkMultipath]]), (.detectsMultipathByTheMar, [[.downlinkMultipath]]), (.detectsMultipathByItsDestination, [[.downlinkMultipath]])]
/-- The UPF may detect the uplink packets to which MPTCP or an MPQUIC-based functionality applies by the Multipath Applicable Indication of their PDR, or, as it chooses, by the addresses of the packets; and the downlink ones by the MAR, or by the destination address. -/
abbrev multipathTrafficMayBeDetected : Rule (Service [.detectsMultipathByThePdr, .detectsMultipathByItsAddresses, .detectsMultipathByTheMar, .detectsMultipathByItsDestination]) where
  sources := [⟨"29.244", "5.20.2.4"⟩, ⟨"29.244", "5.20.2A.4"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies x := x.calledFor multipathTrafficMayBeDetectedCases = true
  demands x := x.done = true
  respected := ⟨.detectsMultipathByThePdr, [.uplinkMultipath], true⟩
  broken := ⟨.detectsMultipathByThePdr, [.uplinkMultipath], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multipathTrafficMayBeDetected.watch : Watch multipathTrafficMayBeDetected where read := observe (services [.detectsMultipathByThePdr, .detectsMultipathByItsAddresses, .detectsMultipathByTheMar, .detectsMultipathByItsDestination])

/-- The proxy types of the MPQUIC Address Information that the UPF returns. By 6.1.4 of TS 24.193: 2 MPQUIC-UDP, 3 MPQUIC-IP, 4 both of them, 5 MPQUIC-E. -/
def mpquicProxies (l : Elements) : List Nat := (((l.inside 221).inside 331).contents 332).map fun o => (o.getD 1 0).toNat
/-- When MPQUIC-UDP and MPQUIC-IP are both activated, the UPF returns either one MPQUIC Address Information, whose proxy type stands for both, or two of them, one for each; and one pair of link-specific addresses, which serves both. -/
abbrev proxyTypeSaysWhatItServes : Rule (Answered 220) where
  sources := [⟨"29.244", "5.20.2A.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := mpquicAsked x.asked = [2, 3]
  demands x := (mpquicProxies x.given = [4] ∨ mpquicProxies x.given = [2, 3] ∨ mpquicProxies x.given = [3, 2]) ∧ (((x.given.inside 221).inside 331).contents 229).length = 1
  respected := { request := .sessionEstablishmentRequest, asked := [(113, [1]), (220, ie 330 [3])], given := [(221, group 331 [ie 332 [2, 2, 0, 80, 2, 2, 2, 2], ie 332 [2, 3, 0, 80, 2, 2, 2, 2], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]])] }
  broken := { request := .sessionEstablishmentRequest, asked := [(113, [1]), (220, ie 330 [3])], given := [(221, group 331 [ie 332 [2, 2, 0, 80, 2, 2, 2, 2], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proxyTypeSaysWhatItServes.watch : Watch proxyTypeSaysWhatItServes where read := observe (answered 220 (·.has 220))

/-- For MPQUIC-UDP and MPQUIC-IP used at the same time, the UPF may give one common MPQUIC Address Information. -/
abbrev proxyAddressesMayBeCommon : Rule (Answered 220) where
  sources := [⟨"29.244", "5.20.2A.2"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies x := mpquicAsked x.asked = [2, 3]
  demands x := mpquicProxies x.given = [4]
  respected := { request := .sessionEstablishmentRequest, asked := [(113, [1]), (220, ie 330 [3])], given := [(221, group 331 [ie 332 [2, 4, 0, 80, 2, 2, 2, 2], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]])] }
  broken := { request := .sessionEstablishmentRequest, asked := [(113, [1]), (220, ie 330 [3])], given := [(221, group 331 [ie 332 [2, 2, 0, 80, 2, 2, 2, 2], ie 332 [2, 3, 0, 80, 2, 2, 2, 2], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def proxyAddressesMayBeCommon.watch : Watch proxyAddressesMayBeCommon where read := observe (answered 220 (·.has 220))

/-- The UPF gives IPv4 and IPv6 addresses: for each of its MPQUIC proxies, and link-specific ones for the 3GPP and for the non-3GPP access. -/
def bothFamiliesGiven (l : Elements) : Bool := let p := (l.inside 221).inside 331
  p.has 332 && (p.contents 332).all (fun o => bitOf o 1 1 && bitOf o 1 2) && p.has 229 && (p.contents 229).all fun o => [1, 2, 3, 4].all (bitOf o 1)
/-- For MPQUIC-UDP or MPQUIC-IP in an MA PDU session of type IPv4v6, the UPF allocates an IPv4 and an IPv6 address of the proxy, and IPv4 and IPv6 link-specific addresses for each of the two accesses. -/
abbrev dualStackGetsBothFamilies : Rule (Answered 220) where
  sources := [⟨"29.244", "5.20.2A.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := (x.asked.contents 113).map lowBits = [3] ∧ (2 ∈ mpquicAsked x.asked ∨ 3 ∈ mpquicAsked x.asked)
  demands x := bothFamiliesGiven x.given = true
  respected := { request := .sessionEstablishmentRequest, asked := [(113, [3]), (220, ie 330 [3])], given := [(221, group 331 [ie 332 [3, 4, 0, 80, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ie 229 [15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])] }
  broken := { request := .sessionEstablishmentRequest, asked := [(113, [3]), (220, ie 330 [3])], given := [(221, group 331 [ie 332 [2, 4, 0, 80, 2, 2, 2, 2], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dualStackGetsBothFamilies.watch : Watch dualStackGetsBothFamilies where read := observe (answered 220 (·.has 220))

/-- For MPQUIC-E in an Ethernet MA PDU session, a UPF that supports it should allocate an IPv4 and an IPv6 address of the proxy, and IPv4 and IPv6 link-specific addresses for each of the two accesses. -/
abbrev ethernetShouldGetBothFamilies : Rule (Answered 220) where
  sources := [⟨"29.244", "5.20.2A.2"⟩]
  strength := .should
  actors := ["UPF", "UP function"]
  applies x := (x.asked.contents 113).map lowBits = [5] ∧ 4 ∈ mpquicAsked x.asked ∧ x.allows .mpquicEthernet = true
  demands x := bothFamiliesGiven x.given = true
  respected := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 0, 0, 0, 0, 0, 32], asked := [(113, [5]), (220, ie 330 [4])], given := [(221, group 331 [ie 332 [3, 5, 0, 80, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ie 229 [15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])] }
  broken := { request := .sessionEstablishmentRequest, up := some [0, 0, 0, 0, 0, 0, 0, 0, 0, 32], asked := [(113, [5]), (220, ie 330 [4])], given := [(221, group 331 [ie 332 [2, 5, 0, 80, 2, 2, 2, 2], ie 229 [5, 1, 1, 1, 1, 1, 1, 1, 1]])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ethernetShouldGetBothFamilies.watch : Watch ethernetShouldGetBothFamilies where read := observe (answered 220 (·.has 220))

/-- Each deed with the circumstances that call for it. -/
def mpquicProxyRelaysCases : List (ServiceDeed × List (List ServiceCircumstance)) := [(.sendsTheUnwrappedPayload, [[.mpquicUplink]]), (.wrapsThePayload, [[.mpquicDownlink]]), (.usesTheConnectionOfTheFlow, [[.mpquicDownlink]]), (.usesTheFamilyOfTheConnection, [[.mpquicUplink, .udpInADualStackSession]])]
/-- An MPQUIC proxy takes the payload out of the HTTP datagrams of the UE and sends it over N6, and does the reverse in the downlink, through the multipath QUIC connection of the QoS flow. For MPQUIC-UDP in an IPv4v6 session, the header that it adds has the IPv4 or the IPv6 address of the PDU session, as the QUIC connection that carried the payload was made with IPv4 or IPv6 addresses. -/
abbrev mpquicProxyRelays : Rule (Service [.sendsTheUnwrappedPayload, .wrapsThePayload, .usesTheConnectionOfTheFlow, .usesTheFamilyOfTheConnection]) where
  sources := [⟨"29.244", "5.20.2A.4"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.calledFor mpquicProxyRelaysCases = true
  demands x := x.done = true
  respected := ⟨.sendsTheUnwrappedPayload, [.mpquicUplink], true⟩
  broken := ⟨.sendsTheUnwrappedPayload, [.mpquicUplink], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mpquicProxyRelays.watch : Watch mpquicProxyRelays where read := observe (services [.sendsTheUnwrappedPayload, .wrapsThePayload, .usesTheConnectionOfTheFlow, .usesTheFamilyOfTheConnection])

end FiveG.Pfcp
