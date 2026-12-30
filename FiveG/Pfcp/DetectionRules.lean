import FiveG.Pfcp.NodeNotes
import FiveG.Pfcp.RuleReading
import FiveG.Pfcp.SessionFeatures

/-! Packet detection: what a PDR has and with which rules it is associated, how the UP function finds the PDR of a packet, Traffic Endpoints, packet filters and the detection of applications (29.244 5.2.1, 5.2.1A), and what 5.13.3A and 5.13.4 ask in the same way for Ethernet Packet Filters. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## Sessions and their rules -/

/-- To what a PFCP session corresponds. `epc`: in EPC, otherwise in 5GC.
From: 29.244 5.2.1 -/
structure SessionStands where
  epc : Bool
  meaning : SessionMeaning
deriving DecidableEq
def sessionsStand (s : PfcpStep) : List SessionStands := match s.happens with
  | .acts _ (.sessionStandsFor e m) => [⟨e, m⟩]
  | _ => []

/-- A PFCP session may correspond, for EPC, to a PDN connection, a TDF session, or be a standalone one tied to neither; for 5GC, to a PDU session, an MBS session, or be a standalone one tied to no PDU session. -/
abbrev sessionMayCorrespondTo : Rule SessionStands where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.meaning ∈ (if x.epc = true then [.pdnConnection, .tdfSession, .standalone] else [.pduSession, .mbsSession, .standalone])
  respected := ⟨false, .pduSession⟩
  broken := ⟨false, .tdfSession⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionMayCorrespondTo.watch : Watch sessionMayCorrespondTo where read := observe sessionsStand

/-- Each PDR has a PDI, and the PDI gives the source interface of the incoming packets. -/
abbrev pdrHasItsPdi : Rule (RuleAsked 1) where
  sources := [⟨"29.244", "5.2.1"⟩, ⟨"29.244", "5.2.1A.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.given.pdi.has 20 = true
  respected := ⟨{ sent := [(29, [0, 0, 0, 1]), (2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])], rule := [(29, [0, 0, 0, 1]), (2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])] }⟩
  broken := ⟨{ sent := [(29, [0, 0, 0, 1]), (108, [0, 0, 0, 1])], rule := [(29, [0, 0, 0, 1]), (108, [0, 0, 0, 1])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdrHasItsPdi.watch : Watch pdrHasItsPdi where read := observe (rulesAsked 1)

/-- Each PDR has one and only one FAR, and at most one MAR. The FARs of a PDR with a MAR are in the MAR, and the one of a PDR that activates predefined rules may be among them. -/
abbrev pdrHasOneFar : Rule (RuleAsked 1) where
  sources := [⟨"29.244", "5.2.1"⟩, ⟨"29.244", "5.2.3.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := (x.given.rule.contents 108).length ≤ 1 ∧ (x.given.rule.contents 170).length ≤ 1 ∧ (x.given.rule.has 108 = true ∨ x.given.rule.has 170 = true ∨ x.given.rule.has 106 = true)
  respected := ⟨{ sent := [(29, [0, 0, 0, 1]), (2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])], rule := [(29, [0, 0, 0, 1]), (2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])] }⟩
  broken := ⟨{ sent := [(29, [0, 0, 0, 1]), (2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1]), (108, [0, 0, 0, 2])], rule := [(29, [0, 0, 0, 1]), (2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1]), (108, [0, 0, 0, 2])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdrHasOneFar.watch : Watch pdrHasOneFar where read := observe (rulesAsked 1)

/-- The elements by which a PDI identifies its PFCP session: Local F-TEID, UE IP Address, Traffic Endpoint ID, Framed-Route, Framed-IPv6-Route, Ethernet PDU Session Information, MBS Session Identifier, Local Ingress Tunnel, Mapped N6 IP Address. The text names a few and leaves the list open: the others are those that one session alone has. -/
def identifyingTypes : List Nat := [21, 93, 131, 153, 155, 142, 305, 308, 350]

/-- The PDI of every PDR identifies the PFCP session, by a Traffic Endpoint ID or equivalent information such as the UE IP address, the Local F-TEID or a Framed-Route. The exception is the PDR with all its match fields wildcarded. For unsolicited application reporting (5.4.11), a TDF has a session tied to no TDF session, whose PDIs have an Application ID and no UE IP address: over Sxc, such a PDR has nothing to identify, and is not judged here. -/
abbrev pdrIdentifiesItsSession : Rule (RuleAsked 1) where
  sources := [⟨"29.244", "5.2.1"⟩, ⟨"29.244", "5.4.11"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.given.pdi.any (fun e => e.1 != 20) = true ∧ ¬(x.given.on.contains .sxc = true ∧ x.given.pdi.has 24 = true)
  demands x := x.given.pdi.any (fun e => identifyingTypes.contains e.1) = true
  respected := ⟨{ sent := [(29, [0, 0, 0, 1]), (2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])], rule := [(29, [0, 0, 0, 1]), (2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])] }⟩
  broken := ⟨{ sent := [(29, [0, 0, 0, 1]), (2, ie 20 [1] ++ ie 22 [97]), (108, [0, 0, 0, 1])], rule := [(29, [0, 0, 0, 1]), (2, ie 20 [1] ++ ie 22 [97]), (108, [0, 0, 0, 1])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdrIdentifiesItsSession.watch : Watch pdrIdentifiesItsSession where read := observe (rulesAsked 1)

/-- What a PDR may have besides its source interface and its FAR: other rules, and what its packets have to match, given in the PDI or by Traffic Endpoints. `endpoint`: a Traffic Endpoint ID; `severalEndpoints`: more than one.
From: 29.244 5.2.1, 29.244 5.2.1A.1, 29.244 5.2.1A.2, 29.244 5.13.1 -/
inductive PdrOption where
  | qer
  | urr
  | mar
  | fteid
  | networkInstance
  | ueAddress
  | sdfFilter
  | application
  | endpoint
  | severalEndpoints
  | qfi
  | ethernetFilter
  | ethernetSession
  | dnsFilter
deriving DecidableEq
def PdrOption.all : List PdrOption := [.qer, .urr, .mar, .fteid, .networkInstance, .ueAddress, .sdfFilter, .application, .endpoint, .severalEndpoints, .qfi, .ethernetFilter, .ethernetSession, .dnsFilter]
def PdrOption.taken (o : PdrOption) (g : RuleGiven) : Bool :=
  let pdi := g.sent.inside 2
  match o with
  | .qer => g.sent.has 109 | .urr => g.sent.has 81 | .mar => g.sent.has 170
  | .fteid => pdi.has 21 | .networkInstance => pdi.has 22 | .ueAddress => pdi.has 93 | .sdfFilter => pdi.has 23 | .application => pdi.has 24
  | .endpoint => pdi.has 131 | .severalEndpoints => 2 ≤ (pdi.contents 131).length
  | .qfi => pdi.has 124 | .ethernetFilter => pdi.has 132 | .ethernetSession => pdi.has 142 | .dnsFilter => pdi.has 294
/-- When the option is open: a MAR for downlink traffic in 5GC; a Traffic Endpoint when the UP function supports the PDI Optimization, several with MTE; a QFI, an Ethernet Packet Filter or a DNS Query Filter in 5GC, and there an Ethernet PDU Session Information in a downlink PDR. -/
def PdrOption.isOpen (o : PdrOption) (g : RuleGiven) : Bool := match o with
  | .mar | .ethernetSession => g.fiveG && ((g.rule.inside 2).first 20).any (lowBits · != 0)
  | .endpoint => g.supports .pdiOptimization
  | .severalEndpoints => g.supports .pdiOptimization && g.supports .severalEndpoints
  | .qfi | .ethernetFilter | .dnsFilter => g.fiveG
  | _ => true
def pdrOptions : PfcpStep → List (OptionTaken PdrOption) := optionsTaken 1 PdrOption.all PdrOption.taken

/-- A PDR may be associated with QERs and URRs, and for the downlink traffic of an MA PDU session with a MAR. Its packets are requested to match a combination of Local F-TEID, Network Instance, UE IP addresses, SDF Filters and Application ID; in 5GC also QFIs, Ethernet Packet Filters, an Ethernet PDU Session Information and DNS Query Filters. These parameters may be given in the PDI, or, if the UP function supports the PDI Optimization, by a Traffic Endpoint, and by several if it supports MTE. -/
abbrev pdrMayHave : Rule (OptionTaken PdrOption) where
  sources := [⟨"29.244", "5.2.1"⟩, ⟨"29.244", "5.2.1A.1"⟩, ⟨"29.244", "5.2.1A.2"⟩, ⟨"23.501", "5.8.2.4.2"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.option.isOpen x.given = true
  demands x := x.taken = true
  respected := ⟨.qer, true, { sent := [(2, ie 20 [1]), (109, [0, 0, 0, 1])], rule := [(2, ie 20 [1]), (109, [0, 0, 0, 1])] }⟩
  broken := ⟨.qer, false, { sent := [(2, ie 20 [1])], rule := [(2, ie 20 [1])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdrMayHave.watch : Watch pdrMayHave where read := observe pdrOptions

/-- A PDR names a MAR only for downlink traffic in 5GC, a Traffic Endpoint only if the UP function supports the PDI Optimization, more than one only if it supports MTE too; it has a QFI, an Ethernet Packet Filter or a DNS Query Filter only in 5GC, and an Ethernet PDU Session Information only there and in a downlink PDR. -/
abbrev pdrOptionsNeedTheirCondition : Rule (OptionTaken PdrOption) where
  sources := [⟨"29.244", "5.2.1"⟩, ⟨"29.244", "5.2.1A.1"⟩, ⟨"29.244", "5.2.1A.2"⟩, ⟨"29.244", "5.13.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.taken = true
  demands x := x.option.isOpen x.given = true
  respected := ⟨.qfi, true, { sent := [(2, ie 20 [0] ++ ie 124 [1])], rule := [(2, ie 20 [0] ++ ie 124 [1])] }⟩
  broken := ⟨.qfi, true, { on := [.sxb], sent := [(2, ie 20 [0] ++ ie 124 [1])], rule := [(2, ie 20 [0] ++ ie 124 [1])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdrOptionsNeedTheirCondition.watch : Watch pdrOptionsNeedTheirCondition where read := observe pdrOptions

/-- The elements that a PDR, or a FAR for its BAR, uses to name another rule: the kind of the one that names, the type, and the kind of the rule named. -/
def references : List (Nat × Nat × Nat) := [(1, 108, 3), (1, 81, 6), (1, 109, 7), (1, 170, 165), (3, 88, 85)]
/-- The rules that these rules name are among them, but for predefined ones. -/
def namesResolve (rules : List SessionRule) : Bool := rules.all fun r => references.all fun t => t.1 != r.kind || (r.elements.contents t.2.1).all fun o => isPredefined o || (ruleWith rules t.2.2 (number o)).isSome

/-- A FAR, QER, URR or MAR is associated only with PDRs of the same PFCP session, and the BAR that a FAR names is created in this session: the rules that a session names, unless they are predefined, are its own. -/
abbrev rulesStayInTheirSession : Rule SessionAsked where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.after ≠ []
  demands x := namesResolve x.after = true
  respected := { establishes := true, after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [4, 0]), (88, [1])]⟩, ⟨85, 1, []⟩] }
  broken := { establishes := true, after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rulesStayInTheirSession.watch : Watch rulesStayInTheirSession where read := observe sessionsAsked

/-- A Rule ID identifies one rule of its type in a session, for a PDR, FAR, BAR, QER, URR or MAR, and a Traffic Endpoint ID is unique in the session. -/
abbrev ruleIdsAreUnique : Rule SessionAsked where
  sources := [⟨"29.244", "5.2.1"⟩, ⟨"29.244", "5.2.1A.2"⟩, ⟨"23.501", "5.8.5.3"⟩, ⟨"23.501", "5.8.5.4"⟩, ⟨"23.501", "5.8.5.5"⟩, ⟨"23.501", "5.8.5.6"⟩, ⟨"23.501", "5.8.5.8"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.after ≠ []
  demands x := twice ((x.after.filter fun r => r.kind != 212).map fun r => (r.kind, r.id)) = false
  respected := { establishes := true, after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0])]⟩] }
  broken := { establishes := true, after := [⟨1, 1, [(2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨1, 1, [(2, ie 20 [0]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruleIdsAreUnique.watch : Watch ruleIdsAreUnique where read := observe sessionsAsked

/-- Each of these PDRs is asked to have an F-TEID or a UE IP address of its own, that the UP function chooses. -/
def choosesItsOwn (rules : List SessionRule) (pdr : SessionRule) : Bool := (detection rules pdr).any fun e => e.1 == 21 && choosesFteid e.2 && (chooseIdOf e.2).isNone
/-- Two PDRs with the same match fields and the same values. -/
def sameMatch (rules : List SessionRule) (a b : SessionRule) : Bool :=
  let l := (detection rules a).filter (·.1 != 131); let m := (detection rules b).filter (·.1 != 131)
  !choosesItsOwn rules a && sameElements 1 l m
/-- Some two elements of the list satisfy `f`. -/
def someTwo {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => false
  | a :: l => l.any (f a) || someTwo f l

/-- The CP function provisions no two PDRs with the same match fields and the same values in the PDI. Two PDRs that each ask the UP function for an F-TEID of their own differ by it. -/
abbrev noTwoPdrsWithTheSameMatch : Rule SessionAsked where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.after ≠ []
  demands x := someTwo (sameMatch x.after) (pdrsIn x.after) = false
  respected := { establishes := true, after := [⟨1, 1, [(2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2] ++ ie 24 [1]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0])]⟩] }
  broken := { establishes := true, after := [⟨1, 1, [(2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTwoPdrsWithTheSameMatch.watch : Watch noTwoPdrsWithTheSameMatch where read := observe sessionsAsked

/-- Two PDRs that have a match field in common besides the source interface, and not all. -/
def sharesAPart (rules : List SessionRule) (a b : SessionRule) : Bool :=
  !sameMatch rules a b && (detection rules a).any fun e => e.1 != 20 && (detection rules b).contains e

/-- PDRs of one session may have the same values for some of their match fields, but not all, and may overlap, for example when a match field has a value in one and is not there in the other. -/
abbrev pdrsMayShareMatchFields : Rule SessionAsked where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := 2 ≤ (pdrsIn x.after).length
  demands x := someTwo (sharesAPart x.after) (pdrsIn x.after) = true
  respected := { establishes := true, after := [⟨1, 1, [(2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2] ++ ie 24 [1]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0])]⟩] }
  broken := { establishes := true, after := [⟨1, 1, [(2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])]⟩, ⟨1, 2, [(2, ie 20 [0] ++ ie 21 [1, 0, 0, 0, 1, 10, 0, 0, 2]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdrsMayShareMatchFields.watch : Watch pdrsMayShareMatchFields where read := observe sessionsAsked

def sessionsCompared (s : PfcpStep) : List SessionsCompared := match s.happens with
  | .acts _ (.comparesSessions x) => [x]
  | _ => []

/-- A user plane packet can match PDRs of one PFCP session only: the PDRs of different sessions do not overlap, unless the text makes an exception. -/
abbrev sessionsDoNotOverlap : Rule SessionsCompared where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.carryOn = false ∧ x.multicast = false ∧ x.mbs = false ∧ x.wildcard = false
  demands x := x.overlap = false
  respected := { overlap := false }
  broken := { overlap := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionsDoNotOverlap.watch : Watch sessionsDoNotOverlap where read := observe sessionsCompared

/-- PDRs of different sessions may overlap when they have the Packet Replication and Detection Carry-On Information, when they are downlink PDRs with an IP multicast address or with an MBS Session Identifier in the PDI, or when one of them has all its match fields wildcarded. -/
abbrev theseSessionsMayOverlap : Rule SessionsCompared where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.carryOn = true ∨ x.multicast = true ∨ x.mbs = true ∨ x.wildcard = true
  demands x := x.overlap = true
  respected := { overlap := true, carryOn := true }
  broken := { overlap := false, mbs := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def theseSessionsMayOverlap.watch : Watch theseSessionsMayOverlap where read := observe sessionsCompared

/-- The PDR has no match field: its PDI has only the source interface. -/
def isWildcard (pdr : SessionRule) : Bool := (pdr.elements.inside 2).all (·.1 == 20)

/-- To control the packets that match no PDR of any other session, the CP function may provision, in a separate PFCP session, a PDR with all its match fields wildcarded, whose FAR sends the packets to the CP function or drops them. -/
abbrev wildcardPdrMayCatchTheRest : Rule (GoalSeen [.unmatchedPackets]) where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.after.any (·.kind == 1) = true ∧ ∀ p ∈ pdrsIn x.after, isWildcard p = true ∧ (farsOf x.after p).any (fun f => acts f 1 1 || acts f 1 2 && destinationOf f == some 3) = true
  respected := { goal := .unmatchedPackets, ids := [1], after := [⟨1, 1, [(29, [0, 0, 0, 255]), (2, ie 20 [1]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [1, 0])]⟩] }
  broken := { goal := .unmatchedPackets, ids := [1], after := [⟨1, 1, [(29, [0, 0, 0, 255]), (2, ie 20 [1] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [1, 0])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wildcardPdrMayCatchTheRest.watch : Watch wildcardPdrMayCatchTheRest where read := observe (goalsSeen [.unmatchedPackets])

/-! ## QERs of several sessions -/

def qersCorrelated (s : PfcpStep) : List QerCorrelation := match s.happens with
  | .acts _ (.correlatesQers x) => [x]
  | _ => []

/-- The QERs with the same QER Correlation ID in several PFCP sessions are provisioned in each of them with the same contents. -/
abbrev correlatedQersAreTheSame : Rule QerCorrelation where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := ∀ a ∈ x.contents, ∀ b ∈ x.contents, a = b
  respected := { use := .apnAmbr, contents := [ie 26 [1], ie 26 [1]], concerned := [1, 2], linked := [1, 2] }
  broken := { use := .apnAmbr, contents := [ie 26 [1], ie 26 [2]], concerned := [1, 2], linked := [1, 2] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def correlatedQersAreTheSame.watch : Watch correlatedQersAreTheSame where read := observe qersCorrelated

/-- The APN-AMBR is enforced with QERs that have the same QER Correlation ID and are associated with all the PDRs of the non-GBR bearers of all the PDN connections of the UE to the same APN; APN rate control, with such QERs associated with all the PDRs of all these PDN connections. -/
abbrev correlationCoversAllPdrs : Rule QerCorrelation where
  sources := [⟨"29.244", "5.2.1"⟩, ⟨"29.244", "5.4.15.3"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.use ∈ [.apnAmbr, .apnRateControl]
  demands x := ∀ p ∈ x.concerned, p ∈ x.linked
  respected := { use := .apnRateControl, contents := [ie 94 [1, 0, 0, 9], ie 94 [1, 0, 0, 9]], concerned := [1, 2], linked := [1, 2] }
  broken := { use := .apnAmbr, contents := [ie 26 [1], ie 26 [1]], concerned := [1, 2, 3], linked := [1, 2] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def correlationCoversAllPdrs.watch : Watch correlationCoversAllPdrs where read := observe qersCorrelated

/-- The QER Correlation ID serves only to enforce limits for an APN when the UE is in EPC: the APN-AMBR, and, as the clause on packet rates asks, APN rate control. While the UE is in 5GC, it is given only for a PDU session that may move to EPC. -/
abbrev correlationIsForAnApn : Rule QerCorrelation where
  sources := [⟨"29.244", "5.2.1"⟩, ⟨"29.244", "5.4.15.3"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.use ∈ [.apnAmbr, .apnRateControl] ∧ (x.ueInEpc = true ∨ x.mayMove = true)
  respected := { use := .apnAmbr, contents := [ie 26 [1], ie 26 [1]], concerned := [1, 2], linked := [1, 2] }
  broken := { use := .apnAmbr, ueInEpc := false, contents := [ie 26 [1], ie 26 [1]], concerned := [1, 2], linked := [1, 2] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def correlationIsForAnApn.watch : Watch correlationIsForAnApn where read := observe qersCorrelated

/-- The CP function may give the QER Correlation ID over N4 for a PDU session that may move to EPC later. -/
abbrev correlationMayComeBeforeAMove : Rule QerCorrelation where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.mayMove = true
  demands x := x.ueInEpc = false ∧ x.contents ≠ []
  respected := { use := .apnAmbr, ueInEpc := false, mayMove := true, contents := [ie 26 [1]], concerned := [1], linked := [1] }
  broken := { use := .apnAmbr, ueInEpc := false, mayMove := true, contents := [], concerned := [1], linked := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def correlationMayComeBeforeAMove.watch : Watch correlationMayComeBeforeAMove where read := observe qersCorrelated

/-! ## Finding the PDR of a packet -/

def pdrsLookedUp (s : PfcpStep) : List PacketLookup := match s.happens with
  | .acts _ (.looksUpPdr x) => [x]
  | _ => []

/-- The UP function identifies first the PFCP session to which the packet corresponds, and then takes one PDR of this session: of those that match the packet, the one with the highest precedence, that is the lowest value. -/
abbrev highestPrecedenceIsTaken : Rule PacketLookup where
  sources := [⟨"29.244", "5.2.1"⟩, ⟨"29.244", "8.2.11"⟩, ⟨"23.501", "5.8.5.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.searched = x.session ∧ (x.selected = none → x.matching = []) ∧ ∀ i ∈ x.selected, ∃ m ∈ x.matching, m.head? = some i ∧ ∀ o ∈ x.matching, m.getD 1 0 ≤ o.getD 1 0
  respected := ⟨9, 9, [[1, 200], [2, 100]], some 2⟩
  broken := ⟨9, 9, [[1, 200], [2, 100]], some 1⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def highestPrecedenceIsTaken.watch : Watch highestPrecedenceIsTaken where read := observe pdrsLookedUp

/-- Once a PDR matches, the UP function stops, but in three cases, in which it goes on to look for PDRs of other PFCP sessions: the Detection Carry-On Indication, a downlink PDR with an IP multicast address, and a downlink PDR with an MBS Session Identifier, for PDRs with the same identifier. -/
abbrev lookupGoesOnOnlyForReplication : Rule (Handling [.looksFurther]) where
  sources := [⟨"29.244", "5.2.1"⟩, ⟨"23.501", "5.8.2.13.3.2"⟩, ⟨"23.501", "5.8.5.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.done = true ↔ .carryOn ∈ x.known ∨ .ipMulticast ∈ x.known ∨ .sameMbsSession ∈ x.known
  respected := ⟨.looksFurther, [.carryOn], true⟩
  broken := ⟨.looksFurther, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lookupGoesOnOnlyForReplication.watch : Watch lookupGoesOnOnlyForReplication where read := observe (handlings [.looksFurther])

/-- The UP function gives the lowest precedence to the PDR with all its match fields wildcarded. -/
abbrev wildcardPdrComesLast : Rule (Handling [.ranksTheWildcardLast]) where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.ranksTheWildcardLast, [], true⟩
  broken := ⟨.ranksTheWildcardLast, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wildcardPdrComesLast.watch : Watch wildcardPdrComesLast where read := observe (handlings [.ranksTheWildcardLast])

def packetsCompared (s : PfcpStep) : List PacketCompared := match s.happens with
  | .acts _ (.comparesPacket x) => [x]
  | _ => []
/-- Without mask, the header has the value of the IE; with one, it has it in the bits that the mask sets. -/
def fitsInstance (header : Octets) (instance' : List Octets) : Bool :=
  let value := instance'.getD 0 []
  let mask := instance'.getD 1 []
  let part (o : Octets) := o.zipWith (· &&& ·) mask
  if mask.isEmpty then value == header else value.length == header.length && mask.length == header.length && part value == part header

/-- A packet matches a PDR if it matches every match field, of a different IE type, that the PDI has: a field that is not there matches any value; one with several instances is matched if one of them is; an instance is matched if the packet has the same value, or, with a mask, the same value in the bits set in the mask. -/
abbrev packetMatchesEveryField : Rule PacketCompared where
  sources := [⟨"29.244", "5.2.1"⟩, ⟨"29.244", "5.13.1"⟩, ⟨"29.244", "7.5.2.2"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies _ := True
  demands x := x.matched = x.fields.all fun f => f.instances.any (fitsInstance f.header)
  respected := ⟨[⟨[[[10, 45, 0, 0], [255, 255, 0, 0]], [[10, 46, 0, 1], [255, 255, 255, 255]]], [10, 45, 0, 7]⟩, ⟨[[[17]]], [17]⟩], true⟩
  broken := ⟨[⟨[[[10, 45, 0, 0], [255, 255, 0, 0]]], [10, 45, 0, 7]⟩, ⟨[[[17]]], [6]⟩], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetMatchesEveryField.watch : Watch packetMatchesEveryField where read := observe packetsCompared

/-- The UP function drops packets that no PDR matches. -/
abbrev unmatchedPacketsShouldBeDropped : Rule (Handling [.dropsTheUnmatched]) where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .should
  actors := ["UP function"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.dropsTheUnmatched, [.ethernetSession], true⟩
  broken := ⟨.dropsTheUnmatched, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unmatchedPacketsShouldBeDropped.watch : Watch unmatchedPacketsShouldBeDropped where read := observe (handlings [.dropsTheUnmatched])

/-- Ethernet packets that match no PDR are dropped, and so are packets between PLMNs in a UPF that provides IPUPS, and uplink packets on a bearer or in a tunnel for which the binding is verified, when they match neither the SDF filters nor the application, nor in 5GC the QFI, of its uplink PDRs. -/
abbrev unmatchedPacketsAreDropped : Rule (Handling [.dropsTheUnmatched]) where
  sources := [⟨"29.244", "5.4.2"⟩, ⟨"29.244", "5.13.7"⟩, ⟨"29.244", "5.27"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := .ethernetSession ∈ x.known ∨ .betweenPlmns ∈ x.known ∨ .verified ∈ x.known
  demands x := x.done = true
  respected := ⟨.dropsTheUnmatched, [.ethernetSession], true⟩
  broken := ⟨.dropsTheUnmatched, [.verified], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unmatchedPacketsAreDropped.watch : Watch unmatchedPacketsAreDropped where read := observe (handlings [.dropsTheUnmatched])

/-- A UP function controlled by several CP functions handles their Rule IDs independently of each other. -/
abbrev ruleIdsAreKeptApart : Rule (Handling [.keepsRuleIdsApart]) where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.keepsRuleIdsApart, [], true⟩
  broken := ⟨.keepsRuleIdsApart, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruleIdsAreKeptApart.watch : Watch ruleIdsAreKeptApart where read := observe (handlings [.keepsRuleIdsApart])

/-- For an MA PDU session, the IP addresses of MPTCP traffic are translated before the FAR is applied. -/
abbrev translationComesBeforeTheFar : Rule (Handling [.translatesBeforeTheFar]) where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.translatesBeforeTheFar, [], true⟩
  broken := ⟨.translatesBeforeTheFar, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def translationComesBeforeTheFar.watch : Watch translationComesBeforeTheFar where read := observe (handlings [.translatesBeforeTheFar])

/-! ## Traffic Endpoints -/

/-- Both functions support the PDI Optimization. -/
abbrev pdiOptimizationShouldBeSupported : Rule CapabilitySupport where
  sources := [⟨"29.244", "5.2.1A.2"⟩]
  strength := .should
  actors := ["CP function", "UP function"]
  applies x := x.capability = .pdiOptimization
  demands x := x.supported = true
  respected := { side := .up, capability := .pdiOptimization, supported := true }
  broken := { side := .cp, capability := .pdiOptimization, supported := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pdiOptimizationShouldBeSupported.watch : Watch pdiOptimizationShouldBeSupported where read := observe capabilitySupports

/-- The CP function creates a Traffic Endpoint only if the UP function supports the PDI Optimization. -/
abbrev endpointNeedsTheOptimization : Rule (RuleAsked 127) where
  sources := [⟨"29.244", "5.2.1A.1"⟩, ⟨"29.244", "7.5.2.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.given.created = true
  demands x := x.given.supports .pdiOptimization = true
  respected := ⟨{ up := some [0, 2], sent := [(21, [5, 1])], rule := [(21, [5, 1])], id := 4 }⟩
  broken := ⟨{ up := some [0, 0], sent := [(21, [5, 1])], rule := [(21, [5, 1])], id := 4 }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endpointNeedsTheOptimization.watch : Watch endpointNeedsTheOptimization where read := observe (rulesAsked 127)

/-- What a Traffic Endpoint may have.
From: 29.244 5.2.1A.1 -/
inductive EndpointOption where
  | fteid
  | networkInstance
  | ueAddress
  | ethernetSession
deriving DecidableEq
def EndpointOption.taken (o : EndpointOption) (g : RuleGiven) : Bool := g.sent.has (match o with | .fteid => 21 | .networkInstance => 22 | .ueAddress => 93 | .ethernetSession => 142)

/-- A Traffic Endpoint may include a Local F-TEID, a Network Instance, UE IP addresses, and, in 5GC, an Ethernet PDU Session Information. -/
abbrev trafficEndpointMayHave : Rule (OptionTaken EndpointOption) where
  sources := [⟨"29.244", "5.2.1A.1"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.option = .ethernetSession → x.given.fiveG = true
  demands x := x.taken = true
  respected := ⟨.ueAddress, true, { sent := [(93, [2, 10, 45, 0, 2])], rule := [(93, [2, 10, 45, 0, 2])] }⟩
  broken := ⟨.fteid, false, { sent := [(93, [2, 10, 45, 0, 2])], rule := [(93, [2, 10, 45, 0, 2])] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficEndpointMayHave.watch : Watch trafficEndpointMayHave where read := observe (optionsTaken 127 [.fteid, .networkInstance, .ueAddress, .ethernetSession] EndpointOption.taken)

/-- When a PDI refers to a Traffic Endpoint, it does not give again the parameters that this Traffic Endpoint has. -/
abbrev endpointParametersAreNotRepeated : Rule (RuleAsked 1) where
  sources := [⟨"29.244", "5.2.1A.2"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.given.pdi.has 131 = true
  demands x := ∀ o ∈ x.given.pdi.contents 131, ∀ t ∈ ruleWith x.given.session 127 (number o), ∀ e ∈ t.elements, x.given.pdi.has e.1 = false
  respected := ⟨{ sent := [(2, ie 20 [1] ++ ie 131 [4]), (108, [0, 0, 0, 1])], rule := [(2, ie 20 [1] ++ ie 131 [4]), (108, [0, 0, 0, 1])], session := [⟨127, 4, [(93, [2, 10, 45, 0, 2])]⟩] }⟩
  broken := ⟨{ sent := [(2, ie 20 [1] ++ ie 131 [4] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])], rule := [(2, ie 20 [1] ++ ie 131 [4] ++ ie 93 [2, 10, 45, 0, 2]), (108, [0, 0, 0, 1])], session := [⟨127, 4, [(93, [2, 10, 45, 0, 2])]⟩] }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endpointParametersAreNotRepeated.watch : Watch endpointParametersAreNotRepeated where read := observe (rulesAsked 1)

/-- The CP function may update a Traffic Endpoint at any time. -/
abbrev trafficEndpointMayBeUpdated : Rule SessionAsked where
  sources := [⟨"29.244", "5.2.1A.2"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.before.any (·.kind == 127) = true
  demands x := x.request.has 129 = true
  respected := { request := [(129, ie 131 [4] ++ ie 22 [98])], before := [⟨1, 1, [(2, ie 20 [1] ++ ie 131 [4]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0])]⟩, ⟨127, 4, [(22, [97])]⟩], after := [⟨1, 1, [(2, ie 20 [1] ++ ie 131 [4]), (108, [0, 0, 0, 1])]⟩, ⟨3, 1, [(44, [2, 0])]⟩, ⟨127, 4, [(22, [98])]⟩] }
  broken := { before := [⟨127, 4, [(22, [97])]⟩], after := [⟨127, 4, [(22, [97])]⟩] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def trafficEndpointMayBeUpdated.watch : Watch trafficEndpointMayBeUpdated where read := observe sessionsAsked

/-- When a response brings the F-TEID that the UP function allocated for a Traffic Endpoint, the CP function updates with it the Traffic Endpoint that it has stored. -/
abbrev returnedFteidIsStored : Rule (Handling [.storesTheFteid]) where
  sources := [⟨"29.244", "5.2.1A.2"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.storesTheFteid, [], true⟩
  broken := ⟨.storesTheFteid, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def returnedFteidIsStored.watch : Watch returnedFteidIsStored where read := observe (handlings [.storesTheFteid])

/-- The CP function uses the ID of a Traffic Endpoint created in another message only once the UP function has confirmed its creation. -/
abbrev endpointShouldBeConfirmedFirst : Rule (Handling [.namesAnUnconfirmedEndpoint]) where
  sources := [⟨"29.244", "5.2.1A.2"⟩]
  strength := .should
  actors := ["CP function", "SMF"]
  applies _ := True
  demands x := x.done = false
  respected := ⟨.namesAnUnconfirmedEndpoint, [], false⟩
  broken := ⟨.namesAnUnconfirmedEndpoint, [], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endpointShouldBeConfirmedFirst.watch : Watch endpointShouldBeConfirmedFirst where read := observe (handlings [.namesAnUnconfirmedEndpoint])

/-! ## Packet filters -/

def filtersWritten (s : PfcpStep) : List FilterWritten := match s.happens with
  | .acts _ (.writesFilter x) => [x]
  | _ => []

/-- The CP function copies a Flow Description that it received from the PCRF or PCF in the PDI, whether the PDR is for uplink or downlink traffic; also in an Ethernet Packet Filter, and when the filter is bidirectional. -/
abbrev flowDescriptionIsCopied : Rule FilterWritten where
  sources := [⟨"29.244", "5.2.1A.2A"⟩, ⟨"29.244", "5.2.1A.3"⟩, ⟨"29.244", "5.13.3A"⟩, ⟨"29.244", "5.13.4"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.received ≠ []
  demands x := x.written = x.received
  respected := { received := [97, 98], written := [97, 98], side := 0 }
  broken := { received := [97, 98], written := [98, 97], side := 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowDescriptionIsCopied.watch : Watch flowDescriptionIsCopied where read := observe filtersWritten

/-- For traffic from the CP function or SGi-LAN, the "source" of the Flow Description is the CP function or SGi-LAN, and its "destination" is the UE when the traffic goes to the UE, the PDN when it goes to the PDN. -/
abbrev filterFromTheCpFunctionNamesItsEnds : Rule FilterWritten where
  sources := [⟨"29.244", "5.2.1A.2A"⟩, ⟨"29.244", "5.2.1A.3"⟩, ⟨"29.244", "5.13.3A"⟩, ⟨"29.244", "5.13.4"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.side ∈ [2, 3]
  demands x := x.sourceIsOrigin = true ∧ x.destinationIsTarget = true
  respected := { received := [97, 98], written := [97, 98], side := 3, towardsUe := false }
  broken := { written := [97, 98], side := 3, towardsUe := false, sourceIsOrigin := false, destinationIsTarget := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def filterFromTheCpFunctionNamesItsEnds.watch : Watch filterFromTheCpFunctionNamesItsEnds where read := observe filtersWritten

/-- The source and destination MAC addresses of an Ethernet Packet Filter are set as for downlink Ethernet flows, also in a bidirectional filter. -/
abbrev macAddressesAreSetAsDownlink : Rule FilterWritten where
  sources := [⟨"29.244", "5.13.3A"⟩, ⟨"29.244", "5.13.4"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.asDownlink.isSome = true
  demands x := x.asDownlink = some true
  respected := { received := [97, 98], written := [97, 98], side := 3, asDownlink := some true }
  broken := { written := [97, 98], side := 0, asDownlink := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macAddressesAreSetAsDownlink.watch : Watch macAddressesAreSetAsDownlink where read := observe filtersWritten

def filtersUsed (s : PfcpStep) : List FilterUsed := match s.happens with
  | .acts _ (.usesFilter x) => [x]
  | _ => []

/-- The UP function applies a packet filter by the Source Interface of the PDR: for ACCESS it swaps source and destination, for CORE, CP function and SGi-LAN it takes them as they are. This holds for the addresses and ports of a Flow Description, and for the MAC addresses of an Ethernet Packet Filter. -/
abbrev filterIsSwappedForTheUplink : Rule FilterUsed where
  sources := [⟨"29.244", "5.2.1A.2A"⟩, ⟨"29.244", "5.2.1A.3"⟩, ⟨"29.244", "5.13.3A"⟩, ⟨"29.244", "5.13.4"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := x.side ∈ [0, 1, 2, 3]
  demands x := x.swapped = decide (x.side = 0)
  respected := ⟨0, true, true⟩
  broken := ⟨1, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def filterIsSwappedForTheUplink.watch : Watch filterIsSwappedForTheUplink where read := observe filtersUsed

/-- A packet filter with an ID in a PDR of a request: an SDF Filter, or an Ethernet Packet Filter (`ethernet`). `defined`: another PDR of the session defines the filter with this ID already, and this one gives no other definition. `definition`: this one gives the definition too, `id`: the ID, `marked`: the flag BIDE. `taken`: in the session, this ID is the one of a filter with another definition.
From: 29.244 5.2.1A.3, 29.244 5.13.4 -/
structure SharedFilter where
  ethernet : Bool
  defined : Bool
  definition : Bool
  id : Bool
  marked : Bool := true
  taken : Bool := false
deriving DecidableEq
/-- An SDF Filter as the text of its Flow Description, its other fields, and its ID when BID is 1. -/
def readSdfFilter (o : Octets) : Octets × Option Nat :=
  let text := if bitOf o 1 1 then 2 + number ((o.drop 2).take 2) else 0
  let fields := text + (if bitOf o 1 2 then 2 else 0) + (if bitOf o 1 3 then 4 else 0) + if bitOf o 1 4 then 3 else 0
  ((o.drop 2).take fields, if bitOf o 1 5 then some (number ((o.drop (2 + fields)).take 4)) else none)
/-- An Ethernet Packet Filter: its definition, and its Ethernet Filter ID. -/
def readEthernetFilter (o : Octets) : Octets × Option Nat :=
  let l := elementsOf o
  (packed (l.filter fun e => e.1 != 138 && e.1 != 139), (l.first 138).map number)
/-- The filters of a PDR: whether it is an Ethernet one, its definition, its ID, and BIDE. -/
def filtersOf (l : Elements) : List (Bool × Octets × Option Nat × Bool) :=
  let pdi := l.inside 2
  (pdi.contents 23).map (fun o => (false, (readSdfFilter o).1, (readSdfFilter o).2, true)) ++ (pdi.contents 132).map fun o => (true, (readEthernetFilter o).1, (readEthernetFilter o).2, (elementsOf o).bit 139 1)
def sharedFilters (s : PfcpStep) : List SharedFilter := (sessionsAsked s).flatMap fun x =>
  let touched := (rulesBy (·.create) x.request ++ rulesBy (·.update) x.request).filter (·.kind == 1)
  let all := (pdrsIn x.after).map fun p => (p.id, filtersOf p.elements)
  touched.flatMap fun p => (filtersOf p.elements).filterMap fun (e, d, i, b) =>
    if i.isNone && !(e && b) then none else
      let others := all.flatMap fun q => if q.1 == p.id then [] else (q.2.filter fun f => f.1 == e && f.2.2.1 == i && !f.2.1.isEmpty).map (·.2.1)
      some ⟨e, !others.isEmpty && (d.isEmpty || others.contains d), !d.isEmpty, i.isSome, b, !d.isEmpty && others.any (· != d)⟩

/-- The first time that a session gets a bidirectional SDF Filter or Ethernet Filter, the CP function gives its definition together with an ID that identifies it among all the filters of the session; for an Ethernet Filter, it also sets the BIDE flag. -/
abbrev bidirectionalFilterIsDefinedOnce : Rule SharedFilter where
  sources := [⟨"29.244", "5.2.1A.3"⟩, ⟨"29.244", "5.13.4"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.defined = false
  demands x := x.definition = true ∧ x.id = true ∧ x.taken = false ∧ (x.ethernet = true → x.marked = true)
  respected := { ethernet := true, defined := false, definition := true, id := true }
  broken := { ethernet := false, defined := false, definition := false, id := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bidirectionalFilterIsDefinedOnce.watch : Watch bidirectionalFilterIsDefinedOnce where read := observe sharedFilters

/-- Once the filter is defined, the CP function may provision a PDR for the opposite direction with the ID of the filter alone, without giving again the definition, nor for an Ethernet Filter its properties. -/
abbrev filterMayBeNamedByItsId : Rule SharedFilter where
  sources := [⟨"29.244", "5.2.1A.3"⟩, ⟨"29.244", "5.13.4"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := x.defined = true
  demands x := x.id = true ∧ x.definition = false ∧ (x.ethernet = true → x.marked = false)
  respected := { ethernet := false, defined := true, definition := false, id := true }
  broken := { ethernet := false, defined := true, definition := true, id := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def filterMayBeNamedByItsId.watch : Watch filterMayBeNamedByItsId where read := observe sharedFilters

/-- The UP function applies a modification of a bidirectional filter to all the PDRs of the session that use it, and, after one of these PDRs is deleted, still applies the filter for the others. -/
abbrev sharedFilterServesAllItsPdrs : Rule (Handling [.appliesTheFilterChange, .keepsTheSharedFilter]) where
  sources := [⟨"29.244", "5.2.1A.3"⟩, ⟨"29.244", "5.13.4"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies _ := True
  demands x := x.done = true
  respected := ⟨.appliesTheFilterChange, [], true⟩
  broken := ⟨.keepsTheSharedFilter, [], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedFilterServesAllItsPdrs.watch : Watch sharedFilterServesAllItsPdrs where read := observe (handlings [.appliesTheFilterChange, .keepsTheSharedFilter])

/-! ## Applications -/

def applicationsLookedUp (s : PfcpStep) : List ApplicationLookup := match s.happens with
  | .acts _ (.looksForApplication x) => [x]
  | _ => []

/-- An application is detected by its PFDs if the traffic matches at least one PFD Contents; it matches a PFD Contents if it matches every property in it; it matches a property if it matches at least one of its values. -/
abbrev applicationIsDetectedByItsPfds : Rule ApplicationLookup where
  sources := [⟨"29.244", "5.2.1A.4"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.detected = x.values.any fun c => c.all fun p => p.any id
  respected := ⟨[[[false, true], [true]], [[false]]], true⟩
  broken := ⟨[[[true], [false]]], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def applicationIsDetectedByItsPfds.watch : Watch applicationIsDetectedByItsPfds where read := observe applicationsLookedUp

/-- When the PFDE feature is supported, the CP function may provision a PFD Contents that has a property with multiple values. -/
abbrev severalValuesMayBeProvisioned : Rule PfdContentsSent where
  sources := [⟨"29.244", "5.2.1A.4"⟩]
  strength := .may
  actors := ["CP function"]
  applies x := x.multipleAnnounced = true
  demands x := x.multiple = true
  respected := ⟨[0x20], true⟩
  broken := ⟨[0x01], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalValuesMayBeProvisioned.watch : Watch severalValuesMayBeProvisioned where read := observe pfdContentsSent

end FiveG.Pfcp
