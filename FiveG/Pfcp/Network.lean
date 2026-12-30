import Std.Data.TreeMap
import FiveG.Pfcp.Events

/-! What the nodes that speak PFCP remember after a course of events, and how the course is cut into steps. The watches of the node related procedures and of the PFCP sessions need it to know the situation in which a node acts.
No rule demands that a node agrees with this file. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets)

/-! ## Reading elements -/

/-- Information elements in a row: the type and the content of each.
From: 29.244 8.1.1 -/
abbrev Elements := List (Nat × Octets)
/-- The elements of a message, or in the content of a grouped element. -/
def elementsOf (o : Octets) : Elements := elementsIn o.length o
def Message.all (m : Message) : Elements := elementsOf ((m.field .elements).getD [])
def Elements.contents (l : Elements) (type : Nat) : List Octets := l.filterMap fun e => if e.1 = type then some e.2 else none
def Elements.first (l : Elements) (type : Nat) : Option Octets := (l.contents type).head?
/-- Bit `b` of octet `octet` of a content, both counted from 1. -/
def bitOf (o : Octets) (octet b : Nat) : Bool := (o.getD (octet - 1) 0).toNat / 2 ^ (b - 1) % 2 == 1
def Elements.bit (l : Elements) (type b : Nat) : Bool := (l.first type).any fun o => bitOf o 1 b

/-- The kinds of messages, and the kind of one. -/
def allKinds : List MessageKind := exchanges.flatMap (fun x => [x.1, x.2]) ++ [.versionNotSupportedResponse]
def Message.kind? (m : Message) : Option MessageKind := allKinds.find? (·.value == m.typeValue)
def Message.is (m : Message) (k : MessageKind) : Bool := m.typeValue == k.value

/-- The period that a Timer or a Graceful Release Period says, in microseconds; `none`: infinite. -/
def periodOf (o : Octets) : Option Nat :=
  let x := (o.getD 0 0).toNat; let n := x % 32
  match x / 32 with
  | 0 => some (n * 2000000)
  | 2 => some (n * 600000000)
  | 3 => some (n * 3600000000)
  | 4 => some (n * 36000000000)
  | 7 => none
  | _ => some (n * 60000000)

/-- Features of a CP function, and of a UP function, that these clauses speak of.
From: 29.244 8.2.58
Also: CP Function Features -/
inductive CpFeature where
  | loadControl
  | overloadControl
  | enhancedRelease
  | smfSetSessions
  | smfSetAssociations
  | addressUsageReporting
  | partialPfdAcceptance
  | partialSuccess
  | additionalReports
  | bundling
deriving DecidableEq
/-- The features of a UP function that these clauses speak of.
From: 29.244 8.2.25
Also: UP Function Features -/
inductive UpFeature where
  | pfdManagement
  | enhancedRelease
  | smfSetAssociations
  | sessionRestoration
  | perSliceResources
  | n6DelayMeasurement
  | partialPfdAcceptance
  | fteidAllocation
  | endMarkers
  | pdiOptimization
  | trace
  | framedRouting
  | multipleValuePfds
  | predefinedPdrs
  | addressAllocation
  | smfSetSessions
  | prefixLengths
  | qosFlowMonitoring
  | inactivityPerPdr
  | ueMeasurements
  | notificationDelay
  | bufferingDuration
  | trafficSteering
  | headerEnrichment
  | redirection
  | packetBuffering
  | quotaAction
  | deferredPdrs
  | packetCounts
  | severalEndpoints
  | quotaValidity
  | reportNumber
  | earlyData
  | anchorRelocation
  | dropNotification
  | quotaExemption
  | pauseOfCharging
  | directReporting
  | serviceChaining
  | redundantSteering
  | bufferingInModification
  | pduSets
  | extendedNotification
  | smallData
  | headerHandling
  | importanceMarking
  | groupCommunication
  | redundantTransport
  | iptv
  | timeSensitiveNetwork
  | mptcp
  | lowLayerSteering
  | pathMonitoring
  | reliableData
  | rttWithoutPmf
  | l2tp
  | mpquicUdp
  | timeSensitiveCommunication
  | directTscReporting
  | deterministicNetwork
  | tsnTalker
  | mpquicIp
  | mpquicEthernet
  | relocationBuffering
  | addressReplacement
  | dnsSteering
  | mbsCharging
  | l4sMarking
  | dynamicTraffic
  | multiplexedMedia
  | moqRelay
  | connectUdp
  | udpOption
  | congestionMonitoring
  | rateMonitoring
  | bitrateMonitoring
  | eventSubscription
  | pagingPolicyControl
  | multicastDelivery
  | jitterMeasurement
  | bundling
  | n6Tunnels
  | mappedAddresses
  | ciot
deriving DecidableEq
/-- LOAD, OVRL, EPFAR, SSET, MPAS, UIAUR, PAPFD, PSUCC, ARDR, BUNDL: octet, counted from the first of the content, and bit. -/
def CpFeature.place : CpFeature → Nat × Nat
  | .loadControl => (1, 1) | .overloadControl => (1, 2) | .enhancedRelease => (1, 3) | .smfSetSessions => (1, 4)
  | .smfSetAssociations => (1, 6) | .addressUsageReporting => (1, 8) | .partialPfdAcceptance => (2, 3) | .partialSuccess => (2, 1) | .additionalReports => (1, 7) | .bundling => (1, 5)
/-- PFDM, EPFAR, MPAS, RESPS, PSUPRM, UN6DM, PAPFD; FTUP, EMPU, PDIU, TRACE, FRRT, PFDE, ADPDP, UEIP, SSET, IP6PL, QFQM, UPIDP, ULM; DDND, DLBD, TRST, HEEU, TREU, UDBC, QUOAC, DPDRA, MNOP, MTE, VTIME, NORP, MT-EDT, ETHAR, DDDS, QUASF, NSPOC, DRQOS, AFSFC, REDSM, DBDM, PDUSM, EDBNC, MT-SDT, USHPH, PSITLM; GCOM, RTTL, IPTV, TSN, MPTCP, ATSSS-LL, GPQM, RDS, RTTWP, L2TP, MPQUIC-UDP, TSCTS, DRTSC, DETNET, CN-TL, MPQUIC-IP, MPQUIC-E; UPBER, IPREP, DNSTS, MBSCH, EML4S, DYNTR, MUXMF, MOQ, CONUDP, UDPOPT, QMCON, QMDRM, QMABR, UPSBIES, EPPPI, MBSN4, N6JEDB, BUNDL, UN6TU, UMN6IP; CIOT. -/
def UpFeature.place : UpFeature → Nat × Nat
  | .pfdManagement => (1, 6) | .enhancedRelease => (2, 8) | .smfSetAssociations => (4, 1) | .sessionRestoration => (6, 6)
  | .perSliceResources => (7, 3) | .n6DelayMeasurement => (10, 2) | .partialPfdAcceptance => (11, 7)
  | .fteidAllocation => (1, 5) | .endMarkers => (2, 1) | .pdiOptimization => (2, 2) | .trace => (2, 5) | .framedRouting => (2, 6) | .multipleValuePfds => (2, 7)
  | .predefinedPdrs => (3, 2) | .addressAllocation => (3, 3) | .smfSetSessions => (3, 4) | .prefixLengths => (4, 6) | .qosFlowMonitoring => (5, 2)
  | .inactivityPerPdr => (7, 6) | .ueMeasurements => (11, 3)
  | .notificationDelay => (1, 2) | .bufferingDuration => (1, 3) | .trafficSteering => (1, 4) | .headerEnrichment => (1, 7)
  | .redirection => (1, 8) | .packetBuffering => (2, 3) | .quotaAction => (2, 4) | .deferredPdrs => (3, 1)
  | .packetCounts => (3, 5) | .severalEndpoints => (3, 6) | .quotaValidity => (4, 3) | .reportNumber => (4, 4)
  | .earlyData => (5, 4) | .anchorRelocation => (5, 6) | .dropNotification => (5, 7) | .quotaExemption => (6, 2)
  | .pauseOfCharging => (6, 3) | .directReporting => (7, 1) | .serviceChaining => (7, 7) | .redundantSteering => (8, 1)
  | .bufferingInModification => (8, 2) | .pduSets => (9, 1) | .extendedNotification => (9, 4) | .smallData => (9, 5)
  | .headerHandling => (10, 4) | .importanceMarking => (11, 4)
  | .groupCommunication => (3, 8) | .redundantTransport => (4, 2) | .iptv => (4, 5) | .timeSensitiveNetwork => (4, 7) | .mptcp => (4, 8) | .lowLayerSteering => (5, 1) | .pathMonitoring => (5, 3) | .reliableData => (5, 8) | .rttWithoutPmf => (6, 1)
  | .l2tp => (6, 4) | .mpquicUdp => (7, 8) | .timeSensitiveCommunication => (8, 3) | .directTscReporting => (8, 4) | .deterministicNetwork => (8, 7) | .tsnTalker => (9, 2) | .mpquicIp => (10, 5) | .mpquicEthernet => (10, 6)
  | .relocationBuffering => (6, 5) | .addressReplacement => (6, 7) | .dnsSteering => (6, 8) | .mbsCharging => (10, 1)
  | .l4sMarking => (8, 8) | .dynamicTraffic => (10, 7) | .multiplexedMedia => (10, 8) | .moqRelay => (11, 2)
  | .connectUdp => (11, 1) | .udpOption => (11, 5) | .congestionMonitoring => (8, 6) | .rateMonitoring => (9, 3)
  | .bitrateMonitoring => (11, 6) | .eventSubscription => (9, 6) | .pagingPolicyControl => (7, 4) | .multicastDelivery => (7, 2)
  | .jitterMeasurement => (8, 5) | .bundling => (3, 7) | .n6Tunnels => (9, 8) | .mappedAddresses => (9, 7)
  | .ciot => (5, 5)
def cpHas (features : Octets) (f : CpFeature) : Bool := bitOf features f.place.1 f.place.2
def upHas (features : Octets) (f : UpFeature) : Bool := bitOf features f.place.1 f.place.2

/-! ## Control information -/

/-- The IE types: of the information itself, and in it of its sequence number, its metric and its validity. -/
def Control.element : Control → Nat | .load => 51 | .overload => 54 | .addressUsage => 267
def sequenceNumberType : Nat := 52
def metricType : Nat := 53
/-- Timer (Period of Validity) in an OCI, Validity Timer in a UE IP Address Usage Information. -/
def Control.validityType : Control → Option Nat | .load => none | .overload => some 55 | .addressUsage => some 269

/-- Control information as one IE says it. `validity`: how long it is valid, in microseconds; `none`: without limit. `rest`: all its elements but the sequence number. `forNode`: the AOCI flag is 1.
From: 29.244 6.2.3.3.2, 29.244 6.2.4.3.2, 29.244 7.4.4.3.1 -/
structure Information where
  number : Nat
  metric : Nat
  validity : Option Nat := none
  rest : Elements := []
  forNode : Bool := false
deriving DecidableEq
def readInformation (c : Control) (o : Octets) : Information :=
  let l := elementsOf o
  let validity := match c with
    | .load => none
    | .overload => (l.first 55).bind periodOf
    | .addressUsage => (l.first 269).map fun o => number (o.take 2) * 1000000
  ⟨number (((l.first sequenceNumberType).getD []).take 4), number (((l.first metricType).getD []).take 1), validity, l.filter (·.1 != sequenceNumberType), l.bit 110 1⟩
/-- Control information that a node has of its peer. `content`: the one of its IE. `since`: when it came, in microseconds.
From: 29.244 6.2.3.3.2.1, 29.244 6.2.4.3.2.2 -/
structure HeldInformation where
  information : Information
  content : Octets
  since : Nat
def HeldInformation.validAt (h : HeldInformation) (time : Nat) : Bool := h.information.validity.all fun v => time < h.since + v

/-! ## The rules of a PFCP session -/

/-- A kind of rule of a PFCP session: the IE types that create, update and remove one, the one of its ID, and its Rule ID Type. A Traffic Endpoint is handled in the same way, without Rule ID Type.
From: 29.244 7.5.4.1, 29.244 8.2.80 -/
structure RuleKind where
  create : Nat
  update : Nat
  remove : Nat
  idType : Nat
  ruleIdType : Option Nat
/-- PDR, FAR, URR, QER, BAR, MAR, SRR, Traffic Endpoint. -/
def ruleKinds : List RuleKind :=
  [⟨1, 9, 15, 56, some 0⟩, ⟨3, 10, 16, 108, some 1⟩, ⟨6, 13, 17, 81, some 3⟩, ⟨7, 14, 18, 109, some 2⟩, ⟨85, 86, 87, 88, some 4⟩, ⟨165, 169, 168, 170, some 5⟩, ⟨212, 213, 211, 215, some 6⟩, ⟨127, 129, 130, 131, none⟩]
/-- A rule that a CP function provisioned. `kind`: the IE type that creates it. `elements`: its elements, without its ID.
From: 29.244 6.3.2.3 -/
structure SessionRule where
  kind : Nat
  id : Nat
  elements : Elements
deriving DecidableEq

/-- The User Plane Inactivity Timer (117) in these elements, in seconds; 0 means none. -/
def inactivityTimer (l : Elements) : Nat := number (((l.first 117).getD []).take 4)
def packed (l : Elements) : Octets := l.flatMap fun e => ie e.1 e.2
def ruleOf (k : RuleKind) (content : Octets) : SessionRule := let l := elementsOf content; ⟨k.create, number ((l.first k.idType).getD []), l.filter (·.1 != k.idType)⟩
/-- The rules in these elements, by one of the three IE types of their kind. -/
def rulesBy (which : RuleKind → Nat) (l : Elements) : List SessionRule := l.flatMap fun e => match ruleKinds.find? (which · == e.1) with
  | some k => [ruleOf k e.2]
  | none => []
/-- The types of the elements, each once. -/
def typesIn (l : Elements) : List Nat := (l.map (·.1)).foldl (fun t x => if t.contains x then t else t ++ [x]) []
/-- What an update replaces: the elements of the types that it has; those with a null length are removed. -/
def replaced (old new : Elements) : Elements := (old.filter fun e => !(new.any (·.1 == e.1))) ++ new.filter fun e => !e.2.isEmpty
/-- An update of a rule. Predefined rules (106) are added and, by their name in 107, taken away. The Update Forwarding Parameters (11) and Update Duplicating Parameters (105) change what the FAR has (4, 5); the flags in them (49) are not kept. -/
def updated (old new : Elements) : Elements :=
  let nested (group change : Nat) (l : Elements) : Elements := match new.contents change with
    | [o] => (l.filter (·.1 != group)) ++ [(group, packed (replaced (elementsOf ((l.first group).getD [])) ((elementsOf o).filter (·.1 != 49))))]
    | [] => l
    | many => (l.filter (·.1 != group)) ++ many.map (group, ·)
  let names := new.contents 107
  let l := replaced old (new.filter fun e => ![11, 105, 106, 107].contains e.1)
  nested 5 105 (nested 4 11 ((l.filter fun e => !(e.1 == 106 && names.contains e.2)) ++ new.filter (·.1 == 106)))
/-- The rule refers to the rule of this kind with this ID: a PDR does so with an element of its own, or, for a Traffic Endpoint, in its PDI. -/
def SessionRule.refersTo (r : SessionRule) (k : RuleKind) (id : Nat) : Bool :=
  r.kind == 1 && ((r.elements.contents k.idType).any (number · == id) || k.create == 127 && (elementsOf ((r.elements.first 2).getD [])).any fun e => e.1 == 131 && number e.2 == id)
/-- The rules after a PFCP Session Modification Request with these elements. A PDR loses its reference to a rule removed; it goes with a Traffic Endpoint that is removed. -/
def rulesAfter (rules : List SessionRule) (request : Elements) : List SessionRule :=
  let removed := request.flatMap fun e => match ruleKinds.find? (·.remove == e.1) with | some k => [(k, (ruleOf k e.2).id)] | none => []
  let left := removed.foldl (fun l (k, id) => (l.filter fun r => !(r.kind == k.create && r.id == id) && !(k.create == 127 && r.refersTo k id)).map fun r =>
    if r.kind == 1 then { r with elements := r.elements.filter fun e => !(e.1 == k.idType && number e.2 == id) } else r) rules
  let updates := rulesBy (·.update) request
  (left.map fun r => { r with elements := (updates.filter fun u => u.kind == r.kind && u.id == r.id).foldl (fun e u => updated e u.elements) r.elements }) ++ rulesBy (·.create) request
/-- The same elements, whatever the order of their types. `fuel`: how deep it looks into the parameters of a FAR. -/
def sameElements : Nat → Elements → Elements → Bool
  | 0, a, b => a == b
  | fuel + 1, a, b => (typesIn (a ++ b)).all fun t => a.contents t == b.contents t || (t == 4 || t == 5) &&
      match a.contents t, b.contents t with | [x], [y] => sameElements fuel (elementsOf x) (elementsOf y) | _, _ => false
def sameRules (a b : List SessionRule) : Bool :=
  let inside (a b : List SessionRule) := a.all fun r => b.any fun q => q.kind == r.kind && q.id == r.id && sameElements 2 r.elements q.elements
  a.length == b.length && inside a b && inside b a

/-- What a CP function has provisioned in a UP function for one PFCP session. `own`: the elements that belong to the session itself and stay, such as the User Plane Inactivity Timer. `previous`: its rules before the last request accepted. `fteids`: those that the UP function returned. `inactivityTold`: a User Plane Inactivity Report was sent since the timer was provisioned. `idle`: for how many seconds it has had no user plane packet, as said last. `sequences`: for each URR ID, the UR-SEQN of its last usage report; `none`: the session began before the course.
From: 29.244 6.3.2.3, 29.244 6.3.3.3, 29.244 5.11.2 -/
structure SessionContent where
  cp : String
  up : String
  cpSeid : Nat
  upSeid : Nat
  rules : List SessionRule := []
  own : Elements := []
  previous : List SessionRule := []
  fteids : List Octets := []
  inactivityTold : Bool := false
  idle : Option Nat := none
  sequences : Option (List (Nat × Nat)) := none
/-- User Plane Inactivity Timer, Trace Information, Trace Collection Entity URI, UE Level Measurements Configuration, S-NSSAI. -/
def ownTypes : List Nat := [113, 117, 152, 352, 353, 257]
def SessionContent.changedBy (c : SessionContent) (request : Elements) : SessionContent :=
  let own := request.filter fun e => ownTypes.contains e.1
  let kept := if own.contains (152, []) then c.own.filter fun e => ![352, 353].contains e.1 else c.own
  { c with rules := rulesAfter c.rules request, previous := c.rules, sequences := c.sequences.map fun l => l.filter fun x => !(request.contents 17).any fun o => ((elementsOf o).first 81).any (number · == x.1), own := replaced kept own, inactivityTold := c.inactivityTold && !own.any (·.1 == 117), cpSeid := ((request.first 57).map fun o => number ((o.drop 1).take 8)).getD c.cpSeid }
/-- What `SessionFacts.rules` says, or a Session Establishment Request. -/
def contentFrom (cp up : String) (cpSeid upSeid : Nat) (l : Elements) : SessionContent :=
  { cp, up, cpSeid, upSeid, rules := rulesBy (·.create) l, own := l.filter fun e => ownTypes.contains e.1 }

/-! ## Memory -/

/-- A message on its way.
From: none, it is what an event says
Differs: FiveG.Pfcp.Passed, which has no time and knows what follows in the packet -/
structure Travelling where
  number : Nat
  time : Nat
  source : String
  target : String
  message : Message

/-- A release of the association under way, asked by the UP function or prepared by either side. `period`: the Graceful Release Period; `some none`: infinite. `usageSent`: the URSS flag was 1. `prepared`: which side set the PARPS flag. `finalUsageSent`: the UP function has set URSS since then.
From: 29.244 6.2.7.2.1, 29.244 6.2.7.3.1 -/
structure ReleaseUnderWay where
  since : Nat
  asked : Bool := false
  period : Option (Option Nat) := none
  usageSent : Bool := false
  prepared : Option Side := none
  expired : Bool := false

/-- What one node told another in the messages of their association, or in control information. `sent`: for each kind of control information, the last one sent. `held`: what the receiver has now. `controls`: the last elements 203, 238, 355 and 360. `drift`: for each time domain, the last clock drift report.
From: 29.244 7.4.4 -/
structure Told where
  features : Option Octets := none
  nodeId : Option Octets := none
  startTime : Option Nat := none
  numbersReset : Bool := false
  sent : Std.TreeMap Nat Information := ∅
  held : Std.TreeMap Nat HeldInformation := ∅
  /-- What the receiver had before the last control information, and whether its numbers had been reset. -/
  previous : Std.TreeMap Nat (Option HeldInformation × Bool) := ∅
  controls : Std.TreeMap Nat (List Octets) := ∅
  drift : Std.TreeMap Nat Elements := ∅
  /-- The message types that it sent since the association was set up, each once. -/
  kinds : List Nat := []

/-- What a node remembers for itself.
From: 29.244 6.2 -/
structure PfcpNode where
  name : String := ""
  config : Option PfcpConfig := none
  facts : Std.TreeMap Nat Bool := ∅
  computed : Std.TreeMap Nat Nat := ∅
  overload : Option Overload := none
  pfds : List PfdSet := []
  wanted : Option (List PfdSet) := none
  sessions : Std.TreeMap Nat SessionFacts := ∅
  /-- The number of a session, by its peer and one of its SEIDs. -/
  bySeid : Std.TreeMap Nat Nat := ∅
  /-- The sessions for which a report was sent since the release was prepared, and those whose deletion was asked for, with the time. -/
  reported : Std.TreeMap Nat Unit := ∅
  deletionAsked : Std.TreeMap Nat Nat := ∅
  handled : Option Bool := none
  couldAcceptPart : Bool := false
  lookedUp : List (String × Bool) := []
  supported : Std.TreeMap Nat Bool := ∅
  /-- The last control information that it generated, for any peer; whether its numbers start again. -/
  generated : Std.TreeMap Nat Information := ∅
  /-- The PFD in use that was lost last: the start was reported, the application stops. -/
  lostPfd : Option (Bool × Bool) := none
  /-- When the last message came, there was already an association with its sender. -/
  associatedThen : Bool := false
  /-- The contents of the PFCP Session Change Info received, the latest first. -/
  changes : List Elements := []
  /-- What waits for the next message of its kind, or holds until it is replaced: see the acts with these names in `Events.lean`. -/
  failedRule : Option (Nat × Nat) := none
  wantedRules : Option (List Octets) := none
  suspended : Option Bool := none
  lost : Option BearerLoss := none
  assigned : Option (List Octets) := none
  measurementWish : Option (List Nat × Nat) := none
  sliceTimer : Option Nat := none
  reportsLeft : Option Nat := none
  foundAt : List (String × List Octets) := []
  threshold : Option Nat := none
  predefined : Option (List Octets) := none
  /-- The reports that it owes: for a session, by its CP SEID, and about a path. -/
  owed : List (ReportReason × Nat × Octets) := []
  pathsOwed : List (Bool × Octets) := []
  /-- The Session Report Requests of the sessions that it ends by itself, the latest first. -/
  ending : Std.TreeMap Nat (List Elements) := ∅
  lastSent : Option Travelling := none
  lastReceived : Option Travelling := none
  /-- The cases of the conditions of the session tables that the node said true or not, by `keyOfName` of their words. -/
  circumstances : Std.TreeMap Nat Bool := ∅

/-- All the nodes of a course. Maps have as key a number made of what identifies the thing, by `keyOfName` and `both`.
From: none, it gathers what the course says of the nodes -/
structure PfcpNet where
  nodes : Std.TreeMap Nat PfcpNode := ∅
  told : Std.TreeMap Nat Told := ∅
  /-- The associations that exist, and their release under way. -/
  associations : Std.TreeMap Nat (Option ReleaseUnderWay) := ∅
  /-- The requests that wait for a response, by source, target and sequence number, and by order of sending. -/
  waiting : Std.TreeMap Nat (Nat × Travelling) := ∅
  order : Std.TreeMap Nat Nat := ∅
  requests : Nat := 0
  /-- What the sessions have, by the UP function and its SEID; and this key, by the CP function and its SEID. -/
  contents : Std.TreeMap Nat SessionContent := ∅
  contentKeys : Std.TreeMap Nat Nat := ∅
  /-- The sessions whose deletion the CP function asked, by the CP function and its SEID, until this SEID serves again; and the pairs of a CP function and a UP function with such a request for a session that the course does not show. -/
  deletions : Std.TreeMap Nat Unit := ∅
  deletionsUnplaced : Std.TreeMap Nat Unit := ∅

def keyOfOctets (o : Octets) : Nat := o.foldl (fun n x => n * 256 + x.toNat) 1
def keyOfName (s : String) : Nat := s.toList.foldl (fun n c => n * 2 ^ 21 + c.toNat) 1
/-- One number for two, different for each pair. -/
def both (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b
def oneWay (a b : String) : Nat := both (keyOfName a) (keyOfName b)
def eitherWay (a b : String) : Nat := let x := keyOfName a; let y := keyOfName b; both (min x y) (max x y)

def PfcpNet.node (s : PfcpNet) (n : String) : PfcpNode := (s.nodes.get? (keyOfName n)).getD {}
def PfcpNet.withNode (s : PfcpNet) (n : String) (f : PfcpNode → PfcpNode) : PfcpNet := { s with nodes := s.nodes.insert (keyOfName n) { f (s.node n) with name := n } }
/-- What `a` told `b`. -/
def PfcpNet.toldBy (s : PfcpNet) (a b : String) : Told := (s.told.get? (oneWay a b)).getD {}
def PfcpNet.withTold (s : PfcpNet) (a b : String) (f : Told → Told) : PfcpNet := { s with told := s.told.insert (oneWay a b) (f (s.toldBy a b)) }
def PfcpNet.association (s : PfcpNet) (a b : String) : Option (Option ReleaseUnderWay) := s.associations.get? (eitherWay a b)
def PfcpNet.associated (s : PfcpNet) (a b : String) : Bool := (s.association a b).isSome
def PfcpNet.release (s : PfcpNet) (a b : String) : Option ReleaseUnderWay := (s.association a b).bind id
def PfcpNode.sessionsWith (n : PfcpNode) (peer : String) : List SessionFacts := n.sessions.toList.filterMap fun (_, x) => if x.peer == peer then some x else none

def seidKey (peer : String) (side : Side) (seid : Nat) : Nat := both (keyOfName peer) (2 * seid + if side = .cp then 0 else 1)
/-- The session with this peer to which the CP function, or the UP function, gave this SEID. -/
def PfcpNode.sessionWith (n : PfcpNode) (peer : String) (side : Side) (seid : Nat) : Option SessionFacts :=
  ((n.bySeid.get? (seidKey peer side seid)).bind n.sessions.get?).filter fun x => x.peer == peer && (if side = .cp then x.cpSeid else x.upSeid) == seid

def upNames : List String := ["upf", "mb-upf", "sgw-u", "pgw-u", "tdf-u"]
def Side.other : Side → Side | .cp => .up | .up => .cp
/-- Which function `a` is when it speaks with `b`: from a configuration, else from a name. -/
def PfcpNet.side (s : PfcpNet) (a b : String) : Option Side :=
  match (s.node a).config, (s.node b).config with
  | some c, _ => some c.side
  | none, some c => some c.side.other
  | none, none => if upNames.contains a then some .up else if upNames.contains b then some .cp else none
def PfcpNet.interfaces (s : PfcpNet) (a b : String) : List Interface :=
  match (s.node a).config, (s.node b).config with
  | some c, some d => c.interfaces.filter d.interfaces.contains
  | some c, none | none, some c => c.interfaces
  | none, none => (interfaceOf a b).toList
/-- The features that the CP function, or the UP function, of these two announced to the other; `none`: not known. `now`: the elements of the message of `a` that is being sent. -/
def PfcpNet.featuresOf (s : PfcpNet) (side : Side) (a b : String) (now : Elements := []) : Option Octets :=
  let type := match side with | .cp => 89 | .up => 43
  let (from', to) := if s.side a b == some side then (a, b) else (b, a)
  let known := (s.toldBy from' to).features
  if from' == a then (now.first type).or known else known
def PfcpNet.cpAnnounces (s : PfcpNet) (a b : String) (f : CpFeature) (now : Elements := []) : Option Bool := (s.featuresOf .cp a b now).map (cpHas · f)
def PfcpNet.upAnnounces (s : PfcpNet) (a b : String) (f : UpFeature) (now : Elements := []) : Option Bool := (s.featuresOf .up a b now).map (upHas · f)

def contentKey (node : String) (seid : Nat) : Nat := both (keyOfName node) seid
/-- What the session with this SEID of the UP function, or of the CP function, has. -/
def PfcpNet.contentAt (s : PfcpNet) (up : String) (seid : Nat) : Option SessionContent := s.contents.get? (contentKey up seid)
def PfcpNet.contentOf (s : PfcpNet) (cp : String) (seid : Nat) : Option SessionContent := ((s.contentKeys.get? (contentKey cp seid)).bind s.contents.get?).filter fun c => c.cp == cp && c.cpSeid == seid
def PfcpNet.setContent (s : PfcpNet) (c : SessionContent) : PfcpNet :=
  { s with contents := s.contents.insert (contentKey c.up c.upSeid) c, contentKeys := s.contentKeys.insert (contentKey c.cp c.cpSeid) (contentKey c.up c.upSeid) }
def PfcpNet.dropContent (s : PfcpNet) (up : String) (seid : Nat) : PfcpNet := { s with contents := s.contents.erase (contentKey up seid) }
/-- The session that a session related message is about, as it was before it: the one of the SEID in a request, and for a response the one of its request. -/
def PfcpNet.contentFor (s : PfcpNet) (q : Travelling) : Option SessionContent := q.message.seid.bind fun seid => if q.message.is .sessionReportRequest then s.contentOf q.target seid else s.contentAt q.target seid

/-! ## What a message changes -/

/-- Whether the CP function had asked for the deletion of the session with this SEID of its own; `none` when it asked this UP function to delete a session that the course does not show, since it may be this one. -/
def PfcpNet.deletionAskedFor (s : PfcpNet) (cp up : String) (seid : Nat) : Option Bool :=
  if (s.deletions.get? (contentKey cp seid)).isSome then some true else if (s.deletionsUnplaced.get? (oneWay cp up)).isSome then none else some false
/-- The rules that a session has once this PFCP Session Establishment or Modification Request of its CP function is accepted: what the message alone says when the response has not come, what is remembered afterwards. -/
def PfcpNet.contentAsked (s : PfcpNet) (m : Travelling) : Option SessionContent :=
  let waits := (s.waiting.get? (both (oneWay m.source m.target) (m.message.sequenceNumber.getD 0))).any fun q => q.2.number == m.number
  if m.message.is .sessionEstablishmentRequest then (if waits then some (contentFrom m.source m.target (m.message.fseid.getD 0) 0 m.message.all) else m.message.fseid.bind (s.contentOf m.source))
  else if m.message.is .sessionModificationRequest then (s.contentFor m).map fun c => if waits then c.changedBy m.message.all else c
  else none

/-- The F-TEIDs in the Created PDR (8), Updated PDR (256) and Created Traffic Endpoint (128) of a response. -/
def fteidsReturned (l : Elements) : List Octets := l.flatMap fun e => if [8, 128, 256].contains e.1 then (elementsOf e.2).contents 21 else []

/-- The usage reports of a message: in a PFCP Session Modification Response (78), Deletion Response (79) and Report Request (80). -/
def usageReports (l : Elements) : List Elements := l.filterMap fun e => if [78, 79, 80].contains e.1 then some (elementsOf e.2) else none
/-- The URR ID and the UR-SEQN of a usage report. -/
def sequenceOf (report : Elements) : Option (Nat × Nat) := match report.first 81, report.first 104 with | some u, some n => some (number u, number n) | _, _ => none
/-- The last UR-SEQN of each URR, once these usage reports have come too. -/
def sequencesAfter (known : List (Nat × Nat)) (reports : List Elements) : List (Nat × Nat) := (reports.filterMap sequenceOf).foldl (fun l x => x :: l.filter (·.1 != x.1)) known
/-- What the usage reports of a message about this session change. -/
def PfcpNet.usageTold (s : PfcpNet) (about : Option SessionContent) (l : Elements) : PfcpNet := match about, usageReports l with
  | some c, r :: more => s.setContent { c with sequences := c.sequences.map (sequencesAfter · (r :: more)) }
  | _, _ => s

/-- What an answer changes in the rules of a session. -/
def PfcpNet.sessionAnswered (s : PfcpNet) (q x : Travelling) : PfcpNet :=
  let m := x.message; let done := m.cause == some 1
  if m.is .sessionEstablishmentResponse && m.accepts then match q.message.fseid, m.fseid with
    | some cp, some up => if done then s.setContent { contentFrom q.source x.source cp up q.message.all with fteids := fteidsReturned m.all, sequences := some [] } else s.dropContent x.source up
    | _, _ => s
  else if m.is .sessionModificationResponse && m.accepts then match s.contentFor q with
    | some c => if done then s.setContent { c.changedBy q.message.all with fteids := c.fteids ++ fteidsReturned m.all } else s.dropContent c.up c.upSeid
    | none => s
  else if m.is .sessionDeletionResponse && m.accepts || m.is .sessionReportResponse && m.accepts && q.message.all.bit 161 1 then match s.contentFor q with
    | some c => s.dropContent c.up c.upSeid
    | none => s
  else s

/-- The control information of these two nodes that is about the same thing: for UE IP addresses, the same network instance, pool and S-NSSAI. -/
def informationKey (c : Control) (o : Octets) : Nat :=
  match c with
  | .load => 0
  | .overload => 1
  | .addressUsage => let l := elementsOf o; 2 + both (keyOfOctets ((l.first 22).getD [])) (both (keyOfOctets ((l.first 177).getD [])) (keyOfOctets ((l.first 257).getD [])))
def controlsIn (l : Elements) : List (Control × Octets) := l.filterMap fun e => if e.1 = 51 then some (.load, e.2) else if e.1 = 54 then some (.overload, e.2) else if e.1 = 267 then some (.addressUsage, e.2) else none
/-- The numbers start again: the sender restarted, or the number went past its largest value. -/
def resetSince (t : Told) (old new : Nat) : Bool := t.numbersReset || old > new + 2 ^ 31

def PfcpNet.carries (s : PfcpNet) (x : Travelling) (l : Elements) : PfcpNet :=
  (controlsIn l).foldl (fun s (c, o) =>
    let i := readInformation c o; let k := informationKey c o
    s.withTold x.source x.target fun t =>
      let newer := match t.held.get? k with
        | some h => i.number > h.information.number || resetSince t h.information.number i.number || !h.validAt x.time
        | none => true
      { t with sent := t.sent.insert k i, held := if newer then t.held.insert k ⟨i, o, x.time⟩ else t.held
               previous := t.previous.insert k (t.held.get? k, (t.held.get? k).any fun h => resetSince t h.information.number i.number) }) s
    |> fun s => if (controlsIn l).isEmpty then s else
      (s.withTold x.source x.target fun t => { t with numbersReset := false }).withNode x.source fun n =>
        { n with generated := (controlsIn l).foldl (fun g (c, o) => g.insert (informationKey c o) (readInformation c o)) n.generated }

def requestKey (x : Travelling) : Nat := both (oneWay x.source x.target) (x.message.sequenceNumber.getD 0)
def answerKey (x : Travelling) : Nat := both (oneWay x.target x.source) (x.message.sequenceNumber.getD 0)
/-- The request that this message answers. -/
def PfcpNet.requestOf (s : PfcpNet) (x : Travelling) : Option Travelling :=
  match s.waiting.get? (answerKey x) with
  | some (_, q) => if q.message.responseKind.any (·.value == x.message.typeValue) then some q else none
  | none => none
/-- A request no longer waits. -/
def PfcpNet.noLonger (s : PfcpNet) (key : Nat) : PfcpNet :=
  match s.waiting.get? key with
  | some (n, _) => { s with waiting := s.waiting.erase key, order := s.order.erase n }
  | none => s
def PfcpNet.waitsFor (s : PfcpNet) (x : Travelling) : PfcpNet :=
  let key := requestKey x
  if (s.waiting.get? key).any fun q => q.2.message = x.message then s else
  let s := s.noLonger key
  { s with waiting := s.waiting.insert key (s.requests, x), order := s.order.insert s.requests key, requests := s.requests + 1 }

def PfcpNet.updates (s : PfcpNet) (x : Travelling) (l : Elements) : PfcpNet :=
  let prepares := l.bit 162 1
  if !(prepares || (l.first 111).isSome || (l.first 112).isSome) then s else
  match s.association x.source x.target with
  | none => s
  | some old =>
    let old := old.getD ⟨x.time, false, none, false, none, false⟩
    let up := s.side x.source x.target == some .up
    let new := { old with
      since := x.time
      asked := old.asked || (l.first 111).isSome || (l.first 112).isSome
      period := ((l.first 112).map periodOf).or old.period
      usageSent := (!prepares && old.usageSent) || l.bit 111 2
      prepared := if prepares then s.side x.source x.target else old.prepared }
    let s := { s with associations := s.associations.insert (eitherWay x.source x.target) (some new) }
    if prepares then s.withNode (if up then x.source else x.target) fun n => { n with reported := ∅ } else s

/-- The bit of a Report Type that a reason sets, and the IE type of its report. The usage report of an idle URR is one for the second bit. -/
def ReportReason.place : ReportReason → Nat × Option Nat
  | .downlinkData => (1, some 83) | .usage => (2, some 80) | .errorIndication => (3, some 99) | .inactivity => (4, none) | .pdrInactivity => (2, some 80)
/-- The IP address of a Remote GTP-U Peer: after the flags, IPv4 (bit 2) or IPv6 (bit 1). -/
def peerAddressIn (o : Octets) : Octets := if bitOf o 1 2 then (o.drop 1).take 4 else (o.drop 1).take 16
/-- The peers of the User Plane Path Failure Reports (102) or Recovery Reports (187) of a message. -/
def pathPeers (l : Elements) (recovered : Bool) : List Octets := (l.contents (if recovered then 187 else 102)).flatMap fun o => ((elementsOf o).contents 103).map peerAddressIn
def Fact.key (f : Fact) : Nat := keyOfOctets (pack f)
/-- What waited for this message no longer waits. -/
def PfcpNode.hasSent (n : PfcpNode) (m : Message) (l : Elements) : PfcpNode :=
  let n := { n with assigned := none, reportsLeft := none }
  if m.is .sessionModificationRequest then { n with wantedRules := none, suspended := none, lost := none, measurementWish := none, sliceTimer := none }
  else if m.is .sessionEstablishmentRequest then { n with measurementWish := none }
  else if m.is .sessionDeletionRequest then { n with lost := none }
  else if m.is .sessionReportRequest then { n with owed := n.owed.filter fun (r, seid, _) => !(m.seid == some seid && l.bit 39 r.place.1) }
  else if m.is .nodeReportRequest then { n with pathsOwed := n.pathsOwed.filter fun (b, p) => !(pathPeers l b).contains p }
  else n

def PfcpNet.passed (s : PfcpNet) (x : Travelling) : PfcpNet :=
  let m := x.message; let l := m.all
  let s := (s.withNode x.source fun n => n.hasSent m l).withTold x.source x.target fun t => if t.kinds.contains m.typeValue then t else { t with kinds := m.typeValue :: t.kinds }
  let s := match s.requestOf x with | some q => (s.usageTold (s.contentFor q) l).sessionAnswered q x | none => if m.is .sessionReportRequest then s.usageTold (s.contentFor x) l else s
  let s := (s.withNode x.source fun n => { n with lastSent := some x, lookedUp := if m.is .associationSetupRequest then n.lookedUp.filter (·.1 != x.target) else n.lookedUp }).withNode x.target
    fun n => { n with lastReceived := some x, handled := none, reportsLeft := none, couldAcceptPart := false, failedRule := none, associatedThen := s.associated x.source x.target }
  let answered := (s.requestOf x).isSome
  let s := if m.responseKind.isSome then s.waitsFor x else if answered || m.is .versionNotSupportedResponse then s.noLonger (answerKey x) else s
  let inAssociation := [5, 6, 7, 8].contains m.typeValue
  let s := if inAssociation then s.withTold x.source x.target fun t => { t with
      features := ((l.first 43).or (l.first 89)).or (if m.typeValue ≤ 6 then some [] else t.features)
      nodeId := if m.typeValue ≤ 6 then (l.first 60).or t.nodeId else t.nodeId.or (l.first 60)
      controls := [203, 238, 355, 360].foldl (fun c k => if (l.contents k).isEmpty then c else c.insert k (l.contents k)) t.controls } else s
  let s := match l.first 96 with | some o => s.withTold x.source x.target fun t => { t with startTime := some (number o) } | none => s
  let s := s.carries x l
  if m.is .sessionModificationRequest then s.withNode x.target fun n => { n with facts := n.facts.erase Fact.fteidsSwitched.key }
  else if m.is .associationSetupResponse && m.accepts then { (s.withTold x.source x.target ({ · with kinds := [] })).withTold x.target x.source ({ · with kinds := [] }) with associations := s.associations.insert (eitherWay x.source x.target) none }
  else if m.is .associationReleaseResponse && m.accepts then { s with associations := s.associations.erase (eitherWay x.source x.target) }
  else if m.is .associationUpdateRequest then s.updates x l
  else if m.is .sessionReportRequest then
    let s := if l.bit 39 4 then match m.seid.bind (s.contentOf x.target) with | some c => s.setContent { c with inactivityTold := true } | none => s else s
    s.withNode x.source fun n => match m.seid.bind (n.sessionWith x.target .cp) with
      | some y => { n with reported := n.reported.insert y.id (), ending := match n.ending.get? y.id with | some old => n.ending.insert y.id (l :: old) | none => n.ending }
      | none => n
  else if m.is .sessionDeletionRequest then
    let known := m.seid.bind ((s.node x.source).sessionWith x.target .up)
    let s := match ((s.contentFor x).map (·.cpSeid)).or ((known.or (m.seid.bind ((s.node x.target).sessionWith x.source .up))).map (·.cpSeid)) with
      | some seid => { s with deletions := s.deletions.insert (contentKey x.source seid) () }
      | none => { s with deletionsUnplaced := s.deletionsUnplaced.insert (oneWay x.source x.target) () }
    s.withNode x.source fun n => match known with | some y => { n with deletionAsked := n.deletionAsked.insert y.id x.time } | none => n
  else if m.is .sessionEstablishmentRequest then match m.fseid with
    | some seid => { s with deletions := s.deletions.erase (contentKey x.source seid) }
    | none => s
  else if m.is .sessionSetModificationRequest then s.withNode x.target fun n => { n with changes := (l.contents 290).map elementsOf ++ n.changes }
  else if m.is .nodeReportRequest then s.withTold x.source x.target fun t =>
    { t with drift := (l.contents 205).foldl (fun d o => let e := elementsOf o; d.insert (keyOfOctets ((e.first 206).getD [])) (e ++ (d.get? (keyOfOctets ((e.first 206).getD []))).getD [])) t.drift }
  else s

/-! ## What an act changes -/

def Control.key (c : Control) : Nat := keyOfOctets (pack c)
def PfcpNode.knows (n : PfcpNode) (f : Fact) : Option Bool := n.facts.get? f.key
def PfcpNode.value (n : PfcpNode) (c : Control) : Option Nat := n.computed.get? c.key

/-- Forgets the associations of a node that starts again, and lets it start its numbers again. -/
def PfcpNet.startsAgain (s : PfcpNet) (n : String) : PfcpNet :=
  s.nodes.toList.foldl (fun s (_, p) => { s with associations := s.associations.erase (eitherWay n p.name) }.withTold n p.name fun t => { t with numbersReset := true, sent := ∅ }) s

def PfcpNet.does (s : PfcpNet) (time : Nat) (n : String) (a : PfcpAct) : PfcpNet := match a with
  | .configured c => s.withNode n fun x => { x with config := some c }
  | .restarted t => (({ s with contents := s.contents.filter fun _ c => c.up != n } : PfcpNet).withNode n fun x => { x with config := x.config.map ({ · with startTime := t }), sessions := ∅, pfds := [], computed := ∅, overload := none, generated := ∅, changes := [], reported := ∅, deletionAsked := ∅, owed := [], pathsOwed := [], ending := ∅ }).startsAgain n
  | .associated p nodeId mine theirs =>
    let s := (s.withTold p n fun t => { t with features := some theirs, nodeId := some nodeId, kinds := [] }).withTold n p fun t => { t with features := some mine, kinds := [] }
    { s with associations := s.associations.insert (eitherWay n p) none }
  | .fact f b => s.withNode n fun x => { x with facts := x.facts.insert f.key b }
  | .sessionSet y =>
    let s := if y.rules.isEmpty || s.side n y.peer != some Side.up then s else s.setContent (contentFrom y.peer n y.cpSeid y.upSeid (elementsOf y.rules.flatten))
    s.withNode n fun x => { x with sessions := x.sessions.insert y.id y, bySeid := (x.bySeid.insert (seidKey y.peer .cp y.cpSeid) y.id).insert (seidKey y.peer .up y.upSeid) y.id, reported := x.reported.erase y.id, deletionAsked := x.deletionAsked.erase y.id }
  | .sessionGone id =>
    let s := match (s.node n).sessions.get? id with | some y => if s.side n y.peer == some Side.up then s.dropContent n y.upSeid else s | none => s
    s.withNode n fun x => { x with sessions := x.sessions.erase id, ending := x.ending.erase id }
  | .computes c v => s.withNode n fun x => { x with computed := x.computed.insert c.key v }
  | .overloadIs o => s.withNode n fun x => { x with overload := some o }
  | .holdsPfds l => s.withNode n fun x => { x with pfds := l }
  | .wantsPfds l => s.withNode n fun x => { x with wanted := some l }
  | .handled b => s.withNode n fun x => { x with handled := some b }
  | .couldAcceptPart b => s.withNode n fun x => { x with couldAcceptPart := b }
  | .supports c b => s.withNode n fun x => { x with supported := x.supported.insert (keyOfOctets (pack c)) b }
  | .stopsDetecting a b => s.withNode n fun x => { x with lostPfd := some (a, b) }
  | .looksUp p b => s.withNode n fun x => { x with lookedUp := (p, b) :: x.lookedUp }
  | .releaseExpires p => match s.association n p with
    | some r => { s with associations := s.associations.insert (eitherWay n p) (some { r.getD ⟨time, false, none, false, none, false⟩ with expired := true }) }
    | none => s
  | .couldNotApply kind id => s.withNode n fun x => { x with failedRule := some (kind, id) }
  | .wantsRules l => s.withNode n fun x => { x with wantedRules := some l }
  | .suspends b => s.withNode n fun x => { x with suspended := some b }
  | .losesBearer l => s.withNode n fun x => { x with lost := some l }
  | .hasAssigned l => s.withNode n fun x => { x with assigned := some l }
  | .wantsMeasurements types seconds => s.withNode n fun x => { x with measurementWish := some (types, seconds) }
  | .sliceTimerIs t => s.withNode n fun x => { x with sliceTimer := some t }
  | .leavesReports k => s.withNode n fun x => { x with reportsLeft := some k }
  | .finds p l => s.withNode n fun x => { x with foundAt := (p, l) :: x.foundAt.filter (·.1 != p) }
  | .usageThreshold t => s.withNode n fun x => { x with threshold := some t }
  | .knowsPredefined l => s.withNode n fun x => { x with predefined := some l }
  | .mustReport r seid o => s.withNode n fun x => { x with owed := (r, seid, o) :: x.owed }
  | .pathChanges b p => s.withNode n fun x => { x with pathsOwed := (b, p) :: x.pathsOwed }
  | .endsSession id => s.withNode n fun x => { x with ending := x.ending.insert id [] }
  | .idleFor seid urr t => match s.contentAt n seid with
    | none => s
    | some c =>
      let timer := if urr == 0 then inactivityTimer c.own else ((c.rules.find? fun r => r.kind == 6 && r.id == urr).map fun r => inactivityTimer r.elements).getD 0
      let owes := (if urr == 0 then ReportReason.inactivity else .pdrInactivity, c.cpSeid, ([] : Octets))
      let s := if urr == 0 then s.setContent { c with idle := some t } else s
      if timer == 0 || t ≤ timer || urr == 0 && c.inactivityTold then s else s.withNode n fun x => if x.owed.contains owes then x else { x with owed := owes :: x.owed }
  | .releasesLocally p true => { s with associations := s.associations.erase (eitherWay n p) }
  | .circumstance w b => s.withNode n fun x => { x with circumstances := x.circumstances.insert (keyOfName w) b }
  | _ => s

/-! ## Steps -/

/-- What happens in one step: a message passes, with the request that it answers; a node acts; or it is known that a request stays without response.
From: none, it is how a course is cut -/
inductive Happening where
  | passes (x : Travelling) (request : Option Travelling)
  | acts (node : String) (a : PfcpAct)
  | unanswered (request : Travelling)

/-- One step: what happens, and what was remembered before it.
From: none, it is how a course is cut -/
structure PfcpStep where
  number : Nat
  time : Nat
  happens : Happening
  before : PfcpNet

/-- Ten seconds, in microseconds: how long a capture waits for a response. -/
def patience : Nat := 10000000
/-- Among the oldest requests, those that waited too long when `x` passes: the node that sends `x` has not answered them, or a minute has passed. `fuel` bounds the search, `place` is where it starts. -/
def expireOld (x : Travelling) : Nat → Nat → PfcpNet → List PfcpStep → PfcpNet × List PfcpStep
  | 0, _, s, out => (s, out)
  | fuel + 1, place, s, out => match s.order.getEntryGE? place with
    | none => (s, out)
    | some (n, key) => match s.waiting.get? key with
      | none => (s, out)
      | some (_, q) =>
        if x.time < q.time + patience then (s, out)
        else if q.target == x.source then
          if (s.requestOf x).any (·.number == q.number) then (s, out) else expireOld x fuel (n + 1) (s.noLonger key) (⟨x.number, x.time, .unanswered q, s⟩ :: out)
        else if x.time < q.time + 6 * patience then expireOld x fuel (n + 1) s out
        else expireOld x fuel (n + 1) (s.noLonger key) (⟨q.number, x.time, .unanswered q, s⟩ :: out)
/-- All the requests that wait for a response of this node. -/
def expireAll (node : String) (number time : Nat) (s : PfcpNet) (out : List PfcpStep) : PfcpNet × List PfcpStep :=
  s.waiting.toList.foldl (fun (s, out) (key, (_, q)) => if q.target == node then (s.noLonger key, ⟨number, time, .unanswered q, s⟩ :: out) else (s, out)) (s, out)

def travelling (p : Packet) : List Travelling :=
  if p.proto == "pfcp" then (unbundle p.data.length p.data).map fun (os, _) => ⟨p.number, p.time, p.src, p.dst, cutByFlag os⟩ else []

/-- One event: what is remembered after it, and the steps so far, the latest first. -/
def advance (so : PfcpNet × List PfcpStep) (e : Event) : PfcpNet × List PfcpStep :=
  match e with
  | .packet p => (travelling p).foldl (fun (s, out) x =>
      let (s, out) := expireOld x 8 0 s out
      (s.passed x, ⟨x.number, x.time, .passes x (s.requestOf x), s⟩ :: out)) so
  | .inside n t node what data => match (_root_.FiveG.Gtpu.Said.ofWords what data : Option PfcpAct) with
    | none => so
    | some a =>
      let (s, out) := (so.1, ⟨n, t, .acts node a, so.1⟩ :: so.2)
      if a = .settled then expireAll node n t s out else (s.does t node a, out)

def pfcpSteps (es : List Event) : List PfcpStep := (es.foldl advance ({}, [])).2.reverse

/-- The situations that `f` finds in each step, with the number of the event. All watches of the node related procedures are written with it. -/
def observe {α : Type} (f : PfcpStep → List α) (es : List Event) : List (Nat × α) := (pfcpSteps es).flatMap fun s => (f s).map (s.number, ·)

end FiveG.Pfcp
