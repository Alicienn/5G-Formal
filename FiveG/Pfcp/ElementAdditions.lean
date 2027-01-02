import FiveG.Pfcp.ElementHandling
import FiveG.Pfcp.ElementMeanings
import FiveG.Pfcp.Allocation
import FiveG.Pfcp.UsageReports
import FiveG.Pfcp.SessionServices
import FiveG.Pfcp.GroupServices
import FiveG.Pfcp.DetectionRules
import FiveG.Pfcp.PfdManagement

/-! What the clauses of 29.244 8.2 ask besides the general rules of `ElementCoding.lean`, `ElementMeanings.lean` and `ElementHandling.lean`: no octets for a field that its flag does not announce, some values that go together, and what the UP function does because of a flag. After them come three duties of 5.2.1, 5.28.1 and 5.42: BARs that a FAR names, the report of a packet discarded once the buffer is full, and what failed in a PFD Management Request accepted in part. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## What a node says of its elements -/

/-- What a node says of the elements that it writes or obeys. These acts change nothing else.
From: 29.244 8.1.2, 29.244 8.2.167, 29.244 5.28.1 -/
inductive ElementAct where
  /-- From now on, the elements that the node sends follow a later release than this one, which may specify more octets at their end. -/
  | followsALaterRelease
  /-- The UP function measures the packet delays that a Requested QoS Monitoring, with this content, asks for: by GTP-U path monitoring, by the time information of the RAN and the UPF in GTP-U packets. -/
  | measuresTheDelays (asked : Octets) (byPaths byTimes : Bool)
  /-- A downlink packet for a FAR with this Apply Action comes, and the UP function tells the CP function that it discards the first one for the service data flow, or does not tell it. `first`: it is the first packet discarded for the service data flow. `durationOver`, `countOver`: the DL Buffering Duration, or the DL Buffering Suggested Packet Count, is exceeded. -/
  | meetsTheLimits (applied : Octets) (first durationOver countOver told : Bool)
deriving DecidableEq
instance : Said ElementAct where
  words
    | .followsALaterRelease => "PFCP elements follow a later release"
    | .measuresTheDelays .. => "PFCP measures the delays asked for"
    | .meetsTheLimits .. => "PFCP meets the limits of buffering"
  data
    | .followsALaterRelease => []
    | .measuresTheDelays a p t => join [pack a, pack p, pack t]
    | .meetsTheLimits a f d c t => join [pack a, pack f, pack d, pack c, pack t]
  ofWords w o := let l := partsOf o; match w with
    | "PFCP elements follow a later release" => some .followsALaterRelease
    | "PFCP measures the delays asked for" => some (.measuresTheDelays (part l 0) (part l 1) (part l 2))
    | "PFCP meets the limits of buffering" => some (.meetsTheLimits (part l 0) (part l 1) (part l 2) (part l 3) (part l 4))
    | _ => none
/-- Each of these acts, with the number of its event and its node. -/
def elementActs (es : List Event) : List (Nat × String × ElementAct) := es.filterMap fun
  | .inside n _ node what data => (_root_.FiveG.Gtpu.Said.ofWords what data : Option ElementAct).map (n, node, ·)
  | .packet _ => none

/-! ## Octets that nothing announces -/

/-- The types of the elements in which flags say which fields are there. -/
def typesWithFlaggedFields : List Nat := [21, 23, 31, 34, 45, 57, 61, 66, 72, 73, 84, 93, 94, 97, 103, 121, 133, 141, 178, 185, 191, 192, 193, 198, 228, 229, 230, 245, 248, 268, 278, 288, 292, 293, 305, 308, 325, 327, 332, 348, 350, 351, 357, 358, 374, 387]
/-- An element that a node sends. `later`: the sender has said that its elements follow a later release.
From: 29.244 8.1.2, 29.244 8.2.3 -/
structure FlaggedElement where
  seen : IeSeen
  later : Bool := false
deriving DecidableEq
def flaggedElementsSent (es : List Event) : List (Nat × FlaggedElement) :=
  let later := (elementActs es).filterMap fun a => if a.2.2 = .followsALaterRelease then some (a.1, a.2.1) else none
  (pfcpSteps es).flatMap fun s => match s.happens with
    | .passes x _ => ((elementsSeen s).filter fun e => typesWithFlaggedFields.contains e.type).map fun e => (s.number, ⟨e, later.any fun l => l.2 == x.source && l.1 < s.number⟩)
    | _ => []

/-- In an element whose flags say which fields are there, the octets end with the last field that a flag, or the figure itself, announces: a field whose flag is 0 is not there, and in an F-TEID or a Local Ingress Tunnel with CH neither are the TEID or port and the addresses.
A figure keeps the octets after its fields for what is specified explicitly. This release specifies nothing there, so only a sender that follows a later one may write some; a receiver ignores those that it does not know, which `receiversReadElementsAsTold` asks. -/
abbrev fieldsNeedTheirFlag : Rule FlaggedElement where
  sources := [⟨"29.244", "8.2.3"⟩, ⟨"29.244", "8.2.5"⟩, ⟨"29.244", "8.2.13"⟩, ⟨"29.244", "8.2.16"⟩, ⟨"29.244", "8.2.27"⟩, ⟨"29.244", "8.2.37"⟩, ⟨"29.244", "8.2.39"⟩, ⟨"29.244", "8.2.44"⟩, ⟨"29.244", "8.2.49"⟩, ⟨"29.244", "8.2.50"⟩, ⟨"29.244", "8.2.56"⟩, ⟨"29.244", "8.2.62"⟩, ⟨"29.244", "8.2.63"⟩, ⟨"29.244", "8.2.66"⟩, ⟨"29.244", "8.2.70"⟩, ⟨"29.244", "8.2.86"⟩, ⟨"29.244", "8.2.93"⟩, ⟨"29.244", "8.2.101"⟩, ⟨"29.244", "8.2.129"⟩, ⟨"29.244", "8.2.135"⟩, ⟨"29.244", "8.2.137"⟩, ⟨"29.244", "8.2.138"⟩, ⟨"29.244", "8.2.139"⟩, ⟨"29.244", "8.2.143"⟩, ⟨"29.244", "8.2.157"⟩, ⟨"29.244", "8.2.158"⟩, ⟨"29.244", "8.2.159"⟩, ⟨"29.244", "8.2.169"⟩, ⟨"29.244", "8.2.171"⟩, ⟨"29.244", "8.2.183"⟩, ⟨"29.244", "8.2.187"⟩, ⟨"29.244", "8.2.196"⟩, ⟨"29.244", "8.2.199"⟩, ⟨"29.244", "8.2.200"⟩, ⟨"29.244", "8.2.206"⟩, ⟨"29.244", "8.2.209"⟩, ⟨"29.244", "8.2.220"⟩, ⟨"29.244", "8.2.222"⟩, ⟨"29.244", "8.2.226"⟩, ⟨"29.244", "8.2.240"⟩, ⟨"29.244", "8.2.242"⟩, ⟨"29.244", "8.2.243"⟩, ⟨"29.244", "8.2.247"⟩, ⟨"29.244", "8.2.248"⟩, ⟨"29.244", "8.2.261"⟩, ⟨"29.244", "8.2.270"⟩]
  strength := .must
  actors := ["sender"]
  applies x := x.seen.type ∈ typesWithFlaggedFields ∧ x.later = false ∧ x.seen.content ≠ [] ∧ x.seen.read.isSome = true
  demands x := x.seen.read.map (·.2) = some []
  respected := { seen := { type := 21, content := [5] } }
  broken := { seen := { type := 21, content := [5, 0, 0, 0, 5, 10, 0, 0, 1] } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fieldsNeedTheirFlag.watch : Watch fieldsNeedTheirFlag where read := flaggedElementsSent

/-! ## Values -/

/-- Values that the general table leaves out: each length of a C-TAG and an S-TAG after a list of MAC addresses, the two addresses of a double redirection, the types of a Node ID, the lower end of a range of MAC addresses, and a weight as a percentage. -/
def furtherMustRows : List IeValueRow := [
  { clause := "8.2.103", type := 144, holds := .and (.present "C-TAG") (.present "S-TAG") },
  { clause := "8.2.104", type := 145, holds := .and (.present "C-TAG") (.present "S-TAG") },
  { clause := "8.2.20", type := 38, given := .among "Redirect Address Type" [4, 8], holds := .and (.atLeast "Redirect Server Address" 1) (.atLeast "Other Redirect Server Address" 1) },
  { clause := "8.2.38", type := 60, holds := .atMost "Node ID Type" 2 },
  { clause := "8.2.93", type := 133, given := .set "USOU", holds := .set "SOUR" },
  { clause := "8.2.93", type := 133, given := .set "UDES", holds := .set "DEST" },
  { clause := "8.2.126", type := 173, holds := .atMost "Weight Value" 100 }]
/-- In the MAC Addresses Detected and Removed, the lengths of the C-TAG and of the S-TAG are always there, 0 for a tag that is not; a redirection to an IPv4 and an IPv6 address has both; a Node ID is an IPv4 address, an IPv6 address or an FQDN; the upper end of a range of MAC addresses comes with the lower one; a Weight Value is from 0 to 100. -/
abbrev furtherValuesAreAsTheTextWants : Rule (IeChecked .must) where
  sources := [⟨"29.244", "8.2.20"⟩, ⟨"29.244", "8.2.38"⟩, ⟨"29.244", "8.2.93"⟩, ⟨"29.244", "8.2.103"⟩, ⟨"29.244", "8.2.104"⟩, ⟨"29.244", "8.2.126"⟩]
  strength := .must
  actors := ["sender"]
  applies x := x.row ∈ furtherMustRows ∧ x.given = true
  demands x := x.holds = true
  respected := ⟨{ type := 173, content := [100] }, { clause := "8.2.126", type := 173, holds := .atMost "Weight Value" 100 }⟩
  broken := ⟨{ type := 173, content := [101] }, { clause := "8.2.126", type := 173, holds := .atMost "Weight Value" 100 }⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def furtherValuesAreAsTheTextWants.watch : Watch furtherValuesAreAsTheTextWants where read := observe (checkedBy .must furtherMustRows)

/-- The unit of the volumes in the elements where the general table does not say it. -/
def volumeMeanings : List IeMeaning := mWhole "8.2.16" 34 "the volumes are counted in octets" ++ mWhole "8.2.44" 66 "the volumes are counted in octets" ++ mWhole "8.2.50" 73 "the volumes are counted in octets"
/-- What a node says of the volumes in an element of its last message. -/
def volumesMeant (s : PfcpStep) : List IeMeant := match s.happens with
  | .acts n (.meant t f b) => (elementsLastSentBy s n).flatMap fun x =>
    if x.type != t || x.read.isNone then [] else (volumeMeanings.filter fun m => m.type == t && m.fact == f).map (⟨·, b⟩)
  | _ => []
/-- The volumes of a Subsequent Volume Threshold, a Volume Measurement and a Volume Quota are numbers of octets. -/
abbrev volumesAreCountedInOctets : Rule IeMeant where
  sources := [⟨"29.244", "8.2.16"⟩, ⟨"29.244", "8.2.44"⟩, ⟨"29.244", "8.2.50"⟩]
  strength := .must
  actors := ["sender"]
  applies x := x.meaning ∈ volumeMeanings
  demands x := x.said = x.meaning.so
  respected := ⟨⟨"8.2.50", 73, "", .yes, "the volumes are counted in octets", true⟩, true⟩
  broken := ⟨⟨"8.2.50", 73, "", .yes, "the volumes are counted in octets", true⟩, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def volumesAreCountedInOctets.watch : Watch volumesAreCountedInOctets where read := observe volumesMeant

/-- The CP function may ask for GTP-U over IPv4 and over IPv6 in one Outer Header Creation when the GTP-U peer has assigned an F-TEID with an address of each family. That it does not otherwise is asked by `cpFunctionWritesElements`. -/
abbrev bothGtpuFamiliesMayBeAsked : Rule (ElementTreated [.asksBothGtpuFamilies]) where
  sources := [⟨"29.244", "8.2.56"⟩]
  strength := .may
  actors := ["CP function", "SMF"]
  applies x := .peerGaveBothAddresses ∈ x.known
  demands x := x.done = true
  respected := ⟨.asksBothGtpuFamilies, [.peerGaveBothAddresses], true⟩
  broken := ⟨.asksBothGtpuFamilies, [.peerGaveBothAddresses], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bothGtpuFamiliesMayBeAsked.watch : Watch bothGtpuFamiliesMayBeAsked where read := observe (elementsTreated [.asksBothGtpuFamilies])

/-! ## What the UP function does -/

/-- An F-TEID with CH in a request, and the F-TEID that the UP function has assigned for it in the response.
From: 29.244 8.2.3 -/
structure FteidAssigned where
  asked : Octets
  assigned : Octets
deriving DecidableEq
def fteidsAssigned (s : PfcpStep) : List FteidAssigned := match s.happens with
  | .passes r (some q) => if !isRequest q.message || r.message.cause != some 1 then [] else
    let given := detectionsReturned r.message.all
    (detectionsAsked q.message.all).flatMap fun d => match given.find? fun g => g.kind == d.kind && g.id == d.id with
      | none => []
      | some g => ((d.elements.contents 21 ++ d.redundantFteids).filter choosesFteid).zipWith FteidAssigned.mk (g.elements.contents 21)
  | _ => []
/-- The F-TEID that the UP function assigns because of CH has an IPv4 address if V4 was set in the request, and an IPv6 address if V6 was. -/
abbrev assignedFteidHasTheAddressesAsked : Rule FteidAssigned where
  sources := [⟨"29.244", "8.2.3"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := choosesFteid x.asked = true
  demands x := (bitOf x.asked 1 1 = true → bitOf x.assigned 1 1 = true) ∧ (bitOf x.asked 1 2 = true → bitOf x.assigned 1 2 = true)
  respected := ⟨[5], [1, 0, 0, 0, 6, 10, 0, 0, 2]⟩
  broken := ⟨[7], [1, 0, 0, 0, 6, 10, 0, 0, 2]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assignedFteidHasTheAddressesAsked.watch : Watch assignedFteidHasTheAddressesAsked where read := observe fteidsAssigned

/-- When SUMPC is set in the PFCPSEReq-Flags, the UP function does not measure the usage for the URRs with ASPOC that this PFCP Session Establishment Request creates. -/
abbrev sumpcStopsNewMeasurements : Rule (Service [.startsTheMeasurement]) where
  sources := [⟨"29.244", "8.2.136"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := ∀ c ∈ [ServiceCircumstance.urrCreated, .obeysThePause, .sumpcReceived], c ∈ x.known
  demands x := x.done = false
  respected := ⟨.startsTheMeasurement, [.urrCreated, .obeysThePause, .sumpcReceived], false⟩
  broken := ⟨.startsTheMeasurement, [.urrCreated, .obeysThePause, .sumpcReceived], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sumpcStopsNewMeasurements.watch : Watch sumpcStopsNewMeasurements where read := observe (services [.startsTheMeasurement])

/-- How a UP function measures packet delays. `asked`: the content of the Requested QoS Monitoring. `byPaths`: by GTP-U path monitoring; `byTimes`: by the time information of the RAN and the UPF in GTP-U packets.
From: 29.244 8.2.167 -/
structure DelaysMeasured where
  asked : Octets
  byPaths : Bool
  byTimes : Bool
deriving DecidableEq
def delaysMeasured (es : List Event) : List (Nat × DelaysMeasured) := (elementActs es).filterMap fun
  | (n, _, .measuresTheDelays a p t) => some (n, ⟨a, p, t⟩)
  | _ => none
/-- The UP function measures the downlink, uplink and round trip packet delays asked for by GTP-U path monitoring when GTPUPM is 1, and by the time information of the RAN and the UPF in GTP-U packets when it is 0. -/
abbrev delaysAreMeasuredAsAsked : Rule DelaysMeasured where
  sources := [⟨"29.244", "8.2.167"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := (bitOf x.asked 1 1 || bitOf x.asked 1 2 || bitOf x.asked 1 3) = true
  demands x := x.byPaths = bitOf x.asked 1 4 ∧ x.byTimes = !bitOf x.asked 1 4
  respected := ⟨[9, 0], true, false⟩
  broken := ⟨[1, 0], true, false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def delaysAreMeasuredAsAsked.watch : Watch delaysAreMeasuredAsAsked where read := delaysMeasured

/-- When a URR has MNOP, and the UP function supports it, a usage report with a volume also has the numbers of packets: total, uplink and downlink. -/
abbrev packetsAreCountedWhenAsked : Rule UsageReported where
  sources := [⟨"29.244", "8.2.68"⟩]
  strength := .must
  actors := ["UP function"]
  applies x := x.packets = true ∧ x.urr.any (·.bit 100 5) = true ∧ x.report.has 66 = true
  demands x := [4, 5, 6].all (x.report.bit 66) = true
  respected := { report := [(81, [0, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [2, 0, 0]), (66, [63] ++ octets 8 9 ++ octets 8 4 ++ octets 8 5 ++ octets 8 3 ++ octets 8 1 ++ octets 8 2)], urr := some [(81, [0, 0, 0, 1]), (62, [2]), (100, [16])], sequence := some 1, packets := true }
  broken := { report := [(81, [0, 0, 0, 1]), (104, [0, 0, 0, 1]), (63, [2, 0, 0]), (66, [7] ++ octets 8 9 ++ octets 8 4 ++ octets 8 5)], urr := some [(81, [0, 0, 0, 1]), (62, [2]), (100, [16])], sequence := some 1, packets := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetsAreCountedWhenAsked.watch : Watch packetsAreCountedWhenAsked where read := observe usageReported

/-- When the UPF reports that it has added the PDU session to the replication tree of an IP multicast flow, or taken it out, the usage report with the Join or Leave IP Multicast Information has the trigger IPMJL. -/
abbrev joinReportHasItsTrigger : Rule (AimSeen [.joinReport]) where
  sources := [⟨"29.244", "8.2.41"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies _ := True
  demands x := (x.request.contents 80).any (fun r => ((elementsOf r).has 189 || (elementsOf r).has 190) && ((elementsOf r).first 63).any fun t => bitOf t 3 3) = true
  respected := { aim := .joinReport, ids := [1], value := [239, 0, 0, 1, 10, 0, 0, 7], message := .sessionReportRequest, request := [(39, [2]), (80, ie 81 [0, 0, 0, 1] ++ ie 104 [0, 0, 0, 0] ++ ie 63 [0, 0, 4] ++ group 189 [ie 191 [2, 239, 0, 0, 1], ie 192 [2, 10, 0, 0, 7]])], after := [] }
  broken := { aim := .joinReport, ids := [1], value := [239, 0, 0, 1, 10, 0, 0, 7], message := .sessionReportRequest, request := [(39, [2]), (80, ie 81 [0, 0, 0, 1] ++ ie 104 [0, 0, 0, 0] ++ ie 63 [0, 0, 0] ++ group 189 [ie 191 [2, 239, 0, 0, 1], ie 192 [2, 10, 0, 0, 7]])], after := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def joinReportHasItsTrigger.watch : Watch joinReportHasItsTrigger where read := observe (aimsSeen [.joinReport])

/-! ## BARs, packets discarded, and PFDs accepted in part -/

/-- The elements of a BAR that say how to buffer: Downlink Data Notification Delay, DL Buffering Duration, DL Buffering Suggested Packet Count, Suggested Buffering Packets Count, MT-EDT and MT-SDT Control Information, Extended DL Buffering Notification Policy. -/
def bufferingTypes : List Nat := [46, 47, 48, 140, 249, 347, 346]
/-- The BARs that a request creates. -/
def barsCreated (request : Elements) : List Nat := (request.contents 85).map fun b => number (((elementsOf b).first 88).getD [])
/-- Where the buffering parameters of a session are when a request creates or modifies it. `created`: the BARs that the request creates. `fars`: the elements of each FAR that the session then has.
From: 29.244 5.2.1 -/
structure BarsAsked where
  created : List Nat := []
  fars : List Elements
deriving DecidableEq
def barsAsked (s : PfcpStep) : List BarsAsked := (sessionsAsked s).map fun x => ⟨barsCreated x.request, (x.after.filter (·.kind == 3)).map (·.elements)⟩
/-- Buffering parameters are in a BAR created for the PFCP session, never in a FAR itself, and a FAR names this BAR: when a request creates a BAR, the session then has such a FAR. -/
abbrev bufferingParametersAreInABar : Rule BarsAsked where
  sources := [⟨"29.244", "5.2.1"⟩]
  strength := .must
  actors := ["CP function", "SMF"]
  applies x := x.created ≠ [] ∨ x.fars.any (bufferingTypes.any ·.has) = true
  demands x := (∀ b ∈ x.created, x.fars.any (fun f => (f.contents 88).any (number · == b)) = true) ∧ x.fars.any (bufferingTypes.any ·.has) = false
  respected := ⟨[1], [[(44, [4, 0]), (88, [1])]]⟩
  broken := ⟨[1], [[(44, [4, 0])]]⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bufferingParametersAreInABar.watch : Watch bufferingParametersAreInABar where read := observe barsAsked

/-- A downlink packet for a FAR with this Apply Action, as `ElementAct.meetsTheLimits` says it.
From: 29.244 5.28.1 -/
structure DiscardSeen where
  applied : Octets
  first : Bool
  durationOver : Bool
  countOver : Bool
  told : Bool
deriving DecidableEq
def discardsSeen (es : List Event) : List (Nat × DiscardSeen) := (elementActs es).filterMap fun
  | (n, _, .meetsTheLimits a f d c t) => some (n, ⟨a, f, d, c, t⟩)
  | _ => none
/-- With BUFF and DDPN in the Apply Action, the UP function reports the first downlink packet discarded for a service data flow when the DL Buffering Duration or the DL Buffering Suggested Packet Count is exceeded, and reports none before. -/
abbrev discardIsToldOnceALimitIsExceeded : Rule DiscardSeen where
  sources := [⟨"29.244", "5.28.1"⟩]
  strength := .must
  actors := ["UP function", "UPF"]
  applies x := bitOf x.applied 1 3 = true ∧ bitOf x.applied 2 3 = true
  demands x := x.told = (x.first && (x.durationOver || x.countOver))
  respected := ⟨[4, 4], true, true, false, true⟩
  broken := ⟨[4, 4], true, false, false, true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def discardIsToldOnceALimitIsExceeded.watch : Watch discardIsToldOnceALimitIsExceeded where read := discardsSeen

/-- A PFD Management Response with the cause "Request partially accepted". `asked`: the Application IDs of the request. `told`: the Application ID and the cause in each PFD Partial Failure Information.
From: 29.244 5.42 -/
structure PfdsPartlyAccepted where
  asked : List Octets
  told : List (Option Octets × Option Nat)
deriving DecidableEq
def pfdsPartlyAccepted (s : PfcpStep) : List PfdsPartlyAccepted := match s.happens with
  | .passes r (some q) => if !q.message.is .pfdManagementRequest || r.message.cause != some 3 then [] else
    [⟨(q.message.all.contents 58).filterMap fun p => (elementsOf p).first 24, (r.message.all.contents 397).map fun f => ((elementsOf f).first 24, ((elementsOf f).first 19).map number)⟩]
  | _ => []
/-- When the UP function accepts a PFD Management Request in part, its response has a PFD Partial Failure Information for the applications whose PFDs failed: each names an Application ID of the request and gives the cause of the failure. -/
abbrev partialPfdAnswerSaysWhatFailed : Rule PfdsPartlyAccepted where
  sources := [⟨"29.244", "5.42"⟩]
  strength := .must
  actors := ["UP function"]
  applies _ := True
  demands x := x.told ≠ [] ∧ ∀ t ∈ x.told, (∃ a ∈ t.1, a ∈ x.asked) ∧ ∃ c ∈ t.2, rejecting c = true
  respected := ⟨[[1], [2]], [(some [2], some 69)]⟩
  broken := ⟨[[1], [2]], []⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def partialPfdAnswerSaysWhatFailed.watch : Watch partialPfdAnswerSaysWhatFailed where read := observe pfdsPartlyAccepted

end FiveG.Pfcp
