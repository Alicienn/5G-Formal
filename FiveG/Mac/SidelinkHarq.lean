import FiveG.Mac.SidelinkGrants

/-! Sidelink HARQ and SL-PRS transmission (38.321 5.22.1.3) and the reception of SL-SCH and SL-PRS (5.22.2).

## How a course says it

* The Sidelink HARQ entity treats a sidelink grant: the cause `handlesSlGrant p kind`, `kind` one of `dynamicSl`, `configuredSl`, `slSelectedGrant`, and `p` the Sidelink process. What is true of the grant and of its MAC PDU is a set of facts `slTx property p`.
* The sidelink transmission information is set field by field: `setsSlInfo field p value numbers`.
* A received TB is the cause `receivesSlTb p decoded dst src destination source`: whether its data was successfully decoded now, the DST and SRC fields of its MAC subheader, and the Destination and Source ID of its SCI. What the SCI says is `sciIs property p` (see `SidelinkGrants`). -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

def slTx (property p : String) : Act := fact ("the process of a sidelink transmission " ++ property) "" p
def Memory.slt (m : Memory) (property p : String) : Bool := m.is (slTx property p)
def handlesSlGrant (p kind : String) : Act := { verb := "treats a sidelink grant", about := p, name := kind }
def isSlGrantHandled (s : Step) : Bool := causeIs "treats a sidelink grant" s
/-- Properties of a grant and of its MAC PDU. -/
def grantInitial := "on a grant used for initial transmission"
def noPduInPeriod := "without any MAC PDU obtained in this period of its configured sidelink grant"
def noPduBefore := "without any MAC PDU obtained in the previous grant, whose PSCCH and 2nd stage SCI are outside the SL DRX Active time of any destination"
def initialOutsideDrx := "whose durations for initial transmission are all outside the SL DRX Active time of the destination"
def retxOutsideDrx := "with durations for retransmission outside the SL DRX Active time of the destination"
def slPduObtained := "with a MAC PDU obtained from the Multiplexing and assembly entity"
def slEmptyBuffer := "with an empty HARQ buffer"
def slHarqIdUnknown := "on a PDCCH grant whose HARQ Process ID is associated with no Sidelink process"
def slHarqIdSet := "on a grant with a HARQ Process ID set"

def associatesSl (p : String) : Act := { verb := "associates the Sidelink process with the grant", about := p }
def associatesId (p : String) : Act := { verb := "associates the HARQ Process ID with the Sidelink process", about := p }
def ignoresSl (p : String) : Act := { verb := "ignores the sidelink grant", about := p }
def deliversSl (p : String) : Act := { verb := "delivers to the Sidelink process", name := "sidelink grant and transmission information", about := p }
def triggersSlTx (new : Bool) (p : String) : Act := { verb := "instructs the Sidelink process", name := if new then "new transmission" else "retransmission", about := p }
def obtainsSl (p : String) : Act := obtains "Sidelink Multiplexing and assembly entity" p
/-- The grant is treated as one for an initial transmission. -/
def treatedInitial (m : Memory) (p kind : String) : Bool := m.slt grantInitial p || (kind == configuredSl && m.slt noPduInPeriod p) || ((kind == dynamicSl || kind == slSelectedGrant) && m.slt noPduBefore p)
def byNetwork (kind : String) : Bool := kind == dynamicSl || kind == configuredSl

/-- A sidelink grant is treated as one for initial transmission when the entity determined so; for a configured grant, when no MAC PDU was obtained in its sl-PeriodCG; for a dynamic or selected one, when none was obtained in the previous grant because its PSCCH and 2nd stage SCI were outside the SL DRX Active time of every destination with data. A Sidelink process is then associated with it, and:
if all the durations for initial transmission of a dynamic or configured grant are outside the SL DRX Active time of the destination, the grant is ignored; else the MAC PDU and SL-PRS, if any, are obtained from the Multiplexing and assembly entity; with a MAC PDU, the HARQ Process ID set for the grant, if any, is associated with the process, the MAC PDU, the grant and the transmission information are delivered to the process and a new transmission is triggered; without one, the HARQ buffer of the process is flushed. -/
abbrev slInitialGrant : Rule (Answer "slInitialGrant") where
  sources := [⟨"38.321", "5.22.1.3.1"⟩, ⟨"38.321", "5.22.1.4.2"⟩]
  strength := .must
  actors := ["Sidelink HARQ entity"]
  applies x := treatedInitial x.m x.act.about x.act.name = true
  demands x := (let p := x.act.about; let ignored := byNetwork x.act.name && x.m.slt initialOutsideDrx p; let got := x.m.slt slPduObtained p
    !x.skips (associatesSl p) && tells x [(ignoresSl p, ignored), (obtainsSl p, !ignored), (deliversSl p, !ignored && got), (triggersSlTx true p, !ignored && got), (flushes (harqBuffer p), !ignored && !got), (triggersSlTx false p, false)]
    && (ignored || !got || !x.m.slt slHarqIdSet p || !x.skips (associatesId p))) = true
  respected := answer _ (handlesSlGrant "SL 1" dynamicSl) [associatesSl "SL 1", obtainsSl "SL 1", deliversSl "SL 1", triggersSlTx true "SL 1"] { facts := [slTx grantInitial "SL 1", slTx slPduObtained "SL 1"] }
  broken := answer _ (handlesSlGrant "SL 1" dynamicSl) [associatesSl "SL 1", obtainsSl "SL 1", deliversSl "SL 1", triggersSlTx true "SL 1"] { facts := [slTx grantInitial "SL 1", slTx slPduObtained "SL 1", slTx initialOutsideDrx "SL 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slInitialGrant.watch : Watch slInitialGrant where read := look (answeringAll "slInitialGrant" (isSlGrantHandled))

/-- A sidelink grant for retransmission is ignored if its HARQ Process ID belongs to a Sidelink process whose HARQ buffer is empty, if the HARQ Process ID of a grant received on the PDCCH is associated with no process, or if durations for retransmission of a dynamic or configured grant are outside the SL DRX Active time of the destination. Otherwise, the grant and the transmission information are delivered to its process, with the SL-PRS if available, and a retransmission is triggered. -/
abbrev slRetxGrant : Rule (Answer "slRetxGrant") where
  sources := [⟨"38.321", "5.22.1.3.1"⟩]
  strength := .must
  actors := ["Sidelink HARQ entity"]
  applies x := treatedInitial x.m x.act.about x.act.name = false
  demands x := (let p := x.act.about; let ignored := x.m.slt slEmptyBuffer p || x.m.slt slHarqIdUnknown p || (byNetwork x.act.name && x.m.slt retxOutsideDrx p)
    tells x [(ignoresSl p, ignored), (deliversSl p, !ignored), (triggersSlTx false p, !ignored), (triggersSlTx true p, false)]) = true
  respected := answer _ (handlesSlGrant "SL 1" dynamicSl) [deliversSl "SL 1", triggersSlTx false "SL 1"]
  broken := answer _ (handlesSlGrant "SL 1" dynamicSl) [deliversSl "SL 1", triggersSlTx false "SL 1"] { facts := [slTx slEmptyBuffer "SL 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slRetxGrant.watch : Watch slRetxGrant where read := look (answeringAll "slRetxGrant" (isSlGrantHandled))

/-- The number of transmitting Sidelink processes of a carrier, of those for several MAC PDUs in mode 2, and of Sidelink HARQ entities for transmission on it. -/
def runsSlProcesses (carrier : String) (processes severalPdus entities : Int) : Act := { verb := "maintains Sidelink processes", name := carrier, numbers := [processes, severalPdus, entities] }

/-- For each carrier, the entity has at most one Sidelink HARQ entity for transmission on SL-SCH, with at most 16 transmitting Sidelink processes, of which at most 4 are for transmissions of several MAC PDUs in resource allocation mode 2. -/
abbrev slProcessLimits : Rule (Answer "slProcessLimits") where
  sources := [⟨"38.321", "5.22.1.3.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (match x.act.numbers with | [n, several, entities] => n ≤ 16 && several ≤ 4 && entities ≤ 1 | _ => true) = true
  respected := { m := {}, act := runsSlProcesses "SL carrier 1" 16 4 1, cause := { verb := "begins" } }
  broken := { m := {}, act := runsSlProcesses "SL carrier 1" 16 5 1, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slProcessLimits.watch : Watch slProcessLimits where read := look (answeringAll "slProcessLimits" (fun s => s.isDeed "maintains Sidelink processes"))

/-! ## The sidelink transmission information -/

def setsSlInfo (field p : String) (value : String := "") (numbers : List Int := []) : Act := { verb := "sets the sidelink transmission information", name := field, about := p, value, numbers }
def isSlInfo (field : String) (s : Step) : Bool := s.isDeed "sets the sidelink transmission information" field
def sourceL1 := "Source Layer-1 ID"
def destinationL1 := "Destination Layer-1 ID"
/-- The Layer-2 IDs of the MAC PDU of the process. -/
def pduSource (p : String) (id : Int) : Act := known "Source Layer-2 ID of the MAC PDU" id p
def pduDestination (p : String) (id : Int) : Act := known "Destination Layer-2 ID of the MAC PDU" id p

/-- In the sidelink transmission information, the Source Layer-1 ID is the 8 LSB of the Source Layer-2 ID of the MAC PDU, and the Destination Layer-1 ID the 16 LSB of its Destination Layer-2 ID. -/
abbrev slLayerOneIds : Rule (Answer "slLayerOneIds") where
  sources := [⟨"38.321", "5.22.1.3.1"⟩]
  strength := .must
  actors := ["Sidelink HARQ entity"]
  applies x := (if x.act.name = sourceL1 then x.m.knows "Source Layer-2 ID of the MAC PDU" x.act.about else x.m.knows "Destination Layer-2 ID of the MAC PDU" x.act.about).isSome = true
  demands x := ∀ id ∈ (if x.act.name = sourceL1 then x.m.knows "Source Layer-2 ID of the MAC PDU" x.act.about else x.m.knows "Destination Layer-2 ID of the MAC PDU" x.act.about), x.act.num = some (if x.act.name = sourceL1 then id % 256 else id % 65536)
  respected := { m := { facts := [pduSource "SL 1" 0xABCDEF] }, act := setsSlInfo sourceL1 "SL 1" "" [0xEF], cause := handlesSlGrant "SL 1" dynamicSl }
  broken := { m := { facts := [pduDestination "SL 1" 0xABCDEF] }, act := setsSlInfo destinationL1 "SL 1" "" [0xEF], cause := handlesSlGrant "SL 1" dynamicSl }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slLayerOneIds.watch : Watch slLayerOneIds where read := look (answeringAll "slLayerOneIds" (fun s => isSlInfo sourceL1 s || isSlInfo destinationL1 s))

def castType := "cast type indicator"
def castUnicast := "unicast"
def castGroupcast := "groupcast"
def castBroadcast := "broadcast"
def pduDiscovery := "of a MAC PDU for NR sidelink discovery"
def pduOnlyCes := "of a MAC PDU with only Sidelink MAC CEs"
def pduOnlyCondition := "of a MAC PDU with only an Inter-UE Coordination Information of non-preferred resources, triggered by a condition"
/-- The cast type that upper layers indicate for this process. -/
def castOf (p cast : String) : Act := fact "the process of a transmission that upper layers indicate as" cast p
def castIndicated (m : Memory) (p : String) : Option String := (m.get "is" "the process of a transmission that upper layers indicate as" p).map (·.value)

/-- The cast type indicator is: broadcast for a MAC PDU of NR sidelink discovery; one of broadcast, groupcast and unicast for a MAC PDU with only a Sidelink Inter-UE Coordination Information MAC CE of a non-preferred resource set that a condition other than an explicit request triggered; unicast for another MAC PDU with only Sidelink MAC CEs; and else the one of the three that upper layers indicate, as for an SL-PRS on a Dedicated SL-PRS pool. -/
abbrev slCastType : Rule (Answer "slCastType") where
  sources := [⟨"38.321", "5.22.1.3.1"⟩, ⟨"38.321", "5.22.1.3.4"⟩]
  strength := .must
  actors := ["Sidelink HARQ entity", "MAC entity"]
  applies x := True
  demands x := (let p := x.act.about; if x.m.slt pduDiscovery p then x.act.value == castBroadcast
    else if x.m.slt pduOnlyCondition p then [castBroadcast, castGroupcast, castUnicast].contains x.act.value
    else if x.m.slt pduOnlyCes p then x.act.value == castUnicast else [castBroadcast, castGroupcast, castUnicast].contains x.act.value && (castIndicated x.m p).all (· == x.act.value)) = true
  respected := { m := { facts := [castOf "SL 1" castGroupcast] }, act := setsSlInfo castType "SL 1" castGroupcast, cause := handlesSlGrant "SL 1" dynamicSl }
  broken := { m := { facts := [slTx pduDiscovery "SL 1"] }, act := setsSlInfo castType "SL 1" castUnicast, cause := handlesSlGrant "SL 1" dynamicSl }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slCastType.watch : Watch slCastType where read := look (answeringAll "slCastType" (isSlInfo castType))

def feedbackIndicator := "HARQ feedback enabled/disabled indicator"
def enabledWord := "enabled"
def disabledWord := "disabled"
def pduFeedback := "of a MAC PDU with HARQ feedback enabled"

/-- The HARQ feedback enabled/disabled indicator is set to enabled if HARQ feedback has been enabled for the MAC PDU, and to disabled if not. -/
abbrev slFeedbackIndicated : Rule (Answer "slFeedbackIndicated") where
  sources := [⟨"38.321", "5.22.1.3.1"⟩]
  strength := .must
  actors := ["Sidelink HARQ entity"]
  applies x := True
  demands x := x.act.value = (if x.m.slt pduFeedback x.act.about then enabledWord else disabledWord)
  respected := { m := { facts := [slTx pduFeedback "SL 1"] }, act := setsSlInfo feedbackIndicator "SL 1" enabledWord, cause := handlesSlGrant "SL 1" dynamicSl }
  broken := { m := {}, act := setsSlInfo feedbackIndicator "SL 1" enabledWord, cause := handlesSlGrant "SL 1" dynamicSl }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slFeedbackIndicated.watch : Watch slFeedbackIndicated where read := look (answeringAll "slFeedbackIndicated" (isSlInfo feedbackIndicator))

/-- The NDI of the previous transmission for the same Sidelink identification information and Sidelink process ID. -/
def previousNdi (p : String) (v : Int) : Act := known "NDI of the previous transmission of the Sidelink process ID" v p

/-- For a new transmission, the NDI is set to the toggled value of the one in the previous transmission with the same Sidelink identification information and Sidelink process ID of the MAC PDU. -/
abbrev slNdiToggled : Rule (Answer "slNdiToggled") where
  sources := [⟨"38.321", "5.22.1.3.1"⟩]
  strength := .must
  actors := ["Sidelink HARQ entity"]
  applies x := (x.m.knows "NDI of the previous transmission of the Sidelink process ID" x.act.about).isSome = true ∧ x.cause.verb = "treats a sidelink grant" ∧ treatedInitial x.m x.act.about x.cause.name = true
  demands x := ∀ v ∈ x.m.knows "NDI of the previous transmission of the Sidelink process ID" x.act.about, x.act.num = some (1 - v)
  respected := { m := { facts := [slTx grantInitial "SL 1", previousNdi "SL 1" 0] }, act := setsSlInfo ndi "SL 1" "" [1], cause := handlesSlGrant "SL 1" dynamicSl }
  broken := { m := { facts := [slTx grantInitial "SL 1", previousNdi "SL 1" 1] }, act := setsSlInfo ndi "SL 1" "" [1], cause := handlesSlGrant "SL 1" dynamicSl }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slNdiToggled.watch : Watch slNdiToggled where read := look (answeringAll "slNdiToggled" (isSlInfo ndi))

/-- The priority values of the logical channels and MAC CEs of the MAC PDU and of its SL-PRS. -/
def pduPriorities (p : String) (values : List Int) : Act := { verb := "knows", name := "priorities in the MAC PDU", about := p, numbers := values }
def prioritiesOf (m : Memory) (p : String) : List Int := ((m.get "knows" "priorities in the MAC PDU" p).map (·.numbers)).getD []

/-- The priority of the sidelink transmission information is the value of the highest priority among the logical channels and the MAC CEs of the MAC PDU and the SL-PRS, if any: the lowest value. -/
abbrev slPrioritySet : Rule (Answer "slPrioritySet") where
  sources := [⟨"38.321", "5.22.1.3.1"⟩, ⟨"38.321", "5.22.1.3.1a"⟩]
  strength := .must
  actors := ["Sidelink HARQ entity"]
  applies x := prioritiesOf x.m x.act.about ≠ []
  demands x := x.act.num = leastOf (prioritiesOf x.m x.act.about)
  respected := { m := { facts := [pduPriorities "SL 1" [4, 2, 7]] }, act := setsSlInfo priorityWord "SL 1" "" [2], cause := handlesSlGrant "SL 1" dynamicSl }
  broken := { m := { facts := [pduPriorities "SL 1" [4, 2, 7]] }, act := setsSlInfo priorityWord "SL 1" "" [7], cause := handlesSlGrant "SL 1" dynamicSl }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slPrioritySet.watch : Watch slPrioritySet where read := look (answeringAll "slPrioritySet" (isSlInfo priorityWord))

def ackKind := "groupcast acknowledgement"
def negativeOnly := "negative-only acknowledgement"
def positiveNegative := "positive-negative acknowledgement"
/-- Upper layers gave a group size and a member ID; a slot has candidate PSFCH resources for this grant in at least the number of the group size. -/
def groupKnown := "with a group size and a member ID, the size being within the candidate PSFCH resources of a slot"

/-- With HARQ feedback enabled for groupcast, positive-negative acknowledgement may be selected only when upper layers provide both a group size and a member ID and a slot has as many candidate PSFCH resources for the grant as the group size, or more; negative-only acknowledgement may be selected in any case, and is selected in the others. -/
abbrev slGroupcastAck : Rule (Answer "slGroupcastAck") where
  sources := [⟨"38.321", "5.22.1.3.1"⟩]
  strength := .must
  actors := ["Sidelink HARQ entity"]
  applies x := True
  demands x := x.act.value = negativeOnly ∨ (x.act.value = positiveNegative ∧ x.m.slt groupKnown x.act.about = true)
  respected := { m := { facts := [slTx groupKnown "SL 1"] }, act := setsSlInfo ackKind "SL 1" positiveNegative, cause := handlesSlGrant "SL 1" dynamicSl }
  broken := { m := {}, act := setsSlInfo ackKind "SL 1" positiveNegative, cause := handlesSlGrant "SL 1" dynamicSl }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slGroupcastAck.watch : Watch slGroupcastAck where read := look (answeringAll "slGroupcastAck" (isSlInfo ackKind))

def rangeRequirement := "communication range requirement"
def zoneField := "Zone_id"
def zoneReady := "with the UE's location, sl-TransRange of a logical channel of the MAC PDU, and sl-ZoneConfig"
/-- The communication ranges (sl-TransRange) of the logical channels of the MAC PDU. -/
def pduRanges (p : String) (values : List Int) : Act := { verb := "knows", name := "communication ranges in the MAC PDU", about := p, numbers := values }
/-- The Zone_id calculated with the sl-ZoneLength that corresponds to this communication range requirement. -/
def zoneFor (p : String) (range zone : Int) : Act := { verb := "knows", name := "Zone_id by communication range", about := p, numbers := [range, zone] }

/-- When negative-only acknowledgement is selected for groupcast, the UE's location is available, sl-TransRange is configured for a logical channel of the MAC PDU and sl-ZoneConfig is configured: the communication range requirement is the longest communication range of the logical channels of the MAC PDU, and Zone_id is the one calculated with the sl-ZoneLength that corresponds to this requirement. -/
abbrev slZoneSet : Rule (Answer "slZoneSet") where
  sources := [⟨"38.321", "5.22.1.3.1"⟩]
  strength := .must
  actors := ["Sidelink HARQ entity"]
  applies x := x.act.value = negativeOnly ∧ x.m.slt zoneReady x.act.about = true ∧ ((x.m.get "knows" "communication ranges in the MAC PDU" x.act.about).bind fun f => greatestOf f.numbers).isSome = true
  demands x := ∀ r ∈ (x.m.get "knows" "communication ranges in the MAC PDU" x.act.about).bind (fun f => greatestOf f.numbers), x.skips (setsSlInfo rangeRequirement x.act.about "" [r]) = false
    ∧ (x.did.all fun a => !(a.verb == "sets the sidelink transmission information" && a.about == x.act.about) || (a.name != rangeRequirement || a.num == some r) && (a.name != zoneField || (x.m.get "knows" "Zone_id by communication range" x.act.about).all fun f => f.at 0 == some r && f.at 1 == a.num)) = true
    ∧ (x.omitted.any fun a => a.verb == "sets the sidelink transmission information" && a.name == zoneField && a.about == x.act.about) = false
  respected := { m := { facts := [slTx zoneReady "SL 1", pduRanges "SL 1" [50, 300], zoneFor "SL 1" 300 77] }, act := setsSlInfo ackKind "SL 1" negativeOnly, cause := handlesSlGrant "SL 1" dynamicSl, did := [setsSlInfo rangeRequirement "SL 1" "" [300], setsSlInfo zoneField "SL 1" "" [77]] }
  broken := { m := { facts := [slTx zoneReady "SL 1", pduRanges "SL 1" [50, 300], zoneFor "SL 1" 300 77] }, act := setsSlInfo ackKind "SL 1" negativeOnly, cause := handlesSlGrant "SL 1" dynamicSl, did := [setsSlInfo rangeRequirement "SL 1" "" [50], setsSlInfo zoneField "SL 1" "" [77]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slZoneSet.watch : Watch slZoneSet where read := look (answeringAll "slZoneSet" (isSlInfo ackKind))

def prsRequest := "SL-PRS request"
def prsResourceId := "SL-PRS resource ID"
def redundancyVersion := "Redundancy version"
def slProcessField := "Sidelink process ID"
def asksPeerPrs := "for which upper layers trigger the SL-PRS transmission of the peer UE"
def prsAvailable := "with an SL-PRS"
def slFieldOmitted {k : String} (x : Answer k) (field : String) : Bool := x.omitted.any fun a => a.verb == "sets the sidelink transmission information" && a.name == field && a.about == x.act.about

/-- When a MAC PDU is obtained for a new transmission, its transmission information has all its fields set: Source and Destination Layer-1 ID, Sidelink process ID, NDI, cast type indicator, HARQ feedback indicator, priority and redundancy version; with HARQ feedback enabled for groupcast, the kind of acknowledgement; the SL-PRS request, set to request, exactly when upper layers trigger the SL-PRS transmission of the peer UE; and, with an SL-PRS, its resource ID, which a retransmission with an SL-PRS sets too. -/
abbrev slInfoComplete : Rule (Answer "slInfoComplete") where
  sources := [⟨"38.321", "5.22.1.3.1"⟩]
  strength := .must
  actors := ["Sidelink HARQ entity"]
  applies x := True
  demands x := (let p := x.act.about; let new := treatedInitial x.m p x.act.name && x.m.slt slPduObtained p && !x.does (ignoresSl p); let again := !treatedInitial x.m p x.act.name && !x.does (ignoresSl p)
    (!new || ([sourceL1, destinationL1, slProcessField, ndi, castType, feedbackIndicator, priorityWord, redundancyVersion].all (!slFieldOmitted x ·) && (!(x.m.slt pduFeedback p && castIndicated x.m p == some castGroupcast) || !slFieldOmitted x ackKind) && x.exactly (setsSlInfo prsRequest p "request") (x.m.slt asksPeerPrs p)))
    && (!((new || again) && x.m.slt prsAvailable p) || !slFieldOmitted x prsResourceId)) = true
  respected := answer _ (handlesSlGrant "SL 1" dynamicSl) [associatesSl "SL 1", obtainsSl "SL 1", setsSlInfo prsRequest "SL 1" "request", deliversSl "SL 1", triggersSlTx true "SL 1"] { facts := [slTx grantInitial "SL 1", slTx slPduObtained "SL 1", slTx asksPeerPrs "SL 1"] }
  broken := answer _ (handlesSlGrant "SL 1" dynamicSl) [associatesSl "SL 1", obtainsSl "SL 1", deliversSl "SL 1", triggersSlTx true "SL 1"] { facts := [slTx grantInitial "SL 1", slTx slPduObtained "SL 1"] } [setsSlInfo priorityWord "SL 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slInfoComplete.watch : Watch slInfoComplete where read := look (answeringAll "slInfoComplete" (isSlGrantHandled))

/-! ## The Sidelink process (5.22.1.3.1a) -/

def storesSl (what p : String) : Act := { verb := "stores in the Sidelink process", name := what, about := p }
def generatesSl (p : String) : Act := { verb := "generates a sidelink transmission", about := p }

def sciTx := "transmit SCI"
def slSchTx := "generate a sidelink transmission"

/-- Asked for a new transmission, the Sidelink process stores the MAC PDU in its HARQ buffer and the sidelink grant that it receives, and generates a transmission; asked for a retransmission, it stores the sidelink grant and generates a transmission. -/
abbrev slProcessStores : Rule (Answer "slProcessStores") where
  sources := [⟨"38.321", "5.22.1.3.1a"⟩]
  strength := .must
  actors := ["Sidelink process"]
  applies x := True
  demands x := (x.act.name = "retransmission" ∨ x.fulfils (storesSl "MAC PDU" x.act.about) = true) ∧ x.meets [storesSl "sidelink grant" x.act.about, generatesSl x.act.about] = true
  respected := { m := {}, act := triggersSlTx true "SL 1", cause := handlesSlGrant "SL 1" dynamicSl, did := [storesSl "MAC PDU" "SL 1", storesSl "sidelink grant" "SL 1", generatesSl "SL 1", instructs sciTx "SL 1", instructs slSchTx "SL 1"] }
  broken := { m := {}, act := triggersSlTx false "SL 1", cause := handlesSlGrant "SL 1" dynamicSl, did := [storesSl "sidelink grant" "SL 1"], omitted := [generatesSl "SL 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slProcessStores.watch : Watch slProcessStores where read := look (answeringAll "slProcessStores" (fun s => s.isDeed "instructs the Sidelink process"))

/-- What is true of the uplink at the time of this sidelink transmission. -/
def uplinkAtThatTime := "at the time of an uplink transmission"
def slWithUplink := "that the MAC entity, or this one and the other, can make simultaneously with the uplink"
def uplinkIsProtected := "at the time of an uplink MAC PDU of Msg3 or MSGA or prioritized by 5.4.2.2"
def slPrioritized := "prioritized over the uplink transmission"
def slMaySend (m : Memory) (p : String) : Bool := !m.slt uplinkAtThatTime p || m.slt slWithUplink p || (!m.slt uplinkIsProtected p && m.slt slPrioritized p)
def psfchTx := "monitor PSFCH"
def slPucchConfig := "sl-PUCCH-Config"
def performsPsfch (p : String) : Act := { performs "5.22.1.3.2" with about := p }

/-- To generate a transmission outside a Dedicated SL-PRS pool, when there is no uplink transmission, or the MAC entity, or this one and the other one, can make both at the same time, or the uplink MAC PDU is neither from the Msg3 or MSGA buffer nor prioritized by 5.4.2.2 and the sidelink is prioritized over it: the physical layer is instructed to transmit the SCI by the stored grant with its transmission information, and to generate the transmission; to monitor PSFCH, with the reception of 5.22.1.3.2, exactly if HARQ feedback is enabled for the MAC PDU; and with sl-PUCCH-Config for the grant, the acknowledgement on PUCCH is determined (5.22.1.3.2). Else, nothing is sent. -/
abbrev slTransmissionMade : Rule (Answer "slTransmissionMade") where
  sources := [⟨"38.321", "5.22.1.3.1a"⟩]
  strength := .must
  actors := ["Sidelink process"]
  applies x := True
  demands x := (let p := x.act.about; let go := slMaySend x.m p; tells x [(instructs sciTx p, go), (instructs slSchTx p, go), (instructs psfchTx p, go && x.m.slt pduFeedback p)]
    && (!(go && (x.m.slt pduFeedback p || x.m.has slPucchConfig)) || !x.skips (performsPsfch p))) = true
  respected := { m := { facts := [slTx pduFeedback "SL 1"] }, act := generatesSl "SL 1", cause := handlesSlGrant "SL 1" dynamicSl, did := [instructs sciTx "SL 1", instructs slSchTx "SL 1", instructs psfchTx "SL 1", performsPsfch "SL 1"] }
  broken := { m := { facts := [slTx uplinkAtThatTime "SL 1"] }, act := generatesSl "SL 1", cause := handlesSlGrant "SL 1" dynamicSl, did := [instructs sciTx "SL 1", instructs slSchTx "SL 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slTransmissionMade.watch : Watch slTransmissionMade where read := look (answeringAll "slTransmissionMade" (fun s => s.isDeed "generates a sidelink transmission"))

/-- The transmission of the process has been made, and its acknowledgement is known. -/
def slTransmissionOver (p : String) : Act := reaches "end of a sidelink transmission and of its acknowledgement" p
def isSlOver (s : Step) : Bool := s.saying == .cause && s.act == slTransmissionOver s.act.about

/-- Only a Sidelink process for transmissions of several MAC PDUs in mode 2, or of several SL-PRSs in scheme 2, has a SL_RESOURCE_RESELECTION_COUNTER; it goes down by 1 when a transmission is the last one of its MAC PDU and SL-PRS, and at no other transmission. -/
abbrev slCounterDown : Rule (Answer "slCounterDown") where
  sources := [⟨"38.321", "5.22.1.3.1a"⟩, ⟨"38.321", "5.22.1.3.5"⟩]
  strength := .must
  actors := ["Sidelink process", "MAC entity"]
  applies x := True
  demands x := (let p := x.act.about; let down := x.m.is (slSeveral p) && x.m.is (lastSlTransmission p)
    (x.m.number slCounter p).all fun n => x.exactly (sets slCounter (n - 1) p) down) = true ∧ (x.m.is (slSeveral x.act.about) || !x.did.any fun a => a.verb == "sets" && a.name == slCounter && a.about == x.act.about) = true
  respected := answer _ (slTransmissionOver "SL 1") [sets slCounter 6 "SL 1"] { facts := [slSeveral "SL 1", lastSlTransmission "SL 1"], values := [sets slCounter 7 "SL 1"] }
  broken := answer _ (slTransmissionOver "SL 1") [sets slCounter 6 "SL 1"] { facts := [slSeveral "SL 1"], values := [sets slCounter 7 "SL 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slCounterDown.watch : Watch slCounterDown where read := look (answeringAll "slCounterDown" (isSlOver))

/-- The number of transmissions made of the MAC PDU; the maximum that sl-CG-MaxTransNumList gives for its highest priority. -/
def slTransmissions (p : String) (n : Int) : Act := known "number of transmissions of the MAC PDU" n p
def slMaxTransNum := "sl-MaxTransNum"
def gotPositive := "positively acknowledged"
def gotNoNegative := "with negative-only acknowledgement and no negative acknowledgement received"
def maxReached (m : Memory) (p : String) : Bool := match m.knows "number of transmissions of the MAC PDU" p, m.param slMaxTransNum p with | some n, some k => k ≤ n | _, _ => false

/-- After a transmission, the HARQ buffer of the Sidelink process is flushed when the number of transmissions of the MAC PDU has reached the sl-MaxTransNum configured in sl-CG-MaxTransNumList for its highest priority; when the transmission was positively acknowledged, except for a transmission of several TBs in consecutive slots with slots left for this MAC PDU; or when negative-only acknowledgement was enabled in the SCI and no negative acknowledgement was received. -/
abbrev slBufferFlushed : Rule (Answer "slBufferFlushed") where
  sources := [⟨"38.321", "5.22.1.3.1a"⟩]
  strength := .must
  actors := ["Sidelink process"]
  applies x := (maxReached x.m x.act.about || (x.m.slt gotPositive x.act.about && !x.m.is (slSlotsLeft x.act.about)) || x.m.slt gotNoNegative x.act.about) = true
  demands x := x.fulfils (flushes (harqBuffer x.act.about)) = true
  respected := answer _ (slTransmissionOver "SL 1") [flushes (harqBuffer "SL 1")] { facts := [slTransmissions "SL 1" 4, configured slMaxTransNum [4] "SL 1"] }
  broken := answer _ (slTransmissionOver "SL 1") [] { facts := [slTx gotPositive "SL 1"] } [flushes (harqBuffer "SL 1")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slBufferFlushed.watch : Watch slBufferFlushed where read := look (answeringAll "slBufferFlushed" (isSlOver))

def uplinkChosenAbove := "at the time of an uplink transmission that upper layers prioritize"
def uplinkWithCe := "at the time of an uplink MAC PDU with a MAC CE prioritized by 5.4.3.1.3"
/-- The value of the highest priority of the logical channels of all the NR uplink transmissions. -/
def uplinkPriority (p : String) (v : Int) : Act := known "highest priority value of the uplink at that time" v p
def ulThres := "ul-PrioritizationThres"
def slThres := "sl-PrioritizationThres"
def slOverUplink := "sidelink transmission"
def slPriorityConditions (m : Memory) (p : String) (dedicated : Bool) : Bool :=
  !m.slt slWithUplink p && (dedicated || (!m.slt uplinkChosenAbove p && !m.slt uplinkWithCe p))
  && (match m.param ulThres, m.knows "highest priority value of the uplink at that time" p with | some t, some v => t ≤ v | _, _ => false)
  && (match m.param slThres, leastOf (prioritiesOf m p) with | some t, some v => v < t | _, _ => false)
def onDedicated := "on a Dedicated SL-PRS resource pool"

/-- A sidelink transmission is prioritized over the uplink when it cannot be made at the same time as all the uplink transmissions, ul-PrioritizationThres is configured and the value of the highest priority of their logical channels is not lower than it, and sl-PrioritizationThres is configured and the value of the highest priority in the MAC PDU, or of the SL-PRS, is lower than it; and, outside a Dedicated SL-PRS pool, when moreover upper layers prioritize none of the uplink transmissions and no uplink MAC PDU includes a MAC CE prioritized by 5.4.3.1.3. -/
abbrev slPrioritization : Rule (Answer "slPrioritization") where
  sources := [⟨"38.321", "5.22.1.3.1a"⟩, ⟨"38.321", "5.22.1.3.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.value = "prioritized over uplink" ∨ x.act.value = "not prioritized over uplink"
  demands x := (x.act.value == "prioritized over uplink") = true ∨ slPriorityConditions x.m x.act.about (x.m.slt onDedicated x.act.about) = false
  respected := { m := { facts := [configured ulThres [5], configured slThres [3], uplinkPriority "SL 1" 6, pduPriorities "SL 1" [2]] }, act := considers slOverUplink "prioritized over uplink" "SL 1", cause := handlesSlGrant "SL 1" dynamicSl }
  broken := { m := { facts := [configured ulThres [5], configured slThres [3], uplinkPriority "SL 1" 6, pduPriorities "SL 1" [2]] }, act := considers slOverUplink "not prioritized over uplink" "SL 1", cause := handlesSlGrant "SL 1" dynamicSl }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slPrioritization.watch : Watch slPrioritization where read := look (answeringAll "slPrioritization" (fun s => s.isDeed "considers" slOverUplink))

/-! ## PSFCH, PUCCH, radio link failure (5.22.1.3.2, 5.22.1.3.3) -/

/-- After a PSSCH transmission of the process, the physical layer gives an acknowledgement (`positiveWord`, `negativeWord`), or none (the empty word). -/
def psschAnswered (p answer : String) : Act := { verb := "sees the end of the feedback of a PSSCH transmission", about := p, value := answer }
def positiveWord := "positive acknowledgement"
def negativeWord := "negative acknowledgement"
def deliversAck (p answer : String) : Act := { verb := "delivers to the Sidelink HARQ entity", name := answer, about := p }
/-- The pair of Layer-2 IDs of the process has an established PC5-RRC connection. -/
def onPc5 := "on an established PC5-RRC connection"

/-- For each PSSCH transmission, the acknowledgement obtained from the physical layer, or a negative acknowledgement if none is obtained, is delivered to the Sidelink HARQ entity for the process; and for a pair of Layer-2 IDs with an established PC5-RRC connection, the HARQ-based Sidelink RLF detection of 5.22.1.3.3 is performed. -/
abbrev slAckDelivered : Rule (Answer "slAckDelivered") where
  sources := [⟨"38.321", "5.22.1.3.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let want := if x.act.value == "" then negativeWord else x.act.value; x.fulfils (deliversAck x.act.about want) && [positiveWord, negativeWord].all (fun w => w == want || !x.does (deliversAck x.act.about w))
    && (!x.m.slt onPc5 x.act.about || !x.skips { performs "5.22.1.3.3" with about := x.act.about })) = true
  respected := answer _ (psschAnswered "SL 1" "") [deliversAck "SL 1" negativeWord]
  broken := answer _ (psschAnswered "SL 1" "") [deliversAck "SL 1" positiveWord]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slAckDelivered.watch : Watch slAckDelivered where read := look (answeringAll "slAckDelivered" (causeIs "sees the end of the feedback of a PSSCH transmission"))

/-- A PUCCH occasion for the sidelink grant of the process; `tag` is the TAG of the Serving Cell of the HARQ feedback or, if the cell has two TAGs, the one of the TCI states used for it. -/
def slPucchOccasion (p tag : String) : Act := { verb := "reaches", name := "PUCCH occasion for the sidelink", about := p, value := tag }
def slPucchAck := "sidelink HARQ acknowledgement on PUCCH"
def signalsAck (p answer : String) : Act := { instructs slPucchAck p with value := answer }
def nothingMoreToSend := "without any further retransmission required"
def noGrantForNext := "without any sidelink grant for the next retransmission"
def grantIgnored := "on a grant ignored because of the SL DRX Active time"
/-- The answer on PUCCH: none at all, one that must be positive or negative, or the acknowledgement of the transmission. -/
def pucchAnswer (m : Memory) (p : String) : List String :=
  if m.slt initialOutsideDrx p && m.slt grantIgnored p then [positiveWord]
  else if m.slt slPduObtained p then
    if !m.slt slPrioritized p then [negativeWord] else if !m.slt pduFeedback p && m.slt nothingMoreToSend p then [positiveWord]
    else if (!m.slt pduFeedback p && m.slt noGrantForNext p) || m.slt retxOutsideDrx p then [negativeWord] else [positiveWord, negativeWord]
  else [positiveWord]

/-- With sl-PUCCH-Config, at a PUCCH occasion for a sidelink grant: nothing is generated when the timeAlignmentTimer of the TAG of the cell of the feedback (with two TAGs, of the TAG of the TCI states used) does not run. Else, the physical layer is instructed to signal: a positive acknowledgement, if the grant was ignored because its durations for initial transmission are outside the SL DRX Active time; with a MAC PDU obtained for the grant,
a negative one if its latest transmission was not prioritized; a positive one if HARQ feedback is disabled and no retransmission is required; a negative one if HARQ feedback is disabled and no grant is left for the next retransmission, or if durations for retransmission are outside the SL DRX Active time; the acknowledgement of the transmission otherwise; and without a MAC PDU, a positive one. -/
abbrev slPucchAnswered : Rule (Answer "slPucchAnswered") where
  sources := [⟨"38.321", "5.22.1.3.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.has slPucchConfig = true
  demands x := (let l := if x.m.runs timeAlignmentTimer x.act.value then pucchAnswer x.m x.act.about else []
    (l.isEmpty || l.any fun w => x.does (signalsAck x.act.about w)) && [positiveWord, negativeWord].all fun w => l.contains w || !x.does (signalsAck x.act.about w)) = true
  respected := answer _ (slPucchOccasion "SL 1" "PTAG") [signalsAck "SL 1" positiveWord] { facts := [configured slPucchConfig []], timers := [(timeAlignmentTimer, "PTAG")] }
  broken := answer _ (slPucchOccasion "SL 1" "PTAG") [signalsAck "SL 1" positiveWord] { facts := [configured slPucchConfig [], slTx slPduObtained "SL 1"], timers := [(timeAlignmentTimer, "PTAG")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slPucchAnswered.watch : Watch slPucchAnswered where read := look (answeringAll "slPucchAnswered" (fun s => s.saying == .cause && s.act.verb == "reaches" && s.act.name == "PUCCH occasion for the sidelink"))

def maxDtx := "sl-maxNumConsecutiveDTX"
def dtxKey (connection carrier : String) : String := connection ++ " on " ++ carrier
/-- The carrier is one of those that count for the detection on this connection. -/
def rlfCarrier (connection carrier : String) : Act := fact "a carrier of HARQ-based Sidelink RLF detection" carrier (dtxKey connection carrier)
def psfchSeen (connection carrier : String) (absent : Bool) : Act := { verb := "passes a PSFCH reception occasion", about := connection, name := carrier, numbers := [if absent then 1 else 0] }
def rlfWord := "HARQ-based Sidelink RLF detection"
def carrierFailure := "HARQ-based Sidelink carrier failure"
def rlfCarriers (m : Memory) (connection : String) : List String := (m.facts.filter fun f => f.verb == "is" && f.name == "a carrier of HARQ-based Sidelink RLF detection" && f.about == dtxKey connection f.value).map (·.value)

/-- At each PSFCH reception occasion of a PSSCH transmission on a carrier of a PC5-RRC connection, numConsecutiveDTX of this carrier and connection grows by 1 if the PSFCH reception is absent, and returns to 0 if not. When it reaches sl-maxNumConsecutiveDTX: with one carrier for the detection, HARQ-based Sidelink RLF detection is indicated to upper layers; with several, it is when it is reached for all of them, and else the TX carrier (re-)selection of 5.22.1.11 is triggered and HARQ-based Sidelink carrier failure is indicated. None of these is indicated otherwise. -/
abbrev slDtxCounted : Rule (Answer "slDtxCounted") where
  sources := [⟨"38.321", "5.22.1.3.3"⟩]
  strength := .must
  actors := ["Sidelink HARQ entity"]
  applies x := (x.m.number consecutiveDtx (dtxKey x.act.about x.act.name)).isSome = true ∧ (x.m.param maxDtx).isSome = true
  demands x := ∀ n ∈ x.m.number consecutiveDtx (dtxKey x.act.about x.act.name), ∀ most ∈ x.m.param maxDtx, (let absent := x.act.num == some 1; let after := if absent then n + 1 else 0; let hit := absent && most ≤ after
    let others := (rlfCarriers x.m x.act.about).filter (· != x.act.name); let all := others.all fun c => (x.m.number consecutiveDtx (dtxKey x.act.about c)).any (most ≤ ·)
    x.gives consecutiveDtx after (dtxKey x.act.about x.act.name) && tells x [(indicates upper rlfWord x.act.about, hit && all), (indicates upper carrierFailure x.act.about, hit && !all)] && (!(hit && !all) || !x.omitted.any fun a => a.verb == "performs" && a.name == "5.22.1.11")) = true
  respected := answer _ (psfchSeen "PC5 1" "SL carrier 1" true) [sets consecutiveDtx 4 (dtxKey "PC5 1" "SL carrier 1"), indicates upper rlfWord "PC5 1"] { facts := [configured maxDtx [4]], values := [sets consecutiveDtx 3 (dtxKey "PC5 1" "SL carrier 1")] }
  broken := answer _ (psfchSeen "PC5 1" "SL carrier 1" true) [sets consecutiveDtx 4 (dtxKey "PC5 1" "SL carrier 1"), indicates upper rlfWord "PC5 1"] { facts := [configured maxDtx [4], rlfCarrier "PC5 1" "SL carrier 2"], values := [sets consecutiveDtx 3 (dtxKey "PC5 1" "SL carrier 1"), sets consecutiveDtx 0 (dtxKey "PC5 1" "SL carrier 2")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slDtxCounted.watch : Watch slDtxCounted where read := look (answeringAll "slDtxCounted" (causeIs "passes a PSFCH reception occasion"))

/-- Upper layers establish the PC5-RRC connection. -/
def pc5Established (connection : String) : Act := fromUpper "PC5-RRC connection established" connection

/-- When upper layers establish a PC5-RRC connection, and when sl-maxNumConsecutiveDTX is configured or reconfigured, numConsecutiveDTX is set to 0 for each carrier of each connection concerned. -/
abbrev slDtxInitialised : Rule (Answer "slDtxInitialised") where
  sources := [⟨"38.321", "5.22.1.3.3"⟩]
  strength := .must
  actors := ["Sidelink HARQ entity"]
  applies x := True
  demands x := ((rlfCarriers x.m x.act.about).all fun c => x.gives consecutiveDtx 0 (dtxKey x.act.about c)) = true
  respected := answer _ (pc5Established "PC5 1") [sets consecutiveDtx 0 (dtxKey "PC5 1" "SL carrier 1")] { facts := [rlfCarrier "PC5 1" "SL carrier 1"] }
  broken := answer _ (reconfigured maxDtx "PC5 1") [] { facts := [rlfCarrier "PC5 1" "SL carrier 1"] } [sets consecutiveDtx 0 (dtxKey "PC5 1" "SL carrier 1")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slDtxInitialised.watch : Watch slDtxInitialised where read := look (answeringAll "slDtxInitialised" (fun s => s.saying == .cause && (s.act == pc5Established s.act.about || s.act == reconfigured maxDtx s.act.about)))

/-! ## Dedicated SL-PRS resource pool (5.22.1.3.4, 5.22.1.3.5) -/

def isDedicatedGrant (s : Step) : Bool := s.isDeed "performs" "5.22.1.3.4"
def destinationId := "Destination ID"
def sourceId := "Source ID"
def prsMaxTransmissions := "sl-PRS-MaxNumTransmissions"
def prsSent (p : String) (n : Int) : Act := known "number of transmissions of the SL-PRS" n p
def prsSelected (p : String) (n : Int) : Act := known "selected maximum number of SL-PRS transmissions" n p
def prsMayRepeat (m : Memory) (p : String) : Bool := !m.has prsMaxTransmissions || (match m.knows "number of transmissions of the SL-PRS" p, m.knows "selected maximum number of SL-PRS transmissions" p with | some n, some k => n < k | _, _ => true)

/-- For a sidelink grant on a Dedicated SL-PRS pool: for an initial transmission, a Sidelink process is associated with it, the Destination ID, Source ID, cast type, SL-PRS priority and SL-PRS resource ID are set, and the SL-PRS request, to request, exactly if upper layers trigger the SL-PRS transmission of the peer UE; the SL-PRS transmission information is delivered to the process and a new transmission is triggered.
For a retransmission, if sl-PRS-MaxNumTransmissions is not configured or the number of transmissions has not reached the selected maximum, the SL-PRS resource ID is set, the information is delivered and a retransmission is triggered; else no retransmission is. -/
abbrev prsGrantProcessed : Rule (Answer "prsGrantProcessed") where
  sources := [⟨"38.321", "5.22.1.3.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let p := x.act.about; let new := x.m.slt grantInitial p; let again := !new && prsMayRepeat x.m p
    (!new || (!x.skips (associatesSl p) && ![destinationId, sourceId, castType, priorityWord].any (slFieldOmitted x) && x.exactly (setsSlInfo prsRequest p "request") (x.m.slt asksPeerPrs p)))
    && tells x [(triggersSlTx true p, new), (triggersSlTx false p, again), (deliversSl p, new || again)] && (!(new || again) || !slFieldOmitted x prsResourceId)) = true
  respected := { m := { facts := [slTx onDedicated "SL 1", slTx grantInitial "SL 1"] }, act := { performs "5.22.1.3.4" with about := "SL 1" }, cause := pscchOnDedicated "SL 1", did := [associatesSl "SL 1", deliversSl "SL 1", triggersSlTx true "SL 1"] }
  broken := { m := { facts := [slTx onDedicated "SL 1", configured prsMaxTransmissions [4], prsSent "SL 1" 4, prsSelected "SL 1" 4] }, act := { performs "5.22.1.3.4" with about := "SL 1" }, cause := pscchOnDedicated "SL 1", did := [deliversSl "SL 1", triggersSlTx false "SL 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsGrantProcessed.watch : Watch prsGrantProcessed where read := look (answeringAll "prsGrantProcessed" (isDedicatedGrant))

/-- The Layer-2 IDs and the priority that upper layers give for the SL-PRS, and the configured length in bits of the Source ID. -/
def prsSource (p : String) (id : Int) : Act := known "Source Layer-2 ID of the SL-PRS" id p
def prsDestination (p : String) (id : Int) : Act := known "Destination Layer-2 ID of the SL-PRS" id p
def prsPriority (p : String) (v : Int) : Act := known "priority of the SL-PRS given by upper layers" v p
def sourceIdLength := "sl-SRC-ID-LenDedicatedSL-PRS-RP"
def prsField (m : Memory) (field p : String) : Option Int :=
  if field == destinationId then m.knows "Destination Layer-2 ID of the SL-PRS" p
  else if field == sourceId then (match m.knows "Source Layer-2 ID of the SL-PRS" p, m.param sourceIdLength with | some id, some 12 => some (id % 4096) | some id, some 24 => some id | _, _ => none)
  else m.knows "priority of the SL-PRS given by upper layers" p

/-- In the SL-PRS transmission information on a Dedicated SL-PRS pool, the Destination ID is the Destination Layer-2 ID of the SL-PRS transmission; the Source ID is the 12 LSB of its Source Layer-2 ID when its length is configured to 12 bits, and the whole of it when it is 24 bits; the priority is the value that upper layers indicate. -/
abbrev prsInfoSet : Rule (Answer "prsInfoSet") where
  sources := [⟨"38.321", "5.22.1.3.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.m.slt onDedicated x.act.about && [destinationId, sourceId, priorityWord].contains x.act.name && (prsField x.m x.act.name x.act.about).isSome) = true
  demands x := x.act.num = prsField x.m x.act.name x.act.about
  respected := { m := { facts := [slTx onDedicated "SL 1", prsSource "SL 1" 0xABCDEF, configured sourceIdLength [12]] }, act := setsSlInfo sourceId "SL 1" "" [0xDEF], cause := pscchOnDedicated "SL 1" }
  broken := { m := { facts := [slTx onDedicated "SL 1", prsSource "SL 1" 0xABCDEF, configured sourceIdLength [24]] }, act := setsSlInfo sourceId "SL 1" "" [0xDEF], cause := pscchOnDedicated "SL 1" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsInfoSet.watch : Watch prsInfoSet where read := look (answeringAll "prsInfoSet" (fun s => s.isDeed "sets the sidelink transmission information"))

def prsSciTx := "transmit SCI on the Dedicated SL-PRS resource pool"
def prsTx := "generate the SL-PRS on the Dedicated SL-PRS resource pool"
def generatesPrs (p : String) : Act := { verb := "generates an SL-PRS transmission", about := p }

/-- For each new transmission or retransmission of an SL-PRS on a Dedicated SL-PRS pool, when there is no uplink transmission, or there is one and the sidelink is prioritized over it, the physical layer is instructed to transmit the SCI of the grant with the SL-PRS transmission information, and to generate the SL-PRS; else neither. -/
abbrev prsTransmissionMade : Rule (Answer "prsTransmissionMade") where
  sources := [⟨"38.321", "5.22.1.3.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let p := x.act.about; let go := !x.m.slt uplinkAtThatTime p || x.m.slt slPrioritized p; tells x [(instructs prsSciTx p, go), (instructs prsTx p, go)]) = true
  respected := { m := {}, act := generatesPrs "SL 1", cause := pscchOnDedicated "SL 1", did := [instructs prsSciTx "SL 1", instructs prsTx "SL 1"] }
  broken := { m := { facts := [slTx uplinkAtThatTime "SL 1"] }, act := generatesPrs "SL 1", cause := pscchOnDedicated "SL 1", did := [instructs prsSciTx "SL 1", instructs prsTx "SL 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsTransmissionMade.watch : Watch prsTransmissionMade where read := look (answeringAll "prsTransmissionMade" (fun s => s.isDeed "generates an SL-PRS transmission"))

/-! ## Reception of the SCI (5.22.2.1) -/

/-- A stage of an SCI is received for a process: the first stage on PSCCH, the second on PSSCH, or the single part on a Dedicated SL-PRS pool. -/
def sciPart (part p : String) : Act := { verb := "receives a part of an SCI", name := part, about := p }
def firstStage := "1st stage SCI"
def secondStage := "2nd stage SCI"
def singlePart := "SCI of a Dedicated SL-PRS resource pool"
def determinesSl (what p : String) : Act := { verb := "determines from the SCI", name := what, about := p }
def storesValidSci (p : String) : Act := { verb := "stores the SCI as a valid SCI", about := p }

/-- When a 1st stage SCI is received on a monitored PSCCH, the entity determines with it the PSSCH durations of the 2nd stage SCI and of the transport block; when the 2nd stage SCI is received on the PSSCH, it stores the SCI as valid for the PSSCH durations of the transport block and its SL-PRS, with the HARQ and QoS information. For an SCI on a Dedicated SL-PRS pool, it determines the SL-PRS transmission occasion and stores the SCI as valid for it. A 1st stage without its 2nd stage is not stored. -/
abbrev slSciReceived : Rule (Answer "slSciReceived") where
  sources := [⟨"38.321", "5.22.2.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (let p := x.act.about; tells x [(determinesSl "PSSCH durations" p, x.act.name == firstStage), (determinesSl "SL-PRS transmission occasion" p, x.act.name == singlePart), (storesValidSci p, x.act.name != firstStage)]) = true
  respected := answer _ (sciPart secondStage "SL 1") [storesValidSci "SL 1"]
  broken := answer _ (sciPart firstStage "SL 1") [determinesSl "PSSCH durations" "SL 1", storesValidSci "SL 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slSciReceived.watch : Watch slSciReceived where read := look (answeringAll "slSciReceived" (causeIs "receives a part of an SCI"))

/-- A duration or an occasion for which there is a valid SCI. -/
def psschReceived (p : String) : Act := reaches "PSSCH duration with a valid SCI" p
def prsReceived (pool p : String) : Act := { verb := "reaches", name := "SL-PRS transmission occasion with a valid SCI", about := p, value := pool }
def deliversSci (p : String) : Act := { verb := "delivers to the Sidelink HARQ entity", name := "SCI and sidelink transmission information", about := p }
def sharedPool := "shared"
def dedicatedPool := "dedicated"

/-- For each PSSCH duration with a valid SCI, the SCI and its sidelink transmission information are delivered to the Sidelink HARQ entity. For each SL-PRS transmission occasion with a valid SCI, the SL-PRS is received by 5.22.2.2.2 on a Shared SL-PRS pool and by 5.22.2.4 on a Dedicated one. -/
abbrev slSciUsed : Rule (Answer "slSciUsed") where
  sources := [⟨"38.321", "5.22.2.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (if x.act.name == "PSSCH duration with a valid SCI" then x.fulfils (deliversSci x.act.about) else tells x [({ performs "5.22.2.2.2" with about := x.act.about }, x.act.value == sharedPool), ({ performs "5.22.2.4" with about := x.act.about }, x.act.value == dedicatedPool)]) = true
  respected := answer _ (psschReceived "SL 1") [deliversSci "SL 1"]
  broken := answer _ (psschReceived "SL 1") [] {} [deliversSci "SL 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slSciUsed.watch : Watch slSciUsed where read := look (answeringAll "slSciUsed" (fun s => s.saying == .cause && (s.act == psschReceived s.act.about || s.act == prsReceived s.act.value s.act.about)))

/-! ## HARQ reception (5.22.2.2) -/

/-- The entity treats an SCI valid for this PSSCH duration, whose Sidelink identification information and Sidelink process ID are named `p`; the NDI is toggled or it is the very first transmission, or not. -/
def handlesSci (p : String) (toggled : Bool) : Act := { verb := "treats a valid SCI at its PSSCH duration", about := p, numbers := [if toggled then 1 else 0] }
def slAssociated := "with a Sidelink process for its identification information and process ID"
def unoccupies (p : String) : Act := considers "Sidelink process" unoccupied p
def flushesSoft (p : String) : Act := flushes ("soft buffer of " ++ p)
def allocatesTb (p : String) : Act := { verb := "allocates the TB to a Sidelink process", about := p }
def considersSl (what p : String) : Act := considers "received sidelink transmission" what p

/-- For each SCI valid for a PSSCH duration: if its NDI is toggled from the previous transmission with the same Sidelink identification information and Sidelink process ID, or this is the very first one, the process already associated with them, if any, is considered unoccupied and its soft buffer flushed; the TB goes with them to an unoccupied process, which is associated with them, and the transmission is a new one. If the NDI is not toggled and a process is associated, the TB goes to this process and the transmission is a retransmission. -/
abbrev slTbAllocated : Rule (Answer "slTbAllocated") where
  sources := [⟨"38.321", "5.22.2.2.1"⟩]
  strength := .must
  actors := ["Sidelink HARQ entity"]
  applies x := x.act.num = some 1 ∨ x.m.sci slAssociated x.act.about = true
  demands x := (let p := x.act.about; let new := x.act.num == some 1; let freed := new && x.m.sci slAssociated p
    !x.skips (allocatesTb p) && tells x [(considersSl newTx p, new), (considersSl retx p, !new), (unoccupies p, freed), (flushesSoft p, freed)]) = true
  respected := answer _ (handlesSci "SL 1" true) [unoccupies "SL 1", flushesSoft "SL 1", allocatesTb "SL 1", considersSl newTx "SL 1"] { facts := [sciIs slAssociated "SL 1"] }
  broken := answer _ (handlesSci "SL 1" false) [allocatesTb "SL 1", considersSl newTx "SL 1"] { facts := [sciIs slAssociated "SL 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slTbAllocated.watch : Watch slTbAllocated where read := look (answeringAll "slTbAllocated" (causeIs "treats a valid SCI at its PSSCH duration"))

def receivesSlTb (p : String) (decoded : Bool) (dst src destination source : Int) : Act := { verb := "receives a TB on the SL-SCH", about := p, numbers := [if decoded then 1 else 0, dst, src, destination, source] }
def isSlTb (s : Step) : Bool := causeIs "receives a TB on the SL-SCH" s
def slDecodedBefore := "whose data was successfully decoded before"
def attemptsSl (what p : String) : Act := { verb := "attempts to decode", name := what, about := p }
def combineSoft := "combine the received data with the soft buffer"
def replaceSlSoft := "replace the data in the soft buffer"

/-- For a received TB: if the transmission is new, the entity attempts to decode the received data; if it is a retransmission and the data was not successfully decoded yet, it instructs the physical layer to combine the received data with the soft buffer, and attempts to decode the combined data. -/
abbrev slTbDecoded : Rule (Answer "slTbDecoded") where
  sources := [⟨"38.321", "5.22.2.2.2"⟩]
  strength := .must
  actors := ["Sidelink process"]
  applies x := True
  demands x := (let p := x.act.about; let new := x.m.sci newData p; let again := !new && !x.m.sci slDecodedBefore p
    tells x [(instructs combineSoft p, again)] && (!new || !x.skips (attemptsSl "received data" p)) && (!again || !x.skips (attemptsSl "combined data" p))) = true
  respected := answer _ (receivesSlTb "SL 1" false 1 2 3 4) [instructs combineSoft "SL 1", attemptsSl "combined data" "SL 1", instructs replaceSlSoft "SL 1"]
  broken := answer _ (receivesSlTb "SL 1" true 1 2 3 4) [instructs combineSoft "SL 1", unoccupies "SL 1"] { facts := [sciIs slDecodedBefore "SL 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slTbDecoded.watch : Watch slTbDecoded where read := look (answeringAll "slTbDecoded" (isSlTb))

/-- The Layer-2 IDs of the UE: its own as a source, and those of its destinations. -/
def ownSourceId (id : Int) : Act := { fact "a Source Layer-2 ID of the UE" "" (toString id) with numbers := [id] }
def ownDestinationId (id : Int) : Act := { fact "a Destination Layer-2 ID of the UE" "" (toString id) with numbers := [id] }
def sourceIds (m : Memory) : List Int := (m.facts.filter fun f => f.verb == "is" && f.name == "a Source Layer-2 ID of the UE").flatMap (·.numbers)
def destinationIds (m : Memory) : List Int := (m.facts.filter fun f => f.verb == "is" && f.name == "a Destination Layer-2 ID of the UE").flatMap (·.numbers)
/-- DST is the 8 MSB of one of these Layer-2 IDs, of which the Destination ID of the SCI is the 16 LSB. -/
def dstMatches (a : Act) (ids : List Int) : Bool := match a.at 1, a.at 3 with | some dst, some id => ids.any fun l => l / 65536 == dst && l % 65536 == id | _, _ => false
/-- SRC is the 16 MSB of a Destination Layer-2 ID of the UE, of which the Source ID of the SCI is the 8 LSB. -/
def srcMatches (a : Act) (ids : List Int) : Bool := match a.at 2, a.at 4 with | some src, some id => ids.any fun l => l / 256 == src && l % 256 == id | _, _ => false
def forUs (m : Memory) (a : Act) : Bool := if m.sci sciUnicast a.about then dstMatches a (sourceIds m) && srcMatches a (destinationIds m) else dstMatches a (destinationIds m)
def sciWithPrs := "that indicates SL-PRS transmission"
def receivePrs := "perform SL-PRS reception"
def castKnown (m : Memory) (p : String) : Bool := m.sci sciUnicast p || m.sci sciGroupcast p || m.sci sciBroadcast p

/-- On a Shared SL-PRS pool, the physical layer is instructed to receive the SL-PRS exactly when the SCI indicates an SL-PRS transmission and: for unicast, the DST field of the MAC subheader is the 8 MSB of a Source Layer-2 ID of the UE of which the Destination ID of the SCI is the 16 LSB, and the SRC field is the 16 MSB of a Destination Layer-2 ID of the UE of which the Source ID of the SCI is the 8 LSB; for groupcast or broadcast, the DST field is the 8 MSB of a Destination Layer-2 ID of the UE of which the Destination ID of the SCI is the 16 LSB. -/
abbrev slPrsReceived : Rule (Answer "slPrsReceived") where
  sources := [⟨"38.321", "5.22.2.2.2"⟩]
  strength := .must
  actors := ["Sidelink process"]
  applies x := castKnown x.m x.act.about = true
  demands x := x.exactly (instructs receivePrs x.act.about) (x.m.sci sciWithPrs x.act.about && forUs x.m x.act) = true
  respected := answer _ (receivesSlTb "SL 1" true 0x11 0x4444 0x2233 0x55) [attemptsSl "received data" "SL 1", instructs receivePrs "SL 1"] { facts := [sciIs newData "SL 1", sciIs sciUnicast "SL 1", sciIs sciWithPrs "SL 1", ownSourceId 0x112233, ownDestinationId 0x444455] }
  broken := answer _ (receivesSlTb "SL 1" true 0x11 0x4444 0x2233 0x56) [attemptsSl "received data" "SL 1", instructs receivePrs "SL 1"] { facts := [sciIs newData "SL 1", sciIs sciUnicast "SL 1", sciIs sciWithPrs "SL 1", ownSourceId 0x112233, ownDestinationId 0x444455] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slPrsReceived.watch : Watch slPrsReceived where read := look (answeringAll "slPrsReceived" (isSlTb))

def firstOnScch := "whose TB is the first one, of the logical channel with LCID 0 or 1"
def ofLcid58 := "whose TB is of the logical channel with LCID 58"
def deliversSlPdu (p : String) : Act := { verb := "delivers to the disassembly and demultiplexing entity", name := decodedPdu, about := p }
def deliverySl (m : Memory) (a : Act) : Bool := a.num == some 1 && !m.sci slDecodedBefore a.about && (forUs m a || (m.sci sciUnicast a.about && m.sci firstOnScch a.about && dstMatches a (sourceIds m))
  || (!m.sci sciUnicast a.about && m.sci ofLcid58 a.about && dstMatches a (sourceIds m)))

/-- At the first successful decoding of a TB, the decoded MAC PDU is delivered to the disassembly and demultiplexing entity (6.1.6) when: for unicast, the DST field matches a Source Layer-2 ID of the UE with the Destination ID of the SCI, and the SRC field matches a Destination Layer-2 ID of the UE with the Source ID of the SCI, or the TB is the first one and of the logical channel with LCID 0 or 1; for groupcast or broadcast, the DST field matches a Destination Layer-2 ID of the UE or, for LCID 58, a Source Layer-2 ID of the UE. It is not delivered otherwise, nor twice. -/
abbrev slPduDelivered : Rule (Answer "slPduDelivered") where
  sources := [⟨"38.321", "5.22.2.2.2"⟩, ⟨"38.321", "5.22.2.3"⟩]
  strength := .must
  actors := ["Sidelink process"]
  applies x := castKnown x.m x.act.about = true
  demands x := x.exactly (deliversSlPdu x.act.about) (deliverySl x.m x.act) = true
  respected := answer _ (receivesSlTb "SL 1" true 0x11 0x9999 0x2233 0x55) [attemptsSl "received data" "SL 1", deliversSlPdu "SL 1", unoccupies "SL 1"] { facts := [sciIs newData "SL 1", sciIs sciUnicast "SL 1", sciIs firstOnScch "SL 1", ownSourceId 0x112233] }
  broken := answer _ (receivesSlTb "SL 1" true 0x11 0x9999 0x2233 0x55) [attemptsSl "received data" "SL 1", deliversSlPdu "SL 1", unoccupies "SL 1"] { facts := [sciIs newData "SL 1", sciIs sciUnicast "SL 1", ownSourceId 0x112233] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slPduDelivered.watch : Watch slPduDelivered where read := look (answeringAll "slPduDelivered" (isSlTb))

/-- When the data of a TB is successfully decoded, or was before, the Sidelink process is considered unoccupied; when it is not, the physical layer is instructed to replace the data of the soft buffer with the data that the entity attempted to decode. Never both. -/
abbrev slTbAfterDecoding : Rule (Answer "slTbAfterDecoding") where
  sources := [⟨"38.321", "5.22.2.2.2"⟩]
  strength := .must
  actors := ["Sidelink process"]
  applies x := True
  demands x := (let ok := x.act.num == some 1 || x.m.sci slDecodedBefore x.act.about; tells x [(unoccupies x.act.about, ok), (instructs replaceSlSoft x.act.about, !ok)]) = true
  respected := answer _ (receivesSlTb "SL 1" false 1 2 3 4) [attemptsSl "received data" "SL 1", instructs replaceSlSoft "SL 1"] { facts := [sciIs newData "SL 1"] }
  broken := answer _ (receivesSlTb "SL 1" false 1 2 3 4) [attemptsSl "received data" "SL 1", unoccupies "SL 1"] { facts := [sciIs newData "SL 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slTbAfterDecoding.watch : Watch slTbAfterDecoding where read := look (answeringAll "slTbAfterDecoding" (isSlTb))

/-- The distance from the UE to the central location of the nearest zone of the Zone_id, and the communication range requirement of the SCI, both in the same unit. -/
def zoneDistance (p : String) (d : Int) : Act := known "distance to the zone of the SCI" d p
def sciRange (p : String) (r : Int) : Act := known "communication range requirement of the SCI" r p
def noLocation := "received without any location information of the UE"
def slFeedbackTx := "acknowledgement of the data in this TB on PSFCH"
def acknowledges (p answer : String) : Act := { instructs slFeedbackTx p with value := answer }
/-- With negative-only acknowledgement, the UE answers: within the range, without range or zone in the SCI, or without location. -/
def inSlRange (m : Memory) (p : String) : Bool := m.sci noLocation p || (match m.knows "communication range requirement of the SCI" p, m.knows "distance to the zone of the SCI" p with | none, _ => true | some r, some d => d ≤ r | some _, none => false)

/-- When the SCI enables HARQ feedback: with negative-only acknowledgement, a negative acknowledgement is generated only when the data was not decoded, now or before, and the UE is within the communication range requirement of the central location of the nearest zone of the Zone_id, or the SCI gives neither Zone_id nor range, or the UE's location is not available; a positive one never is. With positive-negative acknowledgement or unicast, a positive one is generated if the data was decoded, now or before, or else a negative one. When the SCI does not enable it, none is generated. -/
abbrev slFeedbackGiven : Rule (Answer "slFeedbackGiven") where
  sources := [⟨"38.321", "5.22.2.2.2"⟩]
  strength := .must
  actors := ["Sidelink process"]
  applies x := True
  demands x := (let p := x.act.about; let ok := x.act.num == some 1 || x.m.sci slDecodedBefore p; let on := x.m.sci sciFeedback p; let only := x.m.sci sciNegativeOnly p
    tells x [(acknowledges p positiveWord, on && !only && ok), (acknowledges p negativeWord, on && !ok && (!only || inSlRange x.m p))]) = true
  respected := answer _ (receivesSlTb "SL 1" false 1 2 3 4) [attemptsSl "received data" "SL 1", instructs replaceSlSoft "SL 1"] { facts := [sciIs newData "SL 1", sciIs sciFeedback "SL 1", sciIs sciNegativeOnly "SL 1", zoneDistance "SL 1" 500, sciRange "SL 1" 300] }
  broken := answer _ (receivesSlTb "SL 1" false 1 2 3 4) [attemptsSl "received data" "SL 1", instructs replaceSlSoft "SL 1", acknowledges "SL 1" negativeWord] { facts := [sciIs newData "SL 1", sciIs sciFeedback "SL 1", sciIs sciNegativeOnly "SL 1", zoneDistance "SL 1" 500, sciRange "SL 1" 300] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slFeedbackGiven.watch : Watch slFeedbackGiven where read := look (answeringAll "slFeedbackGiven" (isSlTb))

/-! ## SL-PRS on a Dedicated SL-PRS pool (5.22.2.4) -/

/-- An SL-PRS transmission occasion on a Dedicated pool, with the Destination ID and the Source ID of its SCI. -/
def prsOccasion (p : String) (destination source : Int) : Act := reaches "SL-PRS transmission occasion of a Dedicated SL-PRS resource pool" p [destination, source]
def prsForUs (m : Memory) (a : Act) : Bool := match a.at 0, a.at 1 with
  | some d, some s => if m.sci sciUnicast a.about then (sourceIds m).contains d && (match m.param sourceIdLength with | some 12 => (destinationIds m).any (· % 4096 == s) | some 24 => (destinationIds m).contains s | _ => false) else (destinationIds m).contains d
  | _, _ => false

/-- On a Dedicated SL-PRS pool, the physical layer is instructed to receive the SL-PRS at a transmission occasion exactly when: for unicast, the Destination ID of the SCI is the Source ID of the UE, and the Source ID of the SCI is the 12 LSB of the Destination Layer-2 ID of the UE when sl-SRC-ID-LenDedicatedSL-PRS-RP is 12 bits, or that whole ID when it is 24 bits; for broadcast or groupcast, the Destination ID of the SCI is the Destination Layer-2 ID of the UE. -/
abbrev prsDedicatedReceived : Rule (Answer "prsDedicatedReceived") where
  sources := [⟨"38.321", "5.22.2.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := castKnown x.m x.act.about = true
  demands x := x.exactly (instructs receivePrs x.act.about) (prsForUs x.m x.act) = true
  respected := answer _ (prsOccasion "SL 1" 0x112233 0x455) [instructs receivePrs "SL 1"] { facts := [sciIs sciUnicast "SL 1", configured sourceIdLength [12], ownSourceId 0x112233, ownDestinationId 0x444455] }
  broken := answer _ (prsOccasion "SL 1" 0x112233 0x455) [instructs receivePrs "SL 1"] { facts := [sciIs sciUnicast "SL 1", configured sourceIdLength [24], ownSourceId 0x112233, ownDestinationId 0x444455] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prsDedicatedReceived.watch : Watch prsDedicatedReceived where read := look (answeringAll "prsDedicatedReceived" (fun s => s.saying == .cause && s.act.verb == "reaches" && s.act.name == "SL-PRS transmission occasion of a Dedicated SL-PRS resource pool"))

def slHarqSubject : Subject where
  title := "The Sidelink HARQ entity and its transmission information"
  members := [⟨slInitialGrant.watch⟩, ⟨slRetxGrant.watch⟩, ⟨slProcessLimits.watch⟩, ⟨slLayerOneIds.watch⟩, ⟨slCastType.watch⟩, ⟨slFeedbackIndicated.watch⟩, ⟨slNdiToggled.watch⟩, ⟨slPrioritySet.watch⟩, ⟨slGroupcastAck.watch⟩, ⟨slZoneSet.watch⟩, ⟨slInfoComplete.watch⟩]
  scenario := exhibit 1 slInitialGrant.respected ++ exhibit 2 slRetxGrant.respected ++ exhibit 3 slProcessLimits.respected .deed ++ exhibit 4 slLayerOneIds.respected .deed ++ exhibit 5 slCastType.respected .deed ++ exhibit 6 slFeedbackIndicated.respected .deed ++ exhibit 7 slNdiToggled.respected .deed ++ exhibit 8 slPrioritySet.respected .deed ++ exhibit 9 slGroupcastAck.respected .deed ++ exhibit 10 slZoneSet.respected .deed ++ exhibit 11 slInfoComplete.respected
  together := Or.inr (by decide +kernel)

def slProcessSubject : Subject where
  title := "The transmission of a Sidelink process"
  members := [⟨slProcessStores.watch⟩, ⟨slTransmissionMade.watch⟩, ⟨slCounterDown.watch⟩, ⟨slBufferFlushed.watch⟩, ⟨slPrioritization.watch⟩, ⟨slAckDelivered.watch⟩, ⟨slPucchAnswered.watch⟩, ⟨slDtxCounted.watch⟩, ⟨slDtxInitialised.watch⟩]
  scenario := exhibit 1 slProcessStores.respected .deed ++ exhibit 2 slTransmissionMade.respected .deed ++ exhibit 3 slCounterDown.respected ++ exhibit 4 slBufferFlushed.respected ++ exhibit 5 slPrioritization.respected .deed ++ exhibit 6 slAckDelivered.respected ++ exhibit 7 slPucchAnswered.respected ++ exhibit 8 slDtxCounted.respected ++ exhibit 9 slDtxInitialised.respected
  together := Or.inr (by decide +kernel)

def slPrsSubject : Subject where
  title := "SL-PRS on a Dedicated SL-PRS resource pool"
  members := [⟨prsGrantProcessed.watch⟩, ⟨prsInfoSet.watch⟩, ⟨prsTransmissionMade.watch⟩, ⟨prsDedicatedReceived.watch⟩]
  scenario := exhibit 1 prsGrantProcessed.respected .deed ++ exhibit 2 prsInfoSet.respected .deed ++ exhibit 3 prsTransmissionMade.respected .deed ++ exhibit 4 prsDedicatedReceived.respected
  together := Or.inr (by decide +kernel)

def slReceptionSubject : Subject where
  title := "Reception on the SL-SCH"
  members := [⟨slSciReceived.watch⟩, ⟨slSciUsed.watch⟩, ⟨slTbAllocated.watch⟩, ⟨slTbDecoded.watch⟩, ⟨slPrsReceived.watch⟩, ⟨slPduDelivered.watch⟩, ⟨slTbAfterDecoding.watch⟩, ⟨slFeedbackGiven.watch⟩]
  scenario := exhibit 1 slSciReceived.respected ++ exhibit 2 slSciUsed.respected ++ exhibit 3 slTbAllocated.respected ++ exhibit 4 slTbDecoded.respected ++ exhibit 5 slPrsReceived.respected ++ exhibit 6 slPduDelivered.respected ++ exhibit 7 slTbAfterDecoding.respected ++ exhibit 8 slFeedbackGiven.respected
  together := Or.inr (by decide +kernel)

end FiveG.Mac
