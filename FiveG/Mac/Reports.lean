import FiveG.Mac.Request

/-! Reports carried in MAC CEs on the UL-SCH: Buffer Status Reporting (38.321 5.4.5), Pre-emptive Buffer Status Reporting (5.4.7), Timing Advance Reporting (5.4.8) and Delay Status Reporting (5.4.9).

Each report is triggered by the deed `triggers`, and the course states it pending (`pendingFact`) until the deed `cancels`: `triggers "Regular BSR"` about the logical channel, `"Periodic BSR"`, `"Padding BSR"`, `"Pre-emptive BSR"`, `"Timing Advance report"`, `"DSR"` about the logical channel.
A logical channel belongs to an LCG when `logicalChannelGroup` is configured about it, with the LCG ID. The data available is `dataOf`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Words -/

def regularBsr := "Regular BSR"
def periodicBsrWord := "Periodic BSR"
def paddingBsrWord := "Padding BSR"
def preemptiveWord := "Pre-emptive BSR"
def retxBsrTimer := "retxBSR-Timer"
def periodicBsrTimer := "periodicBSR-Timer"
def srDelayTimer := "logicalChannelSR-DelayTimer"
def triggersReport (kind : String) (about : String := "") : Act := { verb := "triggers", name := kind, about }
def cancelsReport (kind : String) (about : String := "") : Act := { verb := "cancels", name := kind, about }
def sdtOngoing := fact "in an ongoing SDT procedure"
/-- The BSR formats, as the value of the BSR MAC CE included in the MAC PDU. -/
def shortBsr := "Short BSR"
def longBsr := "Long BSR"
def refinedLongBsr := "Refined Long BSR"
def shortTruncated := "Short Truncated BSR"
def longTruncated := "Long Truncated BSR"
def extShortBsr := "Extended Short BSR"
def extLongBsr := "Extended Long BSR"
def extShortTruncated := "Extended Short Truncated BSR"
def extLongTruncated := "Extended Long Truncated BSR"
/-- The sizes in bits, with the subheader, as the writer knows them for this MAC PDU: `sizeOf shortBsr`, `sizeOf longBsr`... and `sizeOf zeroExtLongTruncated` the Extended Long Truncated BSR with zero Buffer Size field. -/
def sizeOf (format : String) (bits : Int) : Act := known ("size with subheader of the " ++ format) bits
def zeroExtLongTruncated := "Extended Long Truncated BSR with zero Buffer Size field"
def paddingBits (bits : Int) : Act := known "padding bits" bits
/-- The amount of UL data available in the LCG, when the MAC PDU with the BSR is built, is within the buffer sizes of Table 6.1.3.1-3, or greater than its largest. -/
def withinRefined (g : Int) : Act := fact "data within the buffer sizes of Table 6.1.3.1-3" "" (toString g)
def aboveRefined (g : Int) : Act := fact "data above the largest buffer size of Table 6.1.3.1-3" "" (toString g)

/-- The LCG of a logical channel. -/
def lcgOf (m : Memory) (lc : String) : Option Int := m.param "logicalChannelGroup" lc
def lcsOf (m : Memory) : List String := (m.facts.filter fun f => f.verb == "is configured with" && f.name == "priority").map (·.about)
def hasData (m : Memory) (lc : String) : Bool := ((m.knows "data available for transmission" lc).getD 0) > 0
def prioOf (m : Memory) (lc : String) : Int := (m.param "priority" lc).getD 0
/-- `g` put in its place in an increasing list. -/
def insertSorted (g : Int) : List Int → List Int
  | [] => [g]
  | h :: t => if g ≤ h then g :: h :: t else h :: insertSorted g t
/-- The LCGs with data available, in increasing order of LCG ID. -/
def lcgsWithData (m : Memory) : List Int :=
  let gs := (lcsOf m).filterMap fun lc => if hasData m lc then lcgOf m lc else none
  gs.foldl (fun acc g => if acc.contains g then acc else insertSorted g acc) []
def iabExt (m : Memory) : Bool := m.has "logicalChannelGroupIAB-Ext"
def refinedCase (m : Memory) : Bool := (lcgsWithData m).any fun g => m.has "additionalBS-TableAllowed" (toString g) && m.is (withinRefined g)
/-- The highest priority (smallest value) of the logical channels of an LCG, with or without data, and of those with data. -/
def lcgPrio (m : Memory) (g : Int) (withData : Bool) : Int :=
  ((lcsOf m).filter fun lc => lcgOf m lc == some g && (!withData || hasData m lc)).foldl (fun b lc => min b (prioOf m lc)) 1000000
/-- The LCG of the highest priority logical channel with data. -/
def topLcg (m : Memory) : Option Int :=
  (lcgsWithData m).foldl (fun b g => match b with | none => some g | some h => if lcgPrio m g true < lcgPrio m h true then some g else some h) none
/-- The order of a Long Truncated BSR: decreasing priority of the highest priority logical channel of each LCG, with or without data; at equal priority, increasing LCG ID. -/
def truncatedBefore (m : Memory) (g h : Int) : Bool := lcgPrio m g false < lcgPrio m h false || (lcgPrio m g false == lcgPrio m h false && g ≤ h)

/-- The BSR MAC CE included in the MAC PDU: kind (`regularBsr`, `periodicBsrWord`; a padding BSR is `paddingBsr`), format, and the LCG IDs reported, in order. -/
def includesBsr (kind format : String) (lcgs : List Int := []) : Act := { verb := "includes in the MAC PDU", name := bsrCe, about := kind, value := format, numbers := lcgs }
def includesPaddingBsr (format : String) (lcgs : List Int := []) : Act := { verb := "includes in the MAC PDU", name := paddingBsr, value := format, numbers := lcgs }

/-! ## Triggering a BSR -/

/-- UL data of a logical channel becomes available to the MAC entity; the retxBSR-Timer or periodicBSR-Timer expires; UL resources are allocated with padding bits (`paddingBits` known). -/
def dataArrives (lc : String) : Act := { verb := "has UL data become available", about := lc }
def resourcesAllocated : Act := { verb := "has UL resources allocated" }
def isBsrEvent (s : Step) : Bool := s.saying == .cause && (s.act.verb == "has UL data become available" || s.act.verb == "has UL resources allocated" || (s.act.verb == "expires" && (s.act.name == retxBsrTimer || s.act.name == periodicBsrTimer)))
def readBsrEvent := look (reacting .bsrEvent isBsrEvent)

/-- The BSRs that the event triggers, for an activated cell group: a Regular BSR for a logical channel of an LCG whose UL data becomes available, when it has a higher priority than every logical channel of an LCG with data, or when no logical channel of an LCG has data;
a Padding BSR when the padding bits are at least the size of the Buffer Status Report MAC CE plus its subheader (the smallest one, Short BSR, or Extended Short BSR with logicalChannelGroupIAB-Ext); at retxBSR-Timer expiry, a Regular BSR when a logical channel of an LCG has data, for the highest priority one with data; at periodicBSR-Timer expiry, a Periodic BSR. -/
def bsrTriggered (x : Reaction .bsrEvent) : List Act :=
  let m := x.m; let a := x.act
  let inLcg := (lcsOf m).filter fun lc => (lcgOf m lc).isSome
  if m.is groupDeactivated then []
  else if a.verb == "has UL data become available" then
    if (lcgOf m a.about).isSome && ((inLcg.all fun lc => lc == a.about || !hasData m lc || prioOf m a.about < prioOf m lc)) then [triggersReport regularBsr a.about] else []
  else if a.verb == "has UL resources allocated" then
    match m.knows "padding bits", m.knows ("size with subheader of the " ++ (if iabExt m then extShortBsr else shortBsr)) with
    | some b, some s => if b ≥ s then [triggersReport paddingBsrWord] else []
    | _, _ => []
  else if a.name == retxBsrTimer then
    let withData := inLcg.filter (hasData m)
    match withData.foldl (fun b lc => match b with | none => some lc | some l => if prioOf m lc < prioOf m l then some lc else some l) none with
    | some lc => [triggersReport regularBsr lc]
    | none => []
  else [triggersReport periodicBsrWord]

/-- A BSR is triggered, for an activated cell group, exactly at these events: UL data of a logical channel of an LCG becomes available while it has a higher priority than any logical channel of an LCG with data, or no logical channel of an LCG has data (Regular BSR, for that logical channel);
UL resources are allocated with padding bits at least the size of the Buffer Status Report MAC CE plus its subheader (Padding BSR); retxBSR-Timer expires while a logical channel of an LCG has data (Regular BSR, the logical channel that triggers it being the highest priority one with data); periodicBSR-Timer expires (Periodic BSR). -/
abbrev bsrTrigger : Rule (Reaction .bsrEvent) where
  sources := [⟨"38.321", "5.4.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.verb ≠ ""
  demands x := x.meets (bsrTriggered x) = true ∧ ([regularBsr, paddingBsrWord, periodicBsrWord].all fun k => x.did.all fun a => !(a.verb == "triggers" && a.name == k) || (bsrTriggered x).any fun b => b.like a) = true
  respected := { m := { facts := [configured priorityWord [1] "LCH1", configured "logicalChannelGroup" [0] "LCH1"] }, act := dataArrives "LCH1", cause := dataArrives "LCH1", did := [triggersReport regularBsr "LCH1"] }
  broken := { m := { facts := [configured priorityWord [1] "LCH1", configured "logicalChannelGroup" [0] "LCH1"] }, act := dataArrives "LCH1", cause := dataArrives "LCH1", omitted := [triggersReport regularBsr "LCH1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bsrTrigger.watch : Watch bsrTrigger where read := readBsrEvent

/-! ## Regular BSR: logicalChannelSR-DelayTimer and Scheduling Request -/

def isRegular (s : Step) : Bool := (s.saying == .deed && s.act.verb == "triggers" && s.act.name == regularBsr) || (s.saying == .cause && s.act.verb == "expires" && s.act.name == srDelayTimer)
def readRegular := look (reacting .regularBsr isRegular)

/-- For a Regular BSR triggered for a logical channel with logicalChannelSR-DelayTimerApplied true: outside an SDT procedure, logicalChannelSR-DelayTimer starts or restarts; during one, it starts or restarts with the value of sdt-LogicalChannelSR-DelayTimer when that is configured.
For any other logical channel the timer stops if it runs. -/
abbrev srDelay : Rule (Reaction .regularBsr) where
  sources := [⟨"38.321", "5.4.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.verb = "triggers"
  demands x :=
    let lc := x.act.about
    (if x.m.param "logicalChannelSR-DelayTimerApplied" lc == some 1 then
      (if !x.m.is sdtOngoing then x.fulfils (starts srDelayTimer) else !x.m.has "sdt-LogicalChannelSR-DelayTimer" || x.fulfils (starts srDelayTimer "" "sdt-LogicalChannelSR-DelayTimer"))
    else !x.m.runs srDelayTimer || x.fulfils (stops srDelayTimer)) = true
  respected := { m := { facts := [configured "logicalChannelSR-DelayTimerApplied" [1] "LCH1"] }, act := triggersReport regularBsr "LCH1", cause := dataArrives "LCH1", did := [starts srDelayTimer] }
  broken := { m := { facts := [configured "logicalChannelSR-DelayTimerApplied" [1] "LCH1"] }, act := triggersReport regularBsr "LCH1", cause := dataArrives "LCH1", omitted := [starts srDelayTimer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srDelay.watch : Watch srDelay where read := readRegular

/-- Whether the logicalChannelSR-DelayTimer runs once the deeds of the reaction are done. -/
def delayRuns {k : On} (x : Reaction k) : Bool := x.does (starts srDelayTimer) || (x.m.runs srDelayTimer && !x.does (stops srDelayTimer) && x.act.name != srDelayTimer)
/-- No UL-SCH resource is available for a new transmission; the available ones do not meet the mapping restrictions of the logical channel. -/
def noUlSch := fact "no UL-SCH resource available for a new transmission"
def unmappedFor (lc : String) : Act := fact "UL-SCH resources available do not meet the mapping restrictions of" "" lc
def bsrSrCase (m : Memory) (lc : String) : Bool :=
  m.is noUlSch || (m.facts.any (fun f => f.verb == "is configured with" && f.name == "configured uplink grant") && m.param "logicalChannelSR-Mask" lc == some 0) || m.is (unmappedFor lc)
def Reaction.triggersSrFor {k : On} (x : Reaction k) (source : String) : Bool := x.did.any fun a => a.verb == "triggers" && a.name == srWord && a.about == source

/-- While a Regular BSR is triggered and not cancelled and logicalChannelSR-DelayTimer does not run, a Scheduling Request is triggered for it exactly when no UL-SCH resource is available for a new transmission, or the entity has configured uplink grants and logicalChannelSR-Mask of its logical channel is false, or the available resources do not meet the mapping restrictions of its logical channel. -/
abbrev bsrSr : Rule (Reaction .regularBsr) where
  sources := [⟨"38.321", "5.4.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := delayRuns x = false ∧ (x.act.verb = "triggers" ∨ aboutsOf x.m ("pending " ++ regularBsr) ≠ [])
  demands x := ((if x.act.verb == "triggers" then [x.act.about] else aboutsOf x.m ("pending " ++ regularBsr)).all fun lc =>
    if bsrSrCase x.m lc then x.triggersSrFor (srFor "BSR" lc) || !x.skips (triggersSr "BSR" lc "") else !x.triggersSrFor (srFor "BSR" lc)) = true
  respected := { m := { facts := [noUlSch] }, act := triggersReport regularBsr "LCH1", cause := dataArrives "LCH1", did := [triggersSr "BSR" "LCH1" "SR0"] }
  broken := { m := {}, act := triggersReport regularBsr "LCH1", cause := dataArrives "LCH1", did := [triggersSr "BSR" "LCH1" "SR0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bsrSr.watch : Watch bsrSr where read := readRegular

/-! ## The BSR in a new transmission -/

/-- The flags of reports for a new transmission: the UL-SCH resources can accommodate, as a result of logical channel prioritization, the BSR MAC CE, the (Extended) Pre-emptive BSR MAC CE, the Timing Advance Report MAC CE, the Multiple Entry DSR MAC CE, the Single Entry DSR MAC CE, each with its subheader;
`allDsrSdus` the MAC PDU includes all PDCP SDUs associated with all the pending DSRs. They are written as facts of the memory for the transmission. -/
def fits (ce : String) : Act := fact "UL-SCH resources can accommodate" "" ce
def allDsrSdus := fact "MAC PDU includes all PDCP SDUs of all pending DSRs"

def pendingOf {k : On} (x : Reaction k) (kind : String) : Bool := (x.m.facts.any fun f => f.verb == "is" && f.name == "pending " ++ kind) || x.did.any fun a => a.verb == "triggers" && a.name == kind
def bsrItems (x : Reaction .newTransmission) : List Act := x.items.filter fun a => a.name == bsrCe || a.name == paddingBsr
def truncatedFormat (f : String) : Bool := [shortTruncated, longTruncated, extShortTruncated, extLongTruncated].contains f

/-- The format of a Regular or Periodic BSR, and the LCGs it reports: without logicalChannelGroupIAB-Ext, Refined Long BSR of all LCGs with data when an LCG configured with additionalBS-TableAllowed has its data within Table 6.1.3.1-3; else Long BSR of all LCGs with data when more than one has data;
else Long BSR when the one LCG with data is configured with additionalBS-TableAllowed and has more data than the largest buffer size of the table; else Short BSR. With it, Long BSR of all LCGs with data when more than one has data and the largest configured LCG ID is 7 or lower, Extended Long BSR of all of them when it is larger; else Extended Short BSR. -/
def regularFormat (m : Memory) : String × Option (List Int) :=
  let gs := lcgsWithData m
  if !iabExt m then
    if refinedCase m then (refinedLongBsr, some gs)
    else if gs.length > 1 then (longBsr, some gs)
    else if (gs.any fun g => m.has "additionalBS-TableAllowed" (toString g) && m.is (aboveRefined g)) then (longBsr, none)
    else (shortBsr, none)
  else if gs.length > 1 then
    (if ((m.facts.filter fun f => f.verb == "is configured with" && f.name == "logicalChannelGroup").all fun f => f.numbers.all (· ≤ 7)) then (longBsr, some gs) else (extLongBsr, some gs))
  else (extShortBsr, none)

/-- For a Regular or Periodic BSR, the MAC entity reports, without logicalChannelGroupIAB-Ext configured: Refined Long BSR for all LCGs with data when, for at least one LCG configured with additionalBS-TableAllowed, the UL data available when the MAC PDU is built is within the buffer sizes of Table 6.1.3.1-3;
otherwise Long BSR for all LCGs with data when more than one LCG has data, Long BSR when the one LCG with data is configured with additionalBS-TableAllowed and has more data than the largest buffer size of that table, Short BSR in every other case.
With logicalChannelGroupIAB-Ext configured: when more than one LCG has data, Long BSR for all of them if the largest configured LCG ID is 7 or lower, else Extended Long BSR for all of them; otherwise Extended Short BSR. -/
abbrev regularBsrFormat : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.items.any fun a => a.name == bsrCe) = true
  demands x := (x.items.all fun a => a.name != bsrCe || (a.value == (regularFormat x.m).1 && (regularFormat x.m).2.all (· == a.numbers))) = true
  respected := { m := { facts := [configured priorityWord [1] "LCH1", configured "logicalChannelGroup" [0] "LCH1", dataOf "LCH1" 30, configured priorityWord [2] "LCH2", configured "logicalChannelGroup" [1] "LCH2", dataOf "LCH2" 30] },
                 act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [selectsLc "LCH1", selectsLc "LCH2", includesBsr regularBsr longBsr [0, 1]] }
  broken := { m := { facts := [configured priorityWord [1] "LCH1", configured "logicalChannelGroup" [0] "LCH1", dataOf "LCH1" 30, configured priorityWord [2] "LCH2", configured "logicalChannelGroup" [1] "LCH2", dataOf "LCH2" 30] },
              act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [selectsLc "LCH1", selectsLc "LCH2", includesBsr regularBsr shortBsr [0]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def regularBsrFormat.watch : Watch regularBsrFormat where read := readTx

/-- What a Padding BSR may be: its format, the LCGs it reports when that is fixed, and whether the LCGs must follow the truncated order; `none` when the padding bits leave no room for one. -/
def paddingFormat (m : Memory) : Option (String × Option (List Int) × Bool) :=
  let gs := lcgsWithData m; let b := (m.knows "padding bits").getD 0
  let size (f : String) := (m.knows ("size with subheader of the " ++ f)).getD 1000000
  let top := (topLcg m).toList
  if !iabExt m then
    if size shortBsr ≤ b && b < size longBsr then
      (if gs.length > 1 then (if b == size shortBsr then some (shortTruncated, some top, false) else some (longTruncated, none, true)) else some (shortBsr, none, false))
    else if refinedCase m && b ≥ size refinedLongBsr then some (refinedLongBsr, some gs, false)
    else if b ≥ size longBsr then some (longBsr, some gs, false)
    else none
  else if size extShortBsr ≤ b && b < size extLongBsr then
    (if gs.length > 1 then (if b < size zeroExtLongTruncated then some (extShortTruncated, some top, false) else some (extLongTruncated, none, true)) else some (extShortBsr, none, false))
  else if b ≥ size extLongBsr then some (extLongBsr, some gs, false)
  else none

/-- For a Padding BSR without logicalChannelGroupIAB-Ext: with padding bits from the size of the Short BSR plus subheader up to below that of the Long BSR, when more than one LCG has data, Short Truncated BSR of the LCG with the highest priority logical channel with data if the bits equal the Short BSR size,
else Long Truncated BSR of LCGs with data in decreasing order of their highest priority logical channel (with or without data), equal priorities in increasing LCG ID; with one LCG or none with data, Short BSR. Else Refined Long BSR of all LCGs with data when an LCG configured with additionalBS-TableAllowed has its data within Table 6.1.3.1-3 and the bits reach the Refined Long BSR size; else Long BSR of all of them when they reach the Long BSR size.
With logicalChannelGroupIAB-Ext: from the Extended Short BSR size up to below the Extended Long BSR size, with more than one LCG with data, Extended Short Truncated BSR of the LCG of the highest priority logical channel with data when the bits are below the size of an Extended Long Truncated BSR with zero Buffer Size field, else Extended Long Truncated BSR in the same order; otherwise Extended Short BSR; and Extended Long BSR of all LCGs with data when they reach its size. -/
abbrev paddingBsrFormat : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.items.any fun a => a.name == paddingBsr) = true
  demands x := (x.items.all fun a => a.name != paddingBsr || match paddingFormat x.m with
    | some (f, l, ord) => a.value == f && l.all (· == a.numbers) && (!ord || (ordered (truncatedBefore x.m) a.numbers && a.numbers.all (lcgsWithData x.m).contains))
    | none => false) = true
  respected := { m := { facts := [configured priorityWord [1] "LCH1", configured "logicalChannelGroup" [0] "LCH1", dataOf "LCH1" 30, configured priorityWord [2] "LCH2", configured "logicalChannelGroup" [1] "LCH2", dataOf "LCH2" 30,
                                  paddingBits 24, sizeOf shortBsr 16, sizeOf longBsr 40] },
                 act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [selectsLc "LCH1", selectsLc "LCH2", serves "LCH1" 30 2, serves "LCH2" 30 2, includesPaddingBsr longTruncated [0]] }
  broken := { m := { facts := [configured priorityWord [1] "LCH1", configured "logicalChannelGroup" [0] "LCH1", dataOf "LCH1" 30, configured priorityWord [2] "LCH2", configured "logicalChannelGroup" [1] "LCH2", dataOf "LCH2" 30,
                                paddingBits 24, sizeOf shortBsr 16, sizeOf longBsr 40] },
              act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [selectsLc "LCH1", selectsLc "LCH2", serves "LCH1" 30 2, serves "LCH2" 30 2, includesPaddingBsr longTruncated [1, 0]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def paddingBsrFormat.watch : Watch paddingBsrFormat where read := readTx

/-- While a BSR is triggered and not cancelled and logical channel prioritization leaves room in the UL-SCH resources of the new transmission for the BSR MAC CE with its subheader, the Multiplexing and Assembly procedure generates the BSR MAC CE as clause 6.1.3.1 defines it,
periodicBSR-Timer starts or restarts unless every generated BSR is a (Extended) Long or Short Truncated BSR, and retxBSR-Timer starts or restarts. -/
abbrev bsrGeneration : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (pendingOf x regularBsr || pendingOf x periodicBsrWord || pendingOf x paddingBsrWord) = true ∧ x.m.is (fits bsrCe) = true
  demands x := (bsrItems x ≠ []) ∧ x.fulfils (performs "6.1.3.1") = true ∧ x.fulfils (starts retxBsrTimer) = true
    ∧ ((bsrItems x).all (fun a => truncatedFormat a.value) || x.fulfils (starts periodicBsrTimer)) = true
  respected := { m := { facts := [pendingFact regularBsr "LCH1", fits bsrCe] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 did := [includesBsr regularBsr shortBsr, starts periodicBsrTimer, starts retxBsrTimer] }
  broken := { m := { facts := [pendingFact regularBsr "LCH1", fits bsrCe] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
              did := [includesBsr regularBsr shortBsr, starts retxBsrTimer], omitted := [starts periodicBsrTimer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bsrGeneration.watch : Watch bsrGeneration where read := readTx

/-- A MAC PDU contains at most one BSR MAC CE, and while a Regular or Periodic BSR is triggered the BSR it contains is not the padding BSR. -/
abbrev oneBsr : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := bsrItems x ≠ []
  demands x := (bsrItems x).length ≤ 1 ∧ (!(pendingOf x regularBsr || pendingOf x periodicBsrWord) || (bsrItems x).all (·.name != paddingBsr)) = true
  respected := { m := { facts := [pendingFact regularBsr "LCH1"] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 did := [includesBsr regularBsr shortBsr] }
  broken := { m := { facts := [pendingFact regularBsr "LCH1"] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
              did := [includesPaddingBsr shortBsr] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneBsr.watch : Watch oneBsr where read := readTx

/-- On reception of a grant for transmission of new data on any UL-SCH, retxBSR-Timer is restarted. -/
abbrev retxBsrRestart : Rule (Reaction .ulGrant) where
  sources := [⟨"38.321", "5.4.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.ulFlag newData = true
  demands x := x.fulfils (starts retxBsrTimer) = true
  respected := { m := {}, act := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData], cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData], did := [starts retxBsrTimer] }
  broken := { m := {}, act := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData], cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData], omitted := [starts retxBsrTimer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retxBsrRestart.watch : Watch retxBsrRestart where read := readUl

/-! ## Cancelling BSRs -/

/-- The pending BSRs, as kind and logical channel. -/
def pendingBsrs (m : Memory) : List (String × String) :=
  [regularBsr, periodicBsrWord, paddingBsrWord].flatMap fun k => (aboutsOf m ("pending " ++ k)).map fun lc => (k, lc)
def bsrBefore (m : Memory) (k lc : String) : Bool := !m.is (afterAssembly (srFor k lc))
def fullBsrSent (pdu : Act) : Bool := [longBsr, refinedLongBsr, extLongBsr, shortBsr, extShortBsr].any fun f => carries pdu (bsrItem f)

/-- When a MAC PDU is transmitted that includes a Long, Refined Long, Extended Long, Short or Extended Short BSR MAC CE with the buffer status up to the last event that triggered a BSR before its assembly, all BSRs triggered before the assembly are cancelled. -/
abbrev bsrCancelOnPdu : Rule (Reaction .pduSent) where
  sources := [⟨"38.321", "5.4.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := fullBsrSent x.act = true ∧ (pendingBsrs x.m).any (fun (k, lc) => bsrBefore x.m k lc) = true
  demands x := ((pendingBsrs x.m).all fun (k, lc) => !bsrBefore x.m k lc || x.fulfils (cancelsReport k lc)) = true
  respected := { m := { facts := [pendingFact regularBsr "LCH1"] }, act := pduSent cRnti [bsrItem longBsr], cause := pduSent cRnti [bsrItem longBsr], did := [cancelsReport regularBsr "LCH1"] }
  broken := { m := { facts := [pendingFact regularBsr "LCH1"] }, act := pduSent cRnti [bsrItem longBsr], cause := pduSent cRnti [bsrItem longBsr], omitted := [cancelsReport regularBsr "LCH1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bsrCancelOnPdu.watch : Watch bsrCancelOnPdu where read := readPduSent

/-- The UL grants can accommodate all pending data available for transmission but not, in addition, these MAC CEs plus their subheaders. -/
def bsrWordCe := "BSR MAC CE"
def accommodateVocab : List String := [bsrWordCe, "MAC CE for PHR"]
def accommodatesBut (ces : List String) : Act := { verb := accommodates.verb, numbers := flags accommodateVocab ces }
def leavesOut (a : Act) (ce : String) : Bool := a.flagged 0 accommodateVocab ce

/-- When the UL grants can accommodate all pending data available for transmission but are not sufficient to accommodate the BSR MAC CE plus its subheader as well, all triggered BSRs may be cancelled. -/
abbrev bsrCancelMay : Rule (Reaction .srCheck) where
  sources := [⟨"38.321", "5.4.5"⟩]
  strength := .may
  actors := ["MAC entity"]
  applies x := x.act.verb = accommodates.verb ∧ leavesOut x.act bsrWordCe = true ∧ pendingBsrs x.m ≠ []
  demands x := ((pendingBsrs x.m).all fun (k, lc) => x.does (cancelsReport k lc)) = true
  respected := { m := { facts := [pendingFact regularBsr "LCH1"] }, act := accommodatesBut [bsrWordCe], cause := accommodatesBut [bsrWordCe], did := [cancelsReport regularBsr "LCH1"] }
  broken := { m := { facts := [pendingFact regularBsr "LCH1"] }, act := accommodatesBut [bsrWordCe], cause := accommodatesBut [bsrWordCe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bsrCancelMay.watch : Watch bsrCancelMay where read := readSrCheck

def isBsrCancel (s : Step) : Bool := s.saying == .deed && s.act.verb == "cancels" && [regularBsr, periodicBsrWord, paddingBsrWord].contains s.act.name
def readBsrCancel := look (reacting .bsrCancelled isBsrCancel)

/-- A triggered BSR is cancelled only at the transmission of a MAC PDU with a complete BSR MAC CE up to the last event before the assembly, for a BSR triggered before it, or when the UL grants can accommodate all pending data but not the BSR MAC CE as well. -/
abbrev bsrCancelOnlyIf : Rule (Reaction .bsrCancelled) where
  sources := [⟨"38.321", "5.4.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.verb = "cancels"
  demands x := ((x.cause.verb == "transmits a MAC PDU" && fullBsrSent x.cause && bsrBefore x.m x.act.name x.act.about) || (x.cause.verb == accommodates.verb && leavesOut x.cause bsrWordCe)) = true
  respected := { m := { facts := [pendingFact regularBsr "LCH1"] }, act := cancelsReport regularBsr "LCH1", cause := pduSent cRnti [bsrItem longBsr], did := [cancelsReport regularBsr "LCH1"] }
  broken := { m := { facts := [pendingFact regularBsr "LCH1"] }, act := cancelsReport regularBsr "LCH1", cause := pduSent cRnti [bsrItem shortTruncated], did := [cancelsReport regularBsr "LCH1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bsrCancelOnlyIf.watch : Watch bsrCancelOnlyIf where read := readBsrCancel

/-! ## Pre-emptive BSR (5.4.7) -/

def childGrant : Act := { verb := "provides an UL grant to a child IAB node or UE" }
def childBsr : Act := { verb := "receives a BSR from a child IAB node or UE" }
def preemptiveCe := "MAC CE for Pre-emptive BSR"
def extPreemptiveCe := "MAC CE for Extended Pre-emptive BSR"
def isPreemptiveEvent (s : Step) : Bool := s.saying == .cause && (s.act.verb == childGrant.verb || s.act.verb == childBsr.verb)
def readPreemptive := look (reacting .preemptiveEvent isPreemptiveEvent)

/-- When it is configured, an IAB-MT may trigger a Pre-emptive BSR when an UL grant is provided to a child IAB node or UE, or a BSR is received from one. -/
abbrev preemptiveTriggerMay : Rule (Reaction .preemptiveEvent) where
  sources := [⟨"38.321", "5.4.7"⟩]
  strength := .may
  actors := ["IAB-MT", "MAC entity"]
  applies x := x.m.has preemptiveWord = true
  demands x := x.does (triggersReport preemptiveWord) = true
  respected := { m := { facts := [configured preemptiveWord] }, act := childBsr, cause := childBsr, did := [triggersReport preemptiveWord] }
  broken := { m := { facts := [configured preemptiveWord] }, act := childBsr, cause := childBsr }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preemptiveTriggerMay.watch : Watch preemptiveTriggerMay where read := readPreemptive

def isPreemptiveTrigger (s : Step) : Bool := s.saying == .deed && s.act.verb == "triggers" && s.act.name == preemptiveWord
def readPreemptiveTrigger := look (reacting .preemptiveTriggered isPreemptiveTrigger)

/-- A Pre-emptive BSR is triggered only when it is configured, and only at an UL grant provided to a child IAB node or UE or a BSR received from one. -/
abbrev preemptiveOnlyIf : Rule (Reaction .preemptiveTriggered) where
  sources := [⟨"38.321", "5.4.7"⟩]
  strength := .must
  actors := ["IAB-MT", "MAC entity"]
  applies x := x.act.verb = "triggers"
  demands x := x.m.has preemptiveWord = true ∧ (x.cause.verb = childGrant.verb ∨ x.cause.verb = childBsr.verb)
  respected := { m := { facts := [configured preemptiveWord] }, act := triggersReport preemptiveWord, cause := childBsr, did := [triggersReport preemptiveWord] }
  broken := { m := {}, act := triggersReport preemptiveWord, cause := childBsr, did := [triggersReport preemptiveWord] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preemptiveOnlyIf.watch : Watch preemptiveOnlyIf where read := readPreemptiveTrigger

/-! ## The MAC CEs of the other reports in a new transmission -/

def taReportCe := "MAC CE for Timing Advance Report"
def multiDsr := "Multiple Entry DSR MAC CE"
def singleDsr := "Single Entry DSR MAC CE"

/-- What a new transmission asks of the pending Pre-emptive BSR, Timing Advance reports and DSRs: the MAC CE generated when the resources can accommodate it as a result of logical channel prioritization (the Extended Pre-emptive BSR with logicalChannelGroupIAB-Ext, the Pre-emptive BSR without;
the Multiple Entry DSR when an LCG is configured with dsr-ReportingThresList, the Single Entry DSR when none is); otherwise a Scheduling Request triggered: always for the Pre-emptive BSR, when timingAdvanceSR is enabled for the TAR, for each pending DSR whose logical channel has no pending SR triggered by the DSR procedure. -/
def reportSteps (x : Reaction .newTransmission) : List Act × List (String × String) :=
  let m := x.m
  let pre := if pendingOf x preemptiveWord then
      (if m.is (fits preemptiveCe) then ([includes (if iabExt m then extPreemptiveCe else preemptiveCe)], []) else ([], [(preemptiveWord, "")])) else ([], [])
  let tar := if pendingOf x taReportWord then
      (if m.is (fits taReport) then ([includes taReportCe], []) else (if m.param "timingAdvanceSR" == some 1 then ([], [(taReportWord, "")]) else ([], []))) else ([], [])
  let multi := m.facts.any fun f => f.verb == "is configured with" && f.name == "dsr-ReportingThresList"
  let dsrs := aboutsOf m ("pending " ++ dsrWord)
  let dsr := if dsrs == [] then ([], []) else
      if multi && m.is (fits multiDsr) then ([includes multiDsr], [])
      else if !multi && m.is (fits singleDsr) then ([includes singleDsr], [])
      else ([], dsrs.filterMap fun lc => if pendingSrs m |>.any (·.1 == srFor dsrWord lc) then none else some (dsrWord, lc))
  (pre.1 ++ tar.1 ++ dsr.1, pre.2 ++ tar.2 ++ dsr.2)

/-- While a Pre-emptive BSR, a Timing Advance report or a DSR is triggered and not cancelled, at a new transmission whose UL-SCH resources can accommodate its MAC CE plus subheader as a result of logical channel prioritization, the Multiplexing and Assembly procedure generates that MAC CE:
the Extended Pre-emptive BSR with logicalChannelGroupIAB-Ext and the Pre-emptive BSR without; the Timing Advance Report MAC CE; the Multiple Entry DSR when at least one LCG is configured with dsr-ReportingThresList, the Single Entry DSR when none is.
When the resources cannot accommodate it, a Scheduling Request is triggered: for the Pre-emptive BSR; for the TAR when timingAdvanceSR is enabled; for a pending DSR when no SR triggered by the DSR procedure for its logical channel is pending. -/
abbrev reportGeneration : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.7"⟩, ⟨"38.321", "5.4.8"⟩, ⟨"38.321", "5.4.9"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (reportSteps x).1 ≠ [] ∨ (reportSteps x).2 ≠ []
  demands x := ((reportSteps x).1.all fun a => x.does a) = true ∧ ((reportSteps x).2.all fun (k, s) => !x.skips (triggersSr k s "")) = true
  respected := { m := { facts := [pendingFact taReportWord, fits taReport] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 did := [includes taReportCe] }
  broken := { m := { facts := [pendingFact taReportWord, fits taReport] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportGeneration.watch : Watch reportGeneration where read := readTx

def noResources : Act := { verb := "has no UL-SCH resource available for a new transmission" }
def readNoResources := look (reacting .noResources (causeIs "has no UL-SCH resource available for a new transmission"))

/-- While no UL-SCH resource is available for a new transmission, a Scheduling Request is triggered for a pending Pre-emptive BSR, for a pending Timing Advance report when timingAdvanceSR is enabled, and for each pending DSR whose logical channel has no pending SR triggered by the DSR procedure. -/
abbrev reportSrWithoutResources : Rule (Reaction .noResources) where
  sources := [⟨"38.321", "5.4.7"⟩, ⟨"38.321", "5.4.8"⟩, ⟨"38.321", "5.4.9"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := pendingOf x preemptiveWord = true ∨ (pendingOf x taReportWord = true ∧ x.m.param "timingAdvanceSR" = some 1) ∨ aboutsOf x.m ("pending " ++ dsrWord) ≠ []
  demands x := (!pendingOf x preemptiveWord || !x.skips (triggersSr preemptiveWord "" "")) = true
    ∧ (!(pendingOf x taReportWord && x.m.param "timingAdvanceSR" == some 1) || !x.skips (triggersSr taReportWord "" "")) = true
    ∧ ((aboutsOf x.m ("pending " ++ dsrWord)).all fun lc => (pendingSrs x.m).any (·.1 == srFor dsrWord lc) || !x.skips (triggersSr dsrWord lc "")) = true
  respected := { m := { facts := [pendingFact preemptiveWord] }, act := noResources, cause := noResources, did := [triggersSr preemptiveWord "" "SR0"] }
  broken := { m := { facts := [pendingFact preemptiveWord] }, act := noResources, cause := noResources, omitted := [triggersSr preemptiveWord "" ""] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportSrWithoutResources.watch : Watch reportSrWithoutResources where read := readNoResources

/-- A MAC PDU contains at most one (Extended) Pre-emptive BSR MAC CE, at most one Timing Advance Report MAC CE and at most one DSR MAC CE; it contains no DSR MAC CE when it includes all PDCP SDUs associated with all the pending DSRs; its Timing Advance Report MAC CE carries the latest estimate of the Timing Advance value available before the assembly. -/
abbrev oneReportEach : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.7"⟩, ⟨"38.321", "5.4.8"⟩, ⟨"38.321", "5.4.9"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.items.any fun a => [preemptiveCe, extPreemptiveCe, taReportCe, multiDsr, singleDsr].contains a.name) = true
  demands x := (x.items.filter fun a => a.name == preemptiveCe || a.name == extPreemptiveCe).length ≤ 1 ∧ (x.items.filter (·.name == taReportCe)).length ≤ 1
    ∧ (x.items.filter fun a => a.name == multiDsr || a.name == singleDsr).length ≤ (if x.m.is allDsrSdus then 0 else 1)
    ∧ ((x.items.filter (·.name == taReportCe)).all fun a => a.numbers == [] || (x.m.knows "latest Timing Advance estimate before the assembly").all (a.numbers == [·])) = true
  respected := { m := {}, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [includes taReportCe] }
  broken := { m := {}, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [includes taReportCe, includes taReportCe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneReportEach.watch : Watch oneReportEach where read := readTx

/-- What a transmitted MAC PDU cancels among Pre-emptive BSRs, Timing Advance reports and DSRs: all triggered Pre-emptive BSRs when it includes the corresponding (Extended) Pre-emptive BSR MAC CE; all triggered Timing Advance reports when it includes a Timing Advance Report MAC CE;
a pending DSR when it includes a DSR MAC CE with the delay information of all the PDCP SDUs associated with the DSR, or all those PDCP SDUs. -/
def reportCancels (x : Reaction .pduSent) : List Act :=
  (if carries x.act preemptiveBsr then [cancelsReport preemptiveWord] else []) ++ (if carries x.act taReport then [cancelsReport taReportWord] else [])
  ++ ((aboutsOf x.m ("pending " ++ dsrWord)).filterMap fun lc => if carriesFor x.act dsrCeAll lc || carriesFor x.act dsrSdusAll lc then some (cancelsReport dsrWord lc) else none)

/-- When a MAC PDU is transmitted, all triggered Pre-emptive BSRs are cancelled if it includes the corresponding (Extended) Pre-emptive BSR MAC CE, all triggered Timing Advance reports if it includes a Timing Advance Report MAC CE, and a pending DSR if it includes a DSR MAC CE with the delay information of all PDCP SDUs associated with the DSR, or all these PDCP SDUs. -/
abbrev reportCancelOnPdu : Rule (Reaction .pduSent) where
  sources := [⟨"38.321", "5.4.7"⟩, ⟨"38.321", "5.4.8"⟩, ⟨"38.321", "5.4.9"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := reportCancels x ≠ []
  demands x := x.meets (reportCancels x) = true
  respected := { m := { facts := [pendingFact taReportWord] }, act := pduSent cRnti [taReport], cause := pduSent cRnti [taReport], did := [cancelsReport taReportWord] }
  broken := { m := { facts := [pendingFact taReportWord] }, act := pduSent cRnti [taReport], cause := pduSent cRnti [taReport], omitted := [cancelsReport taReportWord] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportCancelOnPdu.watch : Watch reportCancelOnPdu where read := readPduSent

/-! ## Triggering a Timing Advance report (5.4.8) -/

def tarIndication : Act := { verb := "is told by upper layers to trigger a Timing Advance report" }
def offsetConfigured : Act := { verb := "is configured by upper layers with offsetThresholdTA" }
/-- A new estimate of the Timing Advance value, with its variation from the last reported value. -/
def taEstimate (variation : Int) : Act := { verb := "estimates the Timing Advance value", numbers := [variation] }
def reportedToCell := fact "reported the Timing Advance value to the current Serving Cell"
def isTarEvent (s : Step) : Bool := s.saying == .cause && [tarIndication.verb, offsetConfigured.verb, (taEstimate 0).verb].contains s.act.verb
def readTarEvent := look (reacting .tarEvent isTarEvent)
def tarDue (x : Reaction .tarEvent) : Bool :=
  x.act.verb == tarIndication.verb || (x.act.verb == offsetConfigured.verb && !x.m.is reportedToCell)
  || (x.act.verb == (taEstimate 0).verb && match x.m.param "offsetThresholdTA", x.act.numbers.head? with | some t, some v => v ≥ t | _, _ => false)

/-- A Timing Advance report is triggered exactly: when upper layers indicate to trigger one; when upper layers configure offsetThresholdTA and the UE has not reported its Timing Advance value to the current Serving Cell before; when the current estimate of the Timing Advance value differs from the last reported one by at least offsetThresholdTA, when that is configured. -/
abbrev tarTrigger : Rule (Reaction .tarEvent) where
  sources := [⟨"38.321", "5.4.8"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.verb ≠ ""
  demands x := x.exactly (triggersReport taReportWord) (tarDue x) = true
  respected := { m := {}, act := offsetConfigured, cause := offsetConfigured, did := [triggersReport taReportWord] }
  broken := { m := { facts := [reportedToCell] }, act := offsetConfigured, cause := offsetConfigured, did := [triggersReport taReportWord] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tarTrigger.watch : Watch tarTrigger where read := readTarEvent

/-! ## Triggering a DSR (5.4.9) -/

/-- The smallest remaining value of the running PDCP discardTimers of the PDCP SDUs buffered for the logical channel, not transmitted and not reported in a DSR MAC CE, becomes below remainingTimeThreshold of its LCG. -/
def dsrTimeLow (lc : String) : Act := { verb := "has its smallest remaining discardTimer value fall below remainingTimeThreshold", about := lc }
def dsrDiscarded (lc : String) : Act := { verb := "has discarded all PDCP SDUs associated with the DSR", about := lc }
def isDsrEvent (s : Step) : Bool := s.saying == .cause && (s.act.verb == (dsrTimeLow "").verb || s.act.verb == (dsrDiscarded "").verb)
def readDsrEvent := look (reacting .dsrEvent isDsrEvent)
def dsrConfigured (m : Memory) (lc : String) : Bool := match lcgOf m lc with | some g => m.has "remainingTimeThreshold" (toString g) | none => false

/-- For a logical channel of an LCG configured for delay status reporting, a DSR is triggered when the smallest remaining value of its running PDCP discardTimers, among SDUs not transmitted and not reported in a DSR MAC CE, becomes below remainingTimeThreshold of the LCG, exactly when no DSR is pending for it.
A pending DSR is cancelled when all the PDCP SDUs associated with it have been discarded. -/
abbrev dsrTriggerCancel : Rule (Reaction .dsrEvent) where
  sources := [⟨"38.321", "5.4.9"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.act.verb = (dsrTimeLow "").verb ∧ dsrConfigured x.m x.act.about = true) ∨ (x.act.verb = (dsrDiscarded "").verb ∧ x.m.is (pendingFact dsrWord x.act.about) = true)
  demands x := (if x.act.verb == (dsrTimeLow "").verb then x.exactly (triggersReport dsrWord x.act.about) (!x.m.is (pendingFact dsrWord x.act.about)) else x.fulfils (cancelsReport dsrWord x.act.about)) = true
  respected := { m := { facts := [configured priorityWord [1] "LCH1", configured "logicalChannelGroup" [0] "LCH1", configured "remainingTimeThreshold" [20] "0"] }, act := dsrTimeLow "LCH1", cause := dsrTimeLow "LCH1", did := [triggersReport dsrWord "LCH1"] }
  broken := { m := { facts := [configured priorityWord [1] "LCH1", configured "logicalChannelGroup" [0] "LCH1", configured "remainingTimeThreshold" [20] "0", pendingFact dsrWord "LCH1"] }, act := dsrTimeLow "LCH1", cause := dsrTimeLow "LCH1",
              did := [triggersReport dsrWord "LCH1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dsrTriggerCancel.watch : Watch dsrTriggerCancel where read := readDsrEvent

end FiveG.Mac
