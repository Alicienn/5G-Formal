import FiveG.Mac.Harq

/-! Multiplexing and assembly (38.321 5.4.3): the Logical Channel Prioritization procedure (5.4.3.1) and the multiplexing of MAC CEs and MAC SDUs (5.4.3.2).

A new transmission starts when lower layers give the uplink transmission information of the grant (`txInfo`); the deeds that follow build the MAC PDU. Each logical channel has its `priority` configured; its other parameters (additionalPriority, priorityAdjustmentThreshold, prioritisedBitRate, bucketSizeDuration, the mapping restrictions) are configured about it.
The writer states what the MAC entity holds for each logical channel: the data available for transmission (`dataOf`), its Bj (`bjOf`), the time since Bj was last incremented (`elapsedOf`), the remaining times of its PDCP SDUs. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Words -/

/-- The flags of a new transmission: `eLcidUsed`, `withUci` UCI is to be multiplexed on the PUSCH, `withCsi` aperiodic CSI is requested for it, `dapsRaGrant` the target MAC entity of a DAPS handover before the Random Access procedure for it is completed, with a grant of a Random Access Response or of the MSGA payload, `dapsSource` the source MAC entity during a DAPS handover. -/
def eLcidUsed := "eLCID used"
def withUci := "UCI to multiplex"
def withCsi := "aperiodic CSI requested"
def dapsRaGrant := "target of DAPS handover before completion, grant of a Random Access Response or MSGA payload"
def dapsSource := "source MAC entity during DAPS handover"
def txFlags : List String := [eLcidUsed, withUci, withCsi, dapsRaGrant, dapsSource]
/-- Lower layers give the uplink transmission information for a new transmission on this grant (kind as in `decides`, cell, HARQ process): Subcarrier Spacing index, PUSCH transmission duration, cell index, whether it is a configured grant Type 1, configured grant index (−1: none),
priority index of a dynamic grant (−1: none), UL HARQ mode of the process (−1: none), grant size in bytes. -/
def txInfo (kind c p : String) (scs duration cellIdx : Int) (type1 : Bool) (cgIdx phyPrio harqMode size : Int) (fl : List String := []) : Act :=
  { verb := "receives uplink transmission information for a new transmission", name := kind, value := c, about := p, numbers := [scs, duration, cellIdx, if type1 then 1 else 0, cgIdx, phyPrio, harqMode, size] ++ flags txFlags fl }

def dataOf (lc : String) (bytes : Int) : Act := known "data available for transmission" bytes lc
def bjOf (lc : String) (b : Int) : Act := known "Bj" b lc
def elapsedOf (lc : String) (t : Int) : Act := known "time since Bj was last incremented" t lc
/-- The shortest PDU Set remaining time, and the shortest remaining time of discardTimer, of the PDCP SDUs available for this transmission on the logical channel, at the first symbol of the transmission. -/
def pduSetTimeOf (lc : String) (t : Int) : Act := known "PDU Set remaining time of a PDCP SDU" t lc
def discardTimeOf (lc : String) (t : Int) : Act := known "discardTimer remaining time of a PDCP SDU" t lc
/-- A priority adjustable PDCP SDU is buffered for the logical channel from an earlier transmission. -/
def adjustableBuffered (lc : String) : Act := fact "priority adjustable PDCP SDU buffered" "" lc
/-- After the first allocation the PDCP entity of the logical channel still has priority adjustable PDCP SDUs. -/
def adjustableLeft (lc : String) : Act := fact "priority adjustable PDCP SDUs left" "" lc
def caDuplicationOff (lc : String) : Act := fact "of a DRB with CA duplication deactivated" "" lc
def dapsDrb (lc : String) : Act := fact "of a DAPS DRB" "" lc
def infinitePbr (lc : String) : Act := configured "prioritisedBitRate infinity" [] lc

def selectsLc (lc : String) : Act := { verb := "selects", name := "logical channel", about := lc }
def adjustable := "priority adjustable"
def pdcpSdu := "PDCP SDU"
def appliesPriority (which lc : String) : Act := { verb := "applies", name := which, about := lc }
def additionalPriority := "additionalPriority"
def priorityWord := "priority"
/-- A MAC SDU of this logical channel served in the first allocation (`1`, for which Bj counts) or the second (`2`), with its size. -/
def serves (lc : String) (bytes round : Int) : Act := { verb := "includes in the MAC PDU", name := macSdu, about := lc, numbers := [bytes, round] }
/-- An item included in the MAC PDU: a MAC CE, `padding`, `paddingBsr`... -/
def includes (item : String) : Act := { verb := "includes in the MAC PDU", name := item }
/-- The UE segments an RLC SDU (or a partially transmitted SDU or retransmitted RLC PDU) of the logical channel: size of the segment, size of the whole, resources left. -/
def segments (lc : String) (segment whole left : Int) : Act := { verb := "segments an RLC SDU", about := lc, numbers := [segment, whole, left] }
def generatesPdu (p : String) : Act := { verb := "generates a MAC PDU for the HARQ entity", about := p }
def padding := "padding"
def paddingBsr := "MAC CE for BSR included for padding"
/-- The BSR MAC CE of a Regular or Periodic BSR (its kind as `about`, its format as value). -/
def bsrCe := "MAC CE for BSR"
def noLcgData := fact "no data available for any LCG"

/-- The order of 5.4.3.1, highest first: the classes of MAC CEs and data. A name not in it has no place. -/
def ceOrder : List (List String) :=
  [["MAC CE for C-RNTI", "UL-CCCH"], ["MAC CE for BFR", "MAC CE for Enhanced BFR", "MAC CE for Configured Grant Confirmation", "MAC CE for Multiple Entry Configured Grant Confirmation", "MAC CE for Event Triggered L1 Measurement Report"],
   ["MAC CE for Sidelink Configured Grant Confirmation"], ["MAC CE for LBT failure"], ["MAC CE for SL LBT failure"], ["MAC CE for Timing Advance Report"], ["MAC CE for Delay Status Report"], ["MAC CE for prioritized SL-BSR"],
   [bsrCe],
   ["MAC CE for Single Entry PHR", "MAC CE for Enhanced Single Entry PHR", "MAC CE for Multiple Entry PHR", "MAC CE for Enhanced Multiple Entry PHR", "MAC CE for Single Entry PHR with assumed PUSCH", "MAC CE for Multiple Entry PHR with assumed PUSCH",
    "MAC CE for Enhanced Single Entry PHR for multiple TRP", "MAC CE for Enhanced Multiple Entry PHR for multiple TRP", "MAC CE for Enhanced Single Entry PHR for multiple TRP STx2P", "MAC CE for Enhanced Multiple Entry PHR for multiple TRP STx2P"],
   ["MAC CE for Positioning Measurement Gap Activation/Deactivation Request"], ["MAC CE for the number of Desired Guard Symbols"], ["MAC CE for Case-6 Timing Request"], ["MAC CE for Pre-emptive BSR", "MAC CE for Extended Pre-emptive BSR"],
   ["MAC CE for SL-BSR"], ["MAC CE for SL-PRS Resource Request"], ["MAC CE for IAB-MT Recommended Beam Indication", "MAC CE for Desired IAB-MT PSD range", "MAC CE for Desired DL Tx Power Adjustment"],
   ["data"], ["MAC CE for Recommended bit rate query", "MAC CE for UL bit rate query"], [paddingBsr], ["MAC CE for SL-BSR included for padding"]]
/-- The class of an item included in the MAC PDU: a MAC SDU counts as data, except one of UL-CCCH. -/
def classOf (a : Act) : Option Nat :=
  let key := if a.name == macSdu then (if a.about == "UL-CCCH" then "UL-CCCH" else "data") else a.name
  ceOrder.findIdx? (·.contains key)
def dataClass : Nat := 17

/-! ## Reading a new transmission -/

def readTx := look (reacting .newTransmission (causeIs "receives uplink transmission information for a new transmission"))

namespace Reaction
def txAt (x : Reaction .newTransmission) (i : Nat) : Int := (x.act.at i).getD (-1)
def txFlag (x : Reaction .newTransmission) (f : String) : Bool := x.act.flagged 8 txFlags f
def lcs (x : Reaction .newTransmission) : List String := (x.m.facts.filter fun f => f.verb == "is configured with" && f.name == "priority").map (·.about)
def lists (x : Reaction .newTransmission) (p lc : String) : Option (List Int) := (x.m.config p lc).map (·.numbers)
def within (x : Reaction .newTransmission) (p lc : String) (v : Int) : Bool := match x.lists p lc with | some l => l.contains v | none => true
/-- The mapping restrictions of 5.4.3.1.2 that the logical channel meets for this grant. -/
def mapped (x : Reaction .newTransmission) (lc : String) : Bool :=
  let dynamic := !(configuredKind x.act.name)
  x.within "allowedSCS-List" lc (x.txAt 0) && (match x.m.param "maxPUSCH-Duration" lc with | some d => d ≥ x.txAt 1 | none => true)
  && (x.txAt 3 != 1 || !x.m.has "configuredGrantType1Allowed" lc || x.m.param "configuredGrantType1Allowed" lc == some 1)
  && (x.m.is (caDuplicationOff lc) || x.within "allowedServingCells" lc (x.txAt 2))
  && (x.txAt 4 < 0 || x.within "allowedCG-List" lc (x.txAt 4))
  && (!dynamic || x.within "allowedPHY-PriorityIndex" lc (x.txAt 5))
  && x.within "allowedHARQ-mode" lc (x.txAt 6)
/-- DAPS keeps the logical channel out: a non-DAPS DRB for the target with a grant of a Random Access Response or MSGA payload before completion, any non-DAPS one for the source. -/
def dapsOut (x : Reaction .newTransmission) (lc : String) : Bool := (x.txFlag dapsRaGrant || x.txFlag dapsSource) && !x.m.is (dapsDrb lc)
def selected (x : Reaction .newTransmission) (lc : String) : Bool := x.does (selectsLc lc)
/-- The PDCP SDU of the logical channel is priority adjustable now. -/
def adjustableNow (x : Reaction .newTransmission) (lc : String) : Bool :=
  match x.m.param "priorityAdjustmentThreshold" lc, (if x.m.has "pdu-SetDiscard" lc then x.m.knows "PDU Set remaining time of a PDCP SDU" lc else x.m.knows "discardTimer remaining time of a PDCP SDU" lc) with
  | some th, some t => t < th
  | _, _ => false
def adjustableHeld (x : Reaction .newTransmission) (lc : String) : Bool := x.adjustableNow lc || x.m.is (adjustableBuffered lc)
/-- The priority applied to the logical channel in the first allocation, and in the second. -/
def prio1 (x : Reaction .newTransmission) (lc : String) : Int := (if x.does (appliesPriority additionalPriority lc) then x.m.param additionalPriority lc else none).getD ((x.m.param priorityWord lc).getD 0)
def prio2 (x : Reaction .newTransmission) (lc : String) : Int := if x.does (appliesPriority priorityWord lc) then (x.m.param priorityWord lc).getD 0 else x.prio1 lc
def served (x : Reaction .newTransmission) (round : Int) : List (String × Int) := (x.did.filter fun a => a.verb == "includes in the MAC PDU" && a.name == macSdu && a.at 1 == some round).map fun a => (a.about, (a.num).getD 0)
def total (x : Reaction .newTransmission) (round : Int) (lc : String) : Int := ((x.served round).filter (·.1 == lc)).foldl (fun s p => s + p.2) 0
def dataLeft (x : Reaction .newTransmission) (lc : String) : Int := (x.m.knows "data available for transmission" lc).getD 0
end Reaction

/-- Each pair in a list is in order by a test. -/
def ordered {α : Type} (le : α → α → Bool) : List α → Bool
  | [] => true
  | a :: rest => rest.all (le a) && ordered le rest

/-! ## General (5.4.3.1.1) -/

def readLcEstablished := look (reacting .lcEstablished (causeIs "establishes a logical channel"))
def lcEstablished (lc : String) : Act := { verb := "establishes a logical channel", about := lc }

/-- When a logical channel is established, its Bj is set to zero. -/
abbrev bjInit : Rule (Reaction .lcEstablished) where
  sources := [⟨"38.321", "5.4.3.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.about ≠ ""
  demands x := x.fulfils (sets "Bj" 0 x.act.about) = true ∧ (x.did.all fun a => !(a.verb == "sets" && a.name == "Bj" && a.about == x.act.about && a.num != some 0)) = true
  respected := { m := {}, act := lcEstablished "LCH1", cause := lcEstablished "LCH1", did := [sets "Bj" 0 "LCH1"] }
  broken := { m := {}, act := lcEstablished "LCH1", cause := lcEstablished "LCH1", did := [sets "Bj" 5 "LCH1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bjInit.watch : Watch bjInit where read := readLcEstablished

/-- Bj up to date for the LCP procedure: the last value plus PBR × T, T the time since the last increment, capped by the bucket size PBR × BSD. -/
def bjNow (m : Memory) (lc : String) : Option Int :=
  match m.knows "Bj" lc, m.param "prioritisedBitRate" lc, m.knows "time since Bj was last incremented" lc with
  | some b, some r, some t => some (match m.param "bucketSizeDuration" lc with | some d => min (b + r * t) (r * d) | none => b + r * t)
  | _, _, _ => none

/-- Before every instance of the LCP procedure, Bj of each logical channel is incremented by PBR × T, T the time elapsed since it was last incremented, and set to the bucket size PBR × BSD when it is greater: the value the entity sets for Bj before the allocation is that one. -/
abbrev bjUpdate : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.lcs.any fun lc => (bjNow x.m lc).isSome) = true
  demands x := (x.lcs.all fun lc => match bjNow x.m lc with
    | some v => (x.did.find? fun a => a.verb == "sets" && a.name == "Bj" && a.about == lc).all (·.num == some v) && x.does (sets "Bj" v lc)
    | none => true) = true
  respected := { m := { facts := [configured priorityWord [1] "LCH1", configured "prioritisedBitRate" [8] "LCH1", configured "bucketSizeDuration" [5] "LCH1", bjOf "LCH1" 30, elapsedOf "LCH1" 2] },
                 act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [sets "Bj" 40 "LCH1", selectsLc "LCH1"] }
  broken := { m := { facts := [configured priorityWord [1] "LCH1", configured "prioritisedBitRate" [8] "LCH1", configured "bucketSizeDuration" [5] "LCH1", bjOf "LCH1" 30, elapsedOf "LCH1" 2] },
              act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [sets "Bj" 46 "LCH1", selectsLc "LCH1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bjUpdate.watch : Watch bjUpdate where read := readTx

/-- The MAC entity multiplexes MAC CEs and MAC SDUs in the MAC PDU of a new transmission as the Logical Channel Prioritization procedure and clause 6.1.2 say: it applies both. -/
abbrev multiplexing : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.1"⟩, ⟨"38.321", "5.4.3.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.verb ≠ ""
  demands x := x.meets [performs "5.4.3.1", performs "6.1.2"] = true
  respected := { m := {}, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [performs "5.4.3.1", performs "6.1.2"] }
  broken := { m := {}, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [performs "6.1.2"], omitted := [performs "5.4.3.1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiplexing.watch : Watch multiplexing where read := readTx

/-! ## Selection (5.4.3.1.2) and DAPS (5.4.3.1.3) -/

/-- For each grant of a new transmission, the logical channels selected are the ones that meet every mapping restriction that is configured for them: the Subcarrier Spacing index of the grant in allowedSCS-List; its PUSCH transmission duration at most maxPUSCH-Duration;
configuredGrantType1Allowed true for a configured grant Type 1; the cell of the grant in allowedServingCells (save for a logical channel of a DRB whose CA duplication is deactivated in this MAC entity); the configured grant index in allowedCG-List; the priority index of a dynamic grant in allowedPHY-PriorityIndex; the UL HARQ mode of the process in allowedHARQ-mode.
No other logical channel is selected, and each such one is, save those that DAPS handover keeps out. -/
abbrev lcSelection : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.lcs ≠ []
  demands x := (x.lcs.all fun lc => (!x.selected lc || x.mapped lc) && (!x.mapped lc || x.dapsOut lc || x.selected lc)) = true
  respected := { m := { facts := [configured priorityWord [1] "LCH1", configured priorityWord [2] "LCH2", configured "allowedSCS-List" [0] "LCH2"] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [selectsLc "LCH1"] }
  broken := { m := { facts := [configured priorityWord [1] "LCH1", configured priorityWord [2] "LCH2", configured "allowedSCS-List" [0] "LCH2"] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
              cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [selectsLc "LCH1", selectsLc "LCH2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lcSelection.watch : Watch lcSelection where read := readTx

/-- Before the Random Access procedure initiated for DAPS handover is successfully completed, the target MAC entity does not select a logical channel of a non-DAPS DRB for a grant of a Random Access Response or of the MSGA payload; during DAPS handover the source MAC entity selects only logical channels of DAPS DRBs. -/
abbrev dapsSelection : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.txFlag dapsRaGrant = true ∨ x.txFlag dapsSource = true
  demands x := (x.lcs.all fun lc => !(x.dapsOut lc && x.selected lc)) = true
  respected := { m := { facts := [configured priorityWord [1] "LCH1", configured priorityWord [2] "LCH2", dapsDrb "LCH1"] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100 [dapsSource],
                 cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100 [dapsSource], did := [selectsLc "LCH1"] }
  broken := { m := { facts := [configured priorityWord [1] "LCH1", configured priorityWord [2] "LCH2", dapsDrb "LCH1"] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100 [dapsSource],
              cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100 [dapsSource], did := [selectsLc "LCH1", selectsLc "LCH2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dapsSelection.watch : Watch dapsSelection where read := readTx

/-! ## Allocation of resources (5.4.3.1.3) -/

/-- At a new transmission, a PDCP SDU available on a logical channel configured with priorityAdjustmentThreshold is considered priority adjustable exactly when its remaining time at the first symbol of the transmission is below the threshold:
the PDU Set remaining time when the PDCP entity is configured with pdu-SetDiscard, the remaining time of discardTimer when it is not. -/
abbrev priorityAdjustable : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.lcs.any fun lc => x.m.has "priorityAdjustmentThreshold" lc) = true
  demands x := (x.lcs.all fun lc => !x.m.has "priorityAdjustmentThreshold" lc || x.exactly (considers pdcpSdu adjustable lc) (x.adjustableNow lc)) = true
  respected := { m := { facts := [configured priorityWord [3] "LCH1", configured "priorityAdjustmentThreshold" [10] "LCH1", discardTimeOf "LCH1" 4] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [considers pdcpSdu adjustable "LCH1", selectsLc "LCH1"] }
  broken := { m := { facts := [configured priorityWord [3] "LCH1", configured "priorityAdjustmentThreshold" [10] "LCH1", configured "pdu-SetDiscard" [] "LCH1", pduSetTimeOf "LCH1" 12, discardTimeOf "LCH1" 4] },
              act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [considers pdcpSdu adjustable "LCH1", selectsLc "LCH1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityAdjustable.watch : Watch priorityAdjustable where read := readTx

/-- In the allocation, additionalPriority of a logical channel is applied exactly when at least one priority adjustable PDCP SDU is buffered for it. -/
abbrev additionalPriorityUse : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.1"⟩, ⟨"38.321", "5.4.3.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.lcs.any fun lc => x.m.has additionalPriority lc) = true
  demands x := (x.lcs.all fun lc => !x.m.has additionalPriority lc || x.exactly (appliesPriority additionalPriority lc) (x.adjustableHeld lc)) = true
  respected := { m := { facts := [configured priorityWord [3] "LCH1", configured additionalPriority [1] "LCH1", adjustableBuffered "LCH1"] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [appliesPriority additionalPriority "LCH1", selectsLc "LCH1"] }
  broken := { m := { facts := [configured priorityWord [3] "LCH1", configured additionalPriority [1] "LCH1"] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
              cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [appliesPriority additionalPriority "LCH1", selectsLc "LCH1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def additionalPriorityUse.watch : Watch additionalPriorityUse where read := readTx

/-- In the first allocation only logical channels selected for the grant with Bj above zero are served, in decreasing priority order (a smaller value first); one whose PBR is infinity gets all its data available before a logical channel of lower priority is served in it.
Then Bj of each logical channel is decremented by the total size of the MAC SDUs served to it in the first allocation. -/
abbrev firstAllocation : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.served 1 ≠ []
  demands x :=
    let bj (lc : String) := (bjNow x.m lc <|> x.m.knows "Bj" lc).getD 0
    ((x.served 1).all fun (lc, _) => x.selected lc && bj lc > 0) = true
    ∧ ordered (fun a b => x.prio1 a.1 ≤ x.prio1 b.1) (x.served 1) = true
    ∧ ((x.served 1).all fun (lc, _) => !x.m.has "prioritisedBitRate infinity" lc || x.total 1 lc ≥ x.dataLeft lc || (x.served 1).all fun (l, _) => x.prio1 l ≤ x.prio1 lc) = true
    ∧ (((x.served 1).map (·.1)).eraseDups.all fun lc => x.does (sets "Bj" (bj lc - x.total 1 lc) lc)) = true
  respected := { m := { facts := [configured priorityWord [1] "LCH1", configured priorityWord [2] "LCH2", bjOf "LCH1" 20, bjOf "LCH2" 10] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [selectsLc "LCH1", selectsLc "LCH2", serves "LCH1" 20 1, serves "LCH2" 10 1, sets "Bj" 0 "LCH1", sets "Bj" 0 "LCH2"] }
  broken := { m := { facts := [configured priorityWord [1] "LCH1", configured priorityWord [2] "LCH2", bjOf "LCH1" 20, bjOf "LCH2" 10] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
              cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [selectsLc "LCH1", selectsLc "LCH2", serves "LCH2" 10 1, serves "LCH1" 20 1, sets "Bj" 0 "LCH1", sets "Bj" 0 "LCH2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstAllocation.watch : Watch firstAllocation where read := readTx

/-- When resources remain after the first allocation, a logical channel that applied additionalPriority there and whose PDCP entity has no priority adjustable PDCP SDU left goes back to its priority; and the second allocation serves only selected logical channels, whatever their Bj, in strict decreasing priority order,
each until its data or the grant is exhausted: a logical channel served in it while one of higher applied priority is served after it, or is selected with data left and not served, breaks it. -/
abbrev secondAllocation : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.served 2 ≠ []
  demands x :=
    let left (lc : String) := x.dataLeft lc - x.total 1 lc - x.total 2 lc
    (x.lcs.all fun lc => !(x.does (appliesPriority additionalPriority lc) && !x.m.is (adjustableLeft lc)) || x.fulfils (appliesPriority priorityWord lc)) = true
    ∧ ((x.served 2).all fun (lc, _) => x.selected lc) = true
    ∧ ordered (fun a b => x.prio2 a.1 ≤ x.prio2 b.1) (x.served 2) = true
    ∧ ((x.served 2).all fun (lc, _) => x.lcs.all fun h => !(x.selected h && x.prio2 h < x.prio2 lc && left h > 0)) = true
  respected := { m := { facts := [configured priorityWord [1] "LCH1", configured priorityWord [2] "LCH2", dataOf "LCH1" 30, dataOf "LCH2" 40] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [selectsLc "LCH1", selectsLc "LCH2", serves "LCH1" 30 2, serves "LCH2" 40 2] }
  broken := { m := { facts := [configured priorityWord [1] "LCH1", configured priorityWord [2] "LCH2", dataOf "LCH1" 30, dataOf "LCH2" 40] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
              cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [selectsLc "LCH1", selectsLc "LCH2", serves "LCH1" 10 2, serves "LCH2" 40 2] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def secondAllocation.watch : Watch secondAllocation where read := readTx

/-- In the second allocation, logical channels of equal applied priority should be served equally: two of them get the same amount unless one has no data left. -/
abbrev equalPriority : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.3"⟩]
  strength := .should
  actors := ["MAC entity"]
  applies x := x.served 2 ≠ []
  demands x :=
    let left (lc : String) := x.dataLeft lc - x.total 1 lc - x.total 2 lc
    (x.lcs.all fun a => x.lcs.all fun b => !(x.selected a && x.selected b && x.prio2 a == x.prio2 b) || x.total 2 a == x.total 2 b || left a == 0 || left b == 0) = true
  respected := { m := { facts := [configured priorityWord [1] "LCH1", configured priorityWord [1] "LCH2", dataOf "LCH1" 80, dataOf "LCH2" 80] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [selectsLc "LCH1", selectsLc "LCH2", serves "LCH1" 45 2, serves "LCH2" 45 2] }
  broken := { m := { facts := [configured priorityWord [1] "LCH1", configured priorityWord [1] "LCH2", dataOf "LCH1" 80, dataOf "LCH2" 80] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
              cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [selectsLc "LCH1", selectsLc "LCH2", serves "LCH1" 50 2, serves "LCH2" 10 2] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equalPriority.watch : Watch equalPriority where read := readTx

/-! ## Rules during scheduling -/

def segmentsOf (x : Reaction .newTransmission) : List (Int × Int × Int) :=
  (x.did.filter fun a => a.verb == "segments an RLC SDU").map fun a => ((a.at 0).getD 0, (a.at 1).getD 0, (a.at 2).getD 0)

/-- The UE should not segment an RLC SDU, partially transmitted SDU or retransmitted RLC PDU when the whole of it fits into the remaining resources. -/
abbrev noNeedlessSegment : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.3"⟩]
  strength := .should
  actors := ["UE"]
  applies x := segmentsOf x ≠ []
  demands x := ((segmentsOf x).all fun (_, whole, left) => whole > left) = true
  respected := { m := {}, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [segments "LCH1" 60 90 60] }
  broken := { m := {}, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [segments "LCH1" 30 50 60] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noNeedlessSegment.watch : Watch noNeedlessSegment where read := readTx

/-- When the UE segments an RLC SDU of a logical channel, the segment fills the grant as much as possible: it is as large as the resources left, or as the whole when that is smaller. -/
abbrev fullSegment : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := segmentsOf x ≠ []
  demands x := ((segmentsOf x).all fun (seg, whole, left) => seg == min whole left) = true
  respected := { m := {}, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [segments "LCH1" 60 90 60] }
  broken := { m := {}, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [segments "LCH1" 40 90 60] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fullSegment.watch : Watch fullSegment where read := readTx

/-- The data allowed for this grant: selected logical channels with data available. -/
def Reaction.allowedData (x : Reaction .newTransmission) : Bool := x.lcs.any fun lc => x.selected lc && x.dataLeft lc > 0
def Reaction.items (x : Reaction .newTransmission) : List Act := x.did.filter fun a => a.verb == "includes in the MAC PDU"

/-- The UE should maximise the transmission of data: it adds no padding while a selected logical channel still has data left. -/
abbrev maximiseData : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.3"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.does (includes padding) = true
  demands x := (x.lcs.all fun lc => !x.selected lc || x.dataLeft lc ≤ x.total 1 lc + x.total 2 lc) = true
  respected := { m := { facts := [configured priorityWord [1] "LCH1", dataOf "LCH1" 30] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 did := [selectsLc "LCH1", serves "LCH1" 30 2, includes padding] }
  broken := { m := { facts := [configured priorityWord [1] "LCH1", dataOf "LCH1" 30] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
              did := [selectsLc "LCH1", serves "LCH1" 10 2, includes padding] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maximiseData.watch : Watch maximiseData where read := readTx

/-- With a grant of at least 8 bytes (10 bytes when eLCID is used) and data available and allowed for transmission, the MAC entity does not transmit only padding BSR, padding, or both. -/
abbrev notOnlyPadding : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.txAt 7 ≥ (if x.txFlag eLcidUsed then 10 else 8) ∧ x.allowedData = true ∧ x.items ≠ []
  demands x := (x.items.any fun a => a.name != padding && a.name != paddingBsr) = true
  respected := { m := { facts := [configured priorityWord [1] "LCH1", dataOf "LCH1" 30] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 did := [selectsLc "LCH1", serves "LCH1" 30 2, includes padding] }
  broken := { m := { facts := [configured priorityWord [1] "LCH1", dataOf "LCH1" 30] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
              did := [selectsLc "LCH1", includes paddingBsr, includes padding] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notOnlyPadding.watch : Watch notOnlyPadding where read := readTx

/-- The MAC PDU is one that may be skipped: no MAC SDU, and either only the periodic BSR while no LCG has data, or only the padding BSR. -/
def Reaction.emptyPdu (x : Reaction .newTransmission) : Bool :=
  let it := x.items.filter (·.name != padding)
  !(it.any (·.name == macSdu)) && ((it.all (fun a => a.name == bsrCe && a.about == "Periodic BSR") && it != [] && x.m.is noLcgData) || (it.all (·.name == paddingBsr) && it != []))
/-- The case where a MAC PDU that may be skipped is not generated for the HARQ entity: with enhancedSkipUplinkTxDynamic true and a grant for the C-RNTI, or enhancedSkipUplinkTxConfigured true and a configured grant, when there is no UCI to multiplex, no aperiodic CSI requested and the PDU may be skipped;
otherwise, with skipUplinkTxDynamic true and a grant for the C-RNTI, or a configured grant, when no aperiodic CSI is requested and the PDU may be skipped. -/
def Reaction.skipCase (x : Reaction .newTransmission) : Bool :=
  let c := x.act.name == cRnti; let cg := configuredKind x.act.name
  let enhanced := (x.m.param "enhancedSkipUplinkTxDynamic" == some 1 && c) || (x.m.param "enhancedSkipUplinkTxConfigured" == some 1 && cg)
  if enhanced then !x.txFlag withUci && !x.txFlag withCsi
  else if (x.m.param "skipUplinkTxDynamic" == some 1 && c) || cg then !x.txFlag withCsi
  else false

/-- With enhancedSkipUplinkTxDynamic true and a grant for the C-RNTI, or enhancedSkipUplinkTxConfigured true and a configured grant, the MAC entity generates no MAC PDU for the HARQ entity when no UCI is to be multiplexed on the PUSCH, no aperiodic CSI is requested, the PDU has no MAC SDU,
and it has only the periodic BSR while no LCG has data available, or only the padding BSR. Otherwise, with skipUplinkTxDynamic true and a grant for the C-RNTI, or with a configured grant, likewise without the condition on UCI. -/
abbrev skipUplink : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.skipCase = true ∧ x.items ≠ []
  demands x := (!x.emptyPdu || !x.does (generatesPdu x.act.about)) = true
  respected := { m := { facts := [known "padding bits" 16, known "size with subheader of the Short BSR" 16, known "size with subheader of the Long BSR" 40] }, act := txInfo configuredGrant "PCell" "PCell HARQ 1" 1 14 0 false 0 (-1) (-1) 100,
                 cause := txInfo configuredGrant "PCell" "PCell HARQ 1" 1 14 0 false 0 (-1) (-1) 100, did := [{ includes paddingBsr with value := "Short BSR" }, includes padding] }
  broken := { m := { facts := [known "padding bits" 16, known "size with subheader of the Short BSR" 16, known "size with subheader of the Long BSR" 40] }, act := txInfo configuredGrant "PCell" "PCell HARQ 1" 1 14 0 false 0 (-1) (-1) 100,
              cause := txInfo configuredGrant "PCell" "PCell HARQ 1" 1 14 0 false 0 (-1) (-1) 100, did := [{ includes paddingBsr with value := "Short BSR" }, includes padding, generatesPdu "PCell HARQ 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def skipUplink.watch : Watch skipUplink where read := readTx

/-- The MAC CEs and data of the MAC PDU are prioritized in the order of 5.4.3.1, highest first: no item gets resources before an item of a higher class. Items of one class come in any order. -/
abbrev ceOrdering : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.3.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.items.filter fun a => (classOf a).isSome).length ≥ 2
  demands x := ordered (fun a b => match classOf a, classOf b with | some i, some j => i ≤ j | _, _ => true) x.items = true
  respected := { m := {}, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 did := [includes "MAC CE for C-RNTI", includes "MAC CE for Single Entry PHR"] }
  broken := { m := {}, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
              did := [includes "MAC CE for Single Entry PHR", includes "MAC CE for C-RNTI"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceOrdering.watch : Watch ceOrdering where read := readTx

/-! ## MAC CEs and NR sidelink -/

/-- An uplink transmission whose MAC PDU carries this item overlaps an NR sidelink transmission. -/
def slOverlap (item : String) : Act := { verb := "has an uplink transmission overlapping NR sidelink", name := item }
def overSidelink := "prioritized over NR sidelink transmission"
def uplinkWord := "uplink transmission"
def readSlOverlap := look (reacting .slOverlap (causeIs "has an uplink transmission overlapping NR sidelink"))

/-- A MAC CE listed above data from any logical channel other than UL-CCCH is prioritized over NR sidelink transmission. -/
abbrev ceOverSidelink : Rule (Reaction .slOverlap) where
  sources := [⟨"38.321", "5.4.3.1.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := ((classOf (includes x.act.name)).map (fun i => decide (i < dataClass))).getD false = true ∧ x.act.name ≠ "UL-CCCH"
  demands x := x.fulfils (considers uplinkWord overSidelink) = true
  respected := { m := {}, act := slOverlap "MAC CE for BSR", cause := slOverlap "MAC CE for BSR", did := [considers uplinkWord overSidelink] }
  broken := { m := {}, act := slOverlap "MAC CE for BSR", cause := slOverlap "MAC CE for BSR", omitted := [considers uplinkWord overSidelink] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceOverSidelink.watch : Watch ceOverSidelink where read := readSlOverlap

end FiveG.Mac
