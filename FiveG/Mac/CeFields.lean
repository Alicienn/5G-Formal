import FiveG.Mac.CeFigures

/-! What the fields of the MAC CEs and of the responses to Random Access mean (38.321 6.1.3, 6.2.3, 6.2.3a), as tables: an identity or another number that a field carries, the words that its values stand for, the bitmaps.
What a node wants to say before it writes is `known what v about` for a number and `fact what word about` for a word; `about` is the thing spoken of: an index, a cell, or a rank counted from 0 among the fields of that name.
A receiver says what it reads with `takesNumber` and `takesWord`. -/
namespace FiveG.Mac

/-! ## A MAC CE and what its fields say -/

/-- A MAC CE or payload with its fields in order, and what is known of its writer or receiver.
From: 38.321 6.1.3 -/
structure CeSeen where
  name : String
  m : Memory
  g : List CeGot

/-- What one field says: of `about`, the number `number` of the quantity `what`; or, when `words` is not empty, each word that has the code `number`.
From: 38.321 6.1.3 -/
structure CeSaid where
  what : String
  about : String
  number : Int
  words : List (String × Nat) := []

def takesNumber (what : String) (v : Int) (about : String := "0") : Act := { verb := "takes from the MAC CE", name := what, about, numbers := [v] }
def takesWord (what word : String) (about : String := "0") : Act := { verb := "takes from the MAC CE", name := what, value := word, about }
/-- The octets of a MAC CE or payload are received; the cause of what the receiver takes from it. -/
def readsCe (name : String) (octets : List Int) : Act := { verb := "receives the octets of the MAC CE or payload", name, numbers := octets }
def isCeRead (s : Step) : Bool := causeIs "receives the octets of the MAC CE or payload" s

/-- The groups of fields that start with each field named `f`. -/
def groupsFrom (f : String) (g : List CeGot) : List (List CeGot) :=
  (g.foldr (fun x (p : List CeGot × List (List CeGot)) => if x.name == f then ([], (x :: p.1) :: p.2) else (x :: p.1, p.2)) ([], [])).2
def valueIn (g : List CeGot) (f : String) : Option Nat := (g.find? (·.name == f)).map (·.value)
/-- The bitmaps drawn from the first bit on: P of the TCI codepoints, F and S of the enhanced unified TCI states, B and P of the candidate beams. In the others the last bit of an octet has the lowest index. -/
def firstBitFirst : List String := ["P", "FJ", "FS", "B", "Pi"]
/-- The bits of a bitmap with their indices. A first octet whose last bit is another field starts at index 1. -/
def bitsOf (g : List CeGot) (map : String) : List (Nat × Bool) :=
  ((g.filter (·.name == map)).zipIdx).flatMap fun (x, k) => (List.range x.width).map fun b =>
    if firstBitFirst.contains map then (8 * k + b, x.value / 2 ^ (x.width - 1 - b) % 2 == 1) else (8 * k + b + (if x.width == 7 then 1 else 0), x.value / 2 ^ b % 2 == 1)

namespace CeSeen
def val (x : CeSeen) (f : String) : Nat := (valueIn x.g f).getD 0
def vals (x : CeSeen) (f : String) : List Nat := (x.g.filter (·.name == f)).map (·.value)
def has (x : CeSeen) (f : String) : Bool := x.g.any (·.name == f)
def isOn (x : CeSeen) (w : String) (about : String := "") : Bool := x.m.is (fact w "" about)
/-- The indices of the bits at 1. -/
def ones (x : CeSeen) (map : String) : List Nat := ((bitsOf x.g map).filter (·.2)).map (·.1)
def setBits (x : CeSeen) (map : String) : List String := (x.ones map).map toString
def bit (x : CeSeen) (map : String) (i : Nat) : Bool := (bitsOf x.g map).any fun b => b.1 == i && b.2
def ranks (x : CeSeen) (f : String) : List String := (List.range (x.vals f).length).map toString
def groups (x : CeSeen) (f : String) : List (List CeGot) := groupsFrom f x.g
end CeSeen

def Answer.ce {k : String} (x : Answer k) : CeSeen := { name := x.act.name, m := x.m, g := ceFields x.m x.act }

/-! ## What the node knows -/

def sorted (l : List Int) : List Int := l.foldl (fun r n => r.takeWhile (· ≤ n) ++ n :: r.dropWhile (· ≤ n)) []
/-- The thing at the place `i` of a list configured with numbers, in increasing order; empty when there is none. -/
def ranked (parameter : String) (x : CeSeen) (i : Nat) : String := (((listParam x.m parameter "").map sorted).bind (·[i]?)).elim "" toString
def drbsWithDuplication := "DRB IDs with PDCP duplication and an RLC entity of this MAC entity"
def drbsWithLowImportance := "DRB IDs with discardTimerForLowImportance and an RLC entity of this MAC entity"
def pucchReports := "CSI-ReportConfigIds of type semiPersistentOnPUCCH with PUCCH resources in the BWP"
def ltmPucchReports := "LTM-CSI-ReportConfigIds of type semiPersistentOnPUCCH with PUCCH resources in the BWP"
def ltmReportList := "ltm-CSI-ReportConfigToAddModList"
def cwTwoTags := "configured with two TAGs"
/-- Two TAGs are configured for the cell that the timing advance is for: the candidate cell in the LTM Candidate Timing Advance Command, the SpCell or the cell of the Random Access procedure in the others. -/
def twoTags (x : CeSeen) : Bool := x.isOn cwTwoTags (if x.has "Candidate Config ID" then "candidate " ++ toString (x.val "Candidate Config ID" + 1) else "")
def tag2Flag (x : CeSeen) : Bool := x.isOn "told tag2-flag is true"
def sharedFeedback (x : CeSeen) : Bool := x.isOn "going to have the MSGB feedback sent with shared spectrum channel access"
def notApSet (x : CeSeen) : Bool := !x.isOn cwAperiodic
def ltmReports (x : CeSeen) : Bool := x.m.has ltmReportList
def separateTci (x : CeSeen) : Bool := x.isOn "unifiedTCI-StateType separate in the Serving Cell" (toString (x.val "Serving Cell ID"))
def jointTci (x : CeSeen) : Bool := x.isOn "unifiedTCI-StateType joint in the Serving Cell" (toString (x.val "Serving Cell ID"))
/-- CORESETs of the BWP have different values of coresetPoolIndex. -/
def twoPools (x : CeSeen) : Bool := x.isOn "more than one value of coresetPoolIndex configured in the BWP"
def twoSrsSets (x : CeSeen) : Bool := x.isOn "two SRS resource sets for codebook or non-codebook in the BWP"
def atgFr1 (x : CeSeen) : Bool := x.isOn "an air-to-ground UE in FR1"
def bfrSpCell := "SpCell"
def withTwoSets := "configured with two BFD-RS sets"
/-- The Serving Cells with two BFD-RS sets whose bit is 1 in a BFR MAC CE: the SpCell, then the SCells by ServCellIndex. -/
def twoSetCells (x : CeSeen) : List String := ((if x.val "SP" == 1 then [bfrSpCell] else []) ++ x.setBits "C").filter (x.isOn withTwoSets ·)

/-! ## The tables -/

/-- A field that carries a number: the quantity known is its value plus `plus`. The groups of fields that start with `start` (with the field itself when it is empty) are about the `owners`, one after the other (about their ranks when it is not given). `when`: the field has this meaning only then.
From: 38.321 6.1.3 -/
structure CeNumber where
  ces : List String
  field : String
  what : String
  plus : Int := 0
  start : String := ""
  owners : CeSeen → List String := fun x => x.ranks (if start == "" then field else start)
  when : CeSeen → Bool := fun _ => true

/-- A field whose values stand for words; the rest as for a number.
From: 38.321 6.1.3 -/
structure CeWord where
  ces : List String
  field : String
  what : String
  words : List (String × Nat)
  start : String := ""
  owners : CeSeen → List String := fun x => x.ranks (if start == "" then field else start)
  when : CeSeen → Bool := fun _ => true

/-- A bitmap: each bit says `one` or `zero` of its `owner`, the thing of its index when it is not given. A bit without owner says nothing.
From: 38.321 6.1.3 -/
structure CeBitmap where
  ces : List String
  map : String
  what : String
  one : String
  zero : String
  owner : CeSeen → Nat → String := fun _ i => toString i

/-- The fields that carry a number. -/
def ceNumberRows : List CeNumber := [
  { ces := ["Short BSR", "Short Truncated BSR", "Extended Short BSR", "Extended Short Truncated BSR"], field := "LCG ID", what := "LCG whose buffer status is reported" },
  { ces := ["C-RNTI"], field := "C-RNTI", what := "C-RNTI of the MAC entity" },
  { ces := ["UE Contention Resolution Identity", "successRAR"], field := "UE Contention Resolution Identity", what := "first 48 bits of the UL CCCH SDU, as a number" },
  { ces := ["Timing Advance Command"], field := "TAG ID", what := "TAG that the command is for" },
  { ces := ["Timing Advance Command", "Absolute Timing Advance Command", "LTM Candidate Timing Advance Command", "MAC RAR", "fallbackRAR", "successRAR"], field := "Timing Advance Command", what := "index T_A of the timing adjustment to apply" },
  { ces := ["LTM Candidate Timing Advance Command"], field := "Candidate Config ID", what := "ltm-CandidateId of the candidate configuration", plus := 1 },
  { ces := ["MAC RAR", "fallbackRAR"], field := "UL Grant", what := "uplink grant of the response, as a number" },
  { ces := ["MAC RAR", "fallbackRAR"], field := "Temporary C-RNTI", what := "temporary identity for use during Random Access" },
  { ces := ["successRAR"], field := "C-RNTI", what := "identity for use once Random Access is complete" },
  { ces := ["successRAR"], field := "ChannelAccess-CPext", what := "channel access type and CP extension of the PUCCH for MSGB feedback, as coded in 38.213", when := sharedFeedback },
  { ces := ["successRAR"], field := "TPC", what := "TPC command of the PUCCH for MSGB feedback, as coded in 38.213" },
  { ces := ["successRAR"], field := "HARQ Feedback Timing Indicator", what := "PDSCH-to-HARQ feedback timing of MSGB, as coded in 38.213" },
  { ces := ["successRAR"], field := "PUCCH Resource Indicator", what := "PUCCH resource of MSGB feedback, as coded in 38.213" },
  { ces := ["SP CSI-RS/CSI-IM Resource Set Activation/Deactivation", "Aperiodic CSI Trigger State Subselection", "TCI States Activation/Deactivation for UE-specific PDSCH", "TCI State Indication for UE-specific PDCCH", "SP CSI reporting on PUCCH Activation/Deactivation", "PUCCH spatial relation Activation/Deactivation", "SP ZP CSI-RS Resource Set Activation/Deactivation", "Provided Guard Symbols", "Desired Guard Symbols", "Enhanced TCI States Activation/Deactivation for UE-specific PDSCH", "Enhanced PUCCH Spatial Relation Activation/Deactivation", "SRS Pathloss Reference RS Update", "PUSCH Pathloss Reference RS Update", "Provided Guard Symbols for Case-6 timing", "Desired Guard Symbols for Case-6 timing", "Provided Guard Symbols for Case-7 timing", "Desired Guard Symbols for Case-7 timing", "PPW Activation/Deactivation Command", "Enhanced TCI States Indication for UE-specific PDCCH", "PUCCH spatial relation Activation/Deactivation for multiple TRP PUCCH repetition", "PUCCH Power Control Set Update for multiple TRP PUCCH repetition", "Unified TCI States Activation/Deactivation", "BFD-RS Indication", "Enhanced Unified TCI States Activation/Deactivation MAC CE for Joint TCI States", "Enhanced Unified TCI States Activation/Deactivation MAC CE for Separate TCI States", "Cross-RRH TCI State Indication for UE-specific PDCCH", "Enhanced SP CSI reporting on PUCCH Activation/Deactivation", "Pathloss Offset Update", "SP CLI Measurement Resource Set Activation/Deactivation"], field := "Serving Cell ID", what := "ServCellIndex of the cell that the MAC CE is for" },
  { ces := ["SP CSI-RS/CSI-IM Resource Set Activation/Deactivation", "Aperiodic CSI Trigger State Subselection", "TCI States Activation/Deactivation for UE-specific PDSCH", "SP ZP CSI-RS Resource Set Activation/Deactivation", "Enhanced TCI States Activation/Deactivation for UE-specific PDSCH", "BFD-RS Indication", "SP CLI Measurement Resource Set Activation/Deactivation"], field := "BWP ID", what := "DCI bandwidth part indicator codepoint of the DL BWP concerned" },
  { ces := ["SP CSI reporting on PUCCH Activation/Deactivation", "Enhanced SP CSI reporting on PUCCH Activation/Deactivation", "PUCCH spatial relation Activation/Deactivation", "PUCCH spatial relation Activation/Deactivation for multiple TRP PUCCH repetition", "Enhanced PUCCH Spatial Relation Activation/Deactivation", "SRS Pathloss Reference RS Update", "PUSCH Pathloss Reference RS Update", "PUCCH Power Control Set Update for multiple TRP PUCCH repetition"], field := "BWP ID", what := "DCI bandwidth part indicator codepoint of the UL BWP concerned" },
  { ces := ["Unified TCI States Activation/Deactivation", "Enhanced Unified TCI States Activation/Deactivation MAC CE for Joint TCI States", "Enhanced Unified TCI States Activation/Deactivation MAC CE for Separate TCI States"], field := "DL BWP ID", what := "DCI bandwidth part indicator codepoint of the DL BWP concerned" },
  { ces := ["Unified TCI States Activation/Deactivation", "Enhanced Unified TCI States Activation/Deactivation MAC CE for Separate TCI States"], field := "UL BWP ID", what := "DCI bandwidth part indicator codepoint of the UL BWP concerned", when := separateTci },
  { ces := ["SP CSI-RS/CSI-IM Resource Set Activation/Deactivation"], field := "SP CSI-RS resource set ID", what := "NZP-CSI-RS-ResourceSetId of the set" },
  { ces := ["SP CSI-RS/CSI-IM Resource Set Activation/Deactivation"], field := "SP CSI-IM resource set ID", what := "CSI-IM-ResourceSetId of the set" },
  { ces := ["SP CSI-RS/CSI-IM Resource Set Activation/Deactivation", "SP CLI Measurement Resource Set Activation/Deactivation"], field := "TCI State ID", what := "TCI-StateId for the resource of this rank in the set" },
  { ces := ["SP CSI-RS/CSI-IM Resource Set Activation/Deactivation for Candidate Cell"], field := "CSI Resource Configuration ID1", what := "LTM-CSI-ResourceConfigId with the SP CSI-RS set" },
  { ces := ["SP CSI-RS/CSI-IM Resource Set Activation/Deactivation for Candidate Cell"], field := "CSI Resource Configuration ID2", what := "LTM-CSI-ResourceConfigId with the SP CSI-IM set" },
  { ces := ["SP CSI-RS/CSI-IM Resource Set Activation/Deactivation for Candidate Cell"], field := "TCI State ID", what := "TCI-StateId for the resource of this rank in the set" },
  { ces := ["TCI States Activation/Deactivation for UE-specific PDSCH", "Unified TCI States Activation/Deactivation"], field := "CORESET Pool ID", what := "coresetPoolIndex that the MAC CE is for", when := twoPools },
  { ces := ["TCI State Indication for UE-specific PDCCH", "Enhanced TCI States Indication for UE-specific PDCCH", "Cross-RRH TCI State Indication for UE-specific PDCCH"], field := "CORESET ID", what := "ControlResourceSetId of the CORESET" },
  { ces := ["TCI State Indication for UE-specific PDCCH", "Enhanced TCI States Indication for UE-specific PDCCH", "Cross-RRH TCI State Indication for UE-specific PDCCH"], field := "TCI State ID", what := "TCI-StateId for the CORESET, by rank" },
  { ces := ["SP SRS Activation/Deactivation", "Enhanced SP/AP SRS Spatial Relation Indication", "SP/AP SRS TCI State Indication"], field := "SRS Resource Set's Cell ID", what := "ServCellIndex of the cell of the SRS resource set" },
  { ces := ["SP SRS Activation/Deactivation", "Enhanced SP/AP SRS Spatial Relation Indication", "SP/AP SRS TCI State Indication"], field := "SRS Resource Set's BWP ID", what := "DCI bandwidth part indicator codepoint of the UL BWP concerned" },
  { ces := ["SP SRS Activation/Deactivation"], field := "SP SRS Resource Set ID", what := "SRS-ResourceSetId of the set" },
  { ces := ["Enhanced SP/AP SRS Spatial Relation Indication", "SP/AP SRS TCI State Indication", "SRS Pathloss Reference RS Update"], field := "SRS Resource Set ID", what := "SRS-ResourceSetId of the set" },
  { ces := ["SP SRS Activation/Deactivation"], field := "Resource Serving Cell ID", what := "ServCellIndex of the cell of the relation resource, by rank" },
  { ces := ["SP SRS Activation/Deactivation"], field := "Resource BWP ID", what := "bandwidth part indicator codepoint of the relation resource, by rank" },
  { ces := ["Enhanced SP/AP SRS Spatial Relation Indication", "Serving Cell Set based SRS Spatial Relation Indication"], field := "Resource Serving Cell ID", what := "ServCellIndex of the cell of the relation resource, by rank", when := fun x => x.val "C" == 1 },
  { ces := ["Enhanced SP/AP SRS Spatial Relation Indication", "Serving Cell Set based SRS Spatial Relation Indication"], field := "Resource BWP ID", what := "bandwidth part indicator codepoint of the relation resource, by rank", when := fun x => x.val "C" == 1 },
  { ces := ["PUCCH spatial relation Activation/Deactivation", "PUCCH spatial relation Activation/Deactivation for multiple TRP PUCCH repetition", "Enhanced PUCCH Spatial Relation Activation/Deactivation", "PUCCH Power Control Set Update for multiple TRP PUCCH repetition"], field := "PUCCH Resource ID", what := "PUCCH-ResourceId, by rank" },
  { ces := ["Enhanced PUCCH Spatial Relation Activation/Deactivation"], field := "Spatial Relation Info ID", what := "PUCCH-SpatialRelationInfoId for the PUCCH resource, by rank", plus := 1 },
  { ces := ["PUCCH spatial relation Activation/Deactivation for multiple TRP PUCCH repetition"], field := "Spatial Relation Info ID", what := "PUCCH-SpatialRelationInfoId for the PUCCH resource, by rank", plus := 1 },
  { ces := ["PUCCH Power Control Set Update for multiple TRP PUCCH repetition"], field := "Power Control Set ID0", what := "first PUCCH-PowerControlSetInfoId for the PUCCH resource, by rank" },
  { ces := ["PUCCH Power Control Set Update for multiple TRP PUCCH repetition"], field := "Power Control Set ID1", what := "second PUCCH-PowerControlSetInfoId for the PUCCH resource, by rank", start := "C", owners := fun x => x.ranks "C", when := fun _ => true },
  { ces := ["SP ZP CSI-RS Resource Set Activation/Deactivation"], field := "SP ZP CSI-RS resource set ID", what := "index of the SP ZP CSI-RS resource set" },
  { ces := ["Recommended bit rate", "Recommended bit rate query"], field := "LCID", what := "LCID of the logical channel concerned" },
  { ces := ["Timing Delta"], field := "Tdelta", what := "T_delta" },
  { ces := ["SRS Pathloss Reference RS Update"], field := "Pathloss Reference RS ID", what := "srs-PathlossReferenceRS-Id for the set" },
  { ces := ["PUSCH Pathloss Reference RS Update"], field := "PUSCH Pathloss Reference RS ID", what := "PUSCH-PathlossReferenceRS-Id to set" },
  { ces := ["PUSCH Pathloss Reference RS Update"], field := "SRI ID", what := "sri-PUSCH-PowerControlId to update, by rank" },
  { ces := ["Serving Cell Set based SRS Spatial Relation Indication", "Serving Cell Set based SRS TCI State Indication"], field := "SRS Resource's Cell ID", what := "ServCellIndex of the cell of the SRS resource" },
  { ces := ["Serving Cell Set based SRS Spatial Relation Indication", "Serving Cell Set based SRS TCI State Indication"], field := "SRS Resource's BWP ID", what := "DCI bandwidth part indicator codepoint of the UL BWP concerned" },
  { ces := ["Serving Cell Set based SRS Spatial Relation Indication", "Serving Cell Set based SRS TCI State Indication"], field := "SRS Resource ID", what := "SRS-ResourceId, by rank" },
  { ces := ["Duplication RLC Activation/Deactivation"], field := "DRB ID", what := "DRB identity" },
  { ces := ["SL-BSR", "Truncated SL-BSR", "SL-PRS Resource Request"], field := "Destination Index", what := "rank of the destination in the lists reported to RRC, from 0, by entry" },
  { ces := ["SL-BSR", "Truncated SL-BSR"], field := "LCG ID", what := "LCG of the entry" },
  { ces := ["Sidelink CSI Reporting"], field := "RI", what := "rank of the rank indicator among the allowed values, from 0" },
  { ces := ["Sidelink CSI Reporting"], field := "CQI", what := "channel quality indicator for sidelink" },
  { ces := ["SP Positioning SRS Activation/Deactivation"], field := "Positioning SRS Resource Set's Cell ID", what := "ServCellIndex of the cell of the SRS resource set" },
  { ces := ["SP Positioning SRS Activation/Deactivation"], field := "Positioning SRS Resource Set's BWP ID", what := "DCI bandwidth part indicator codepoint of the UL BWP concerned" },
  { ces := ["SP Positioning SRS Activation/Deactivation"], field := "Positioning SRS Resource Set ID", what := "SRS-PosResourceSetId of the set" },
  { ces := ["SP Positioning SRS Activation/Deactivation", "Aggregated SP Positioning SRS Activation/Deactivation"], field := "NZP CSI-RS Resource ID", what := "NZP-CSI-RS-ResourceId of the relation, by rank", start := "F0", owners := fun x => x.ranks "F0" },
  { ces := ["SP Positioning SRS Activation/Deactivation", "Aggregated SP Positioning SRS Activation/Deactivation"], field := "SSB index", what := "SSB-Index of the relation, by rank", start := "F0", owners := fun x => x.ranks "F0" },
  { ces := ["SP Positioning SRS Activation/Deactivation", "Aggregated SP Positioning SRS Activation/Deactivation"], field := "PCI", what := "PhysCellId of the SSB of the relation, by rank", start := "F0", owners := fun x => x.ranks "F0" },
  { ces := ["SP Positioning SRS Activation/Deactivation", "Aggregated SP Positioning SRS Activation/Deactivation"], field := "DL-PRS Resource Set ID", what := "nr-DL-PRS-ResourceSetID of the relation, by rank", start := "F0", owners := fun x => x.ranks "F0" },
  { ces := ["SP Positioning SRS Activation/Deactivation", "Aggregated SP Positioning SRS Activation/Deactivation"], field := "DL-PRS Resource ID", what := "nr-DL-PRS-ResourceID of the relation, by rank", start := "F0", owners := fun x => x.ranks "F0" },
  { ces := ["SP Positioning SRS Activation/Deactivation", "Aggregated SP Positioning SRS Activation/Deactivation"], field := "DL-PRS ID", what := "dl-PRS-ID of the relation, by rank", start := "F0", owners := fun x => x.ranks "F0" },
  { ces := ["SP Positioning SRS Activation/Deactivation", "Aggregated SP Positioning SRS Activation/Deactivation"], field := "Resource Serving Cell ID", what := "ServCellIndex of the cell of the relation resource, by rank", start := "F0", owners := fun x => x.ranks "F0" },
  { ces := ["SP Positioning SRS Activation/Deactivation", "Aggregated SP Positioning SRS Activation/Deactivation"], field := "Resource BWP ID", what := "bandwidth part indicator codepoint of the relation resource, by rank", start := "F0", owners := fun x => x.ranks "F0" },
  { ces := ["Aggregated SP Positioning SRS Activation/Deactivation"], field := "Positioning SRS Aggregation ID", what := "place of the combination of linked sets in its list, from 0" },
  { ces := ["Positioning Measurement Gap Activation/Deactivation Request", "Positioning Measurement Gap Activation/Deactivation Command"], field := "Positioning MG ID", what := "identifier of the positioning measurement gap" },
  { ces := ["PPW Activation/Deactivation Command"], field := "PPW ID", what := "rank of the PPW by dl-PPW-ID on the active DL BWP, from 0, by entry" },
  { ces := ["PPW Activation/Deactivation Command"], field := "numEntry", what := "number of PPW entries", plus := 2 },
  { ces := ["Enhanced Unified TCI States Activation/Deactivation MAC CE for Joint TCI States", "Enhanced Unified TCI States Activation/Deactivation MAC CE for Separate TCI States", "Unified TCI States Activation/Deactivation", "Candidate Cell TCI States Activation/Deactivation"], field := "TCI state ID", what := "TCI-StateId or TCI-UL-StateId, by rank" },
  { ces := ["Enhanced SCell Activation/Deactivation (one octet Ci)", "Enhanced SCell Activation/Deactivation (four octets Ci)"], field := "TRS ID", what := "scellActivationRS-Id for the SCell with this SCellIndex, 0 for no TRS", owners := fun x => x.setBits "C" },
  { ces := ["Differential Koffset"], field := "Differential Koffset", what := "differential K_offset, in slots of 15 kHz" },
  { ces := ["SP/AP SRS TCI State Indication", "Serving Cell Set based SRS TCI State Indication"], field := "TCI State Serving Cell ID", what := "ServCellIndex of the cell of the TCI state, by rank", when := fun x => x.val "C" == 1 },
  { ces := ["SP/AP SRS TCI State Indication", "Serving Cell Set based SRS TCI State Indication"], field := "TCI State BWP ID", what := "bandwidth part indicator codepoint of the TCI state, by rank", when := fun x => x.val "C" == 1 },
  { ces := ["SP/AP SRS TCI State Indication", "Serving Cell Set based SRS TCI State Indication"], field := "TCI State ID", what := "TCI-StateId or TCI-UL-StateId, by rank" },
  { ces := ["Child IAB-DU Restricted Beam Indication", "IAB-MT Recommended Beam Indication", "DL TX Power Adjustment", "Desired DL TX Power Adjustment", "Desired IAB-MT PSD range", "Timing Case Indication"], field := "Resource Configuration ID", what := "iab-ResourceConfigID of the configuration that applies" },
  { ces := ["Child IAB-DU Restricted Beam Indication"], field := "Number of child IAB-DU beams", what := "number of restricted child IAB-DU beams" },
  { ces := ["IAB-MT Recommended Beam Indication"], field := "Number of IAB-MT beams", what := "number of recommended IAB-MT beams" },
  { ces := ["Child IAB-DU Restricted Beam Indication"], field := "Number of cell configurations ID", what := "number of cell configurations of the beam, by rank", start := "IAB-DU restricted beams type ID", owners := fun x => x.ranks "IAB-DU restricted beams type ID" },
  { ces := ["Child IAB-DU Restricted Beam Indication"], field := "Number of associated IAB-MT beams ID", what := "number of IAB-MT beams associated with the beam, by rank", start := "IAB-DU restricted beams type ID", owners := fun x => x.ranks "IAB-DU restricted beams type ID" },
  { ces := ["Child IAB-DU Restricted Beam Indication", "IAB-MT Recommended Beam Indication", "DL TX Power Adjustment", "Desired DL TX Power Adjustment", "Desired IAB-MT PSD range"], field := "IAB-MT Resource set ID", what := "identity of the IAB-MT beam, by rank" },
  { ces := ["Child IAB-DU Restricted Beam Indication"], field := "Child IAB-DU Resource set ID", what := "identity of the restricted beam with its STC index if any, by rank" },
  { ces := ["IAB-MT Recommended Beam Indication"], field := "Number of cell configurations ID", what := "number of cell configurations of the beam, by rank", start := "IAB-MT beam type ID", owners := fun x => x.ranks "IAB-MT beam type ID" },
  { ces := ["Child IAB-DU Restricted Beam Indication", "IAB-MT Recommended Beam Indication"], field := "DU cell", what := "IAB-DU cell of the cell information, by rank", start := "Cell info type ID", owners := fun x => x.ranks "Cell info type ID" },
  { ces := ["Child IAB-DU Restricted Beam Indication", "IAB-MT Recommended Beam Indication"], field := "MT CC", what := "ServCellIndex of the IAB-MT cell of the cell information, by rank", start := "Cell info type ID", owners := fun x => x.ranks "Cell info type ID" },
  { ces := ["Child IAB-DU Restricted Beam Indication", "IAB-MT Recommended Beam Indication"], field := "Multiplexing mode", what := "multiplexing mode of 38.473 for the cell information, by rank", start := "Cell info type ID", owners := fun x => x.ranks "Cell info type ID" },
  { ces := ["DL TX Power Adjustment", "Desired DL TX Power Adjustment", "Desired IAB-MT PSD range"], field := "DU cell", what := "IAB-DU cell of the cell information, by rank" },
  { ces := ["DL TX Power Adjustment", "Desired DL TX Power Adjustment", "Desired IAB-MT PSD range"], field := "MT CC", what := "ServCellIndex of the IAB-MT cell of the cell information, by rank" },
  { ces := ["DL TX Power Adjustment", "Desired DL TX Power Adjustment", "Desired IAB-MT PSD range"], field := "Multiplexing mode", what := "multiplexing mode of 38.473 for the cell information, by rank" },
  { ces := ["DL TX Power Adjustment", "Desired DL TX Power Adjustment"], field := "DL Tx Power adjustment", what := "DL TX power adjustment in dB", plus := -15 },
  { ces := ["DL TX Power Adjustment", "Desired DL TX Power Adjustment"], field := "Reference CSI-RS ID", what := "NZP-CSI-RS-ResourceId of reference for the power adjustment" },
  { ces := ["DL TX Power Adjustment", "Desired DL TX Power Adjustment"], field := "Number of IAB-MT DL beams", what := "number of IAB-MT beams in the MAC CE" },
  { ces := ["Desired IAB-MT PSD range"], field := "Number of IAB-MT UL beams", what := "number of IAB-MT beams in the MAC CE" },
  { ces := ["Desired IAB-MT PSD range"], field := "Offset", what := "offset of the desired PSD range in dB" },
  { ces := ["Desired IAB-MT PSD range"], field := "Pmax", what := "maximum of the desired PSD range in dBm", plus := -60 },
  { ces := ["NCR Downlink Backhaul Link Beam Indication"], field := "Downlink TCI state ID", what := "TCI-StateId of the downlink beam of the backhaul link" },
  { ces := ["NCR Uplink Backhaul Link Beam Indication"], field := "Uplink TCI state ID or SRS Resource ID", what := "identity of the uplink beam of the backhaul link" },
  { ces := ["NCR Access Link Beam Indication"], field := "Resource set ID", what := "identity of the list of semi-persistent forwarding resources" },
  { ces := ["NCR Access Link Beam Indication"], field := "Beam index ID", what := "beam index for the forwarding resource of this rank" },
  { ces := ["SL-PRS Resource Request"], field := "SL-PRS priority", what := "priority of the pending SL-PRS transmission, by entry" },
  { ces := ["SL-PRS Resource Request"], field := "SL-PRS Bandwidth", what := "place of the minimum bandwidth among the values of sl-PRS-Bandwidth, from 0, by entry" },
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], field := "Target Configuration ID", what := "ltm-CandidateId of the target configuration", plus := 1 },
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], field := "Timing Advance Command", what := "index T_A for the target cell, 4095 when no valid one is available" },
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], field := "TCI state ID", what := "TCI-StateId for the target cell" },
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], field := "UL TCI state ID", what := "TCI-UL-StateId for the target cell" },
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], field := "Random Access Preamble index", what := "preamble of the contention-free Random Access resources" },
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], field := "SS/PBCH index", what := "SSB that gives the RACH occasion" },
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], field := "PRACH Mask index", what := "PRACH mask index of the contention-free Random Access resources" },
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], field := "SR Configuration ID", what := "schedulingRequestId of the SR configuration for SRB1" },
  { ces := ["Enhanced LTM Cell Switch Command"], field := "NCC value", what := "NextHopChainingCount for the update of the gNB key" },
  { ces := ["Candidate Cell TCI States Activation/Deactivation"], field := "Candidate Cell ID", what := "ltm-CandidateId of the cell that the MAC CE is for", plus := 1 },
  { ces := ["Event Triggered L1 Measurement Report", "Truncated Event Triggered L1 Measurement Report"], field := "Report ID", what := "ltm-CSI-ReportConfigId of the report" },
  { ces := ["Event Triggered L1 Measurement Report", "Truncated Event Triggered L1 Measurement Report"], field := "RSRP", what := "measured quantity of the first beam, as coded in 38.133" },
  { ces := ["Event Triggered L1 Measurement Report", "Truncated Event Triggered L1 Measurement Report"], field := "RSRPserving", what := "measured quantity of the current RS of the serving cell, as coded in 38.133" },
  { ces := ["Event Triggered L1 Measurement Report", "Truncated Event Triggered L1 Measurement Report"], field := "DiffRSRP", what := "differential measured quantity of the beam of this rank, as coded in 38.133", owners := fun _ => (List.range 64).map fun i => toString (i + 1) },
  { ces := ["Pathloss Offset Update"], field := "BWP ID", what := "DCI bandwidth part indicator codepoint of the DL BWP concerned", when := jointTci },
  { ces := ["Pathloss Offset Update"], field := "BWP ID", what := "DCI bandwidth part indicator codepoint of the UL BWP concerned", when := separateTci },
  { ces := ["Pathloss Offset Update"], field := "TCI state ID", what := "TCI-StateId or TCI-UL-StateId, by rank" },
  { ces := ["SP CLI Measurement Resource Set Activation/Deactivation"], field := "SP CLI measurement resource set ID", what := "identifier of the SP CLI measurement resource set" },
  { ces := ["On-demand SSB Activation/Deactivation (one octet Ci)", "On-demand SSB Activation/Deactivation (four octets Ci)"], field := "ConfigIndex", what := "on-demand SSB configuration index for the SCell with this SCellIndex", owners := fun x => x.setBits "C" },
  { ces := ["Provided Guard Symbols", "Desired Guard Symbols"], field := "NmbGS1", what := "guard symbols for the switching scenario of number 1" },
  { ces := ["Provided Guard Symbols", "Desired Guard Symbols"], field := "NmbGS2", what := "guard symbols for the switching scenario of number 2" },
  { ces := ["Provided Guard Symbols", "Desired Guard Symbols"], field := "NmbGS3", what := "guard symbols for the switching scenario of number 3" },
  { ces := ["Provided Guard Symbols", "Desired Guard Symbols"], field := "NmbGS4", what := "guard symbols for the switching scenario of number 4" },
  { ces := ["Provided Guard Symbols", "Desired Guard Symbols"], field := "NmbGS5", what := "guard symbols for the switching scenario of number 5" },
  { ces := ["Provided Guard Symbols", "Desired Guard Symbols"], field := "NmbGS6", what := "guard symbols for the switching scenario of number 6" },
  { ces := ["Provided Guard Symbols", "Desired Guard Symbols"], field := "NmbGS7", what := "guard symbols for the switching scenario of number 7" },
  { ces := ["Provided Guard Symbols", "Desired Guard Symbols"], field := "NmbGS8", what := "guard symbols for the switching scenario of number 8" },
  { ces := ["Provided Guard Symbols for Case-6 timing", "Desired Guard Symbols for Case-6 timing"], field := "NmbGS9", what := "guard symbols for the switching scenario of number 9" },
  { ces := ["Provided Guard Symbols for Case-6 timing", "Desired Guard Symbols for Case-6 timing"], field := "NmbGS10", what := "guard symbols for the switching scenario of number 10" },
  { ces := ["Provided Guard Symbols for Case-6 timing", "Desired Guard Symbols for Case-6 timing"], field := "NmbGS13", what := "guard symbols for the switching scenario of number 13" },
  { ces := ["Provided Guard Symbols for Case-6 timing", "Desired Guard Symbols for Case-6 timing"], field := "NmbGS14", what := "guard symbols for the switching scenario of number 14" },
  { ces := ["Provided Guard Symbols for Case-7 timing", "Desired Guard Symbols for Case-7 timing"], field := "NmbGS11", what := "guard symbols for the switching scenario of number 11" },
  { ces := ["Provided Guard Symbols for Case-7 timing", "Desired Guard Symbols for Case-7 timing"], field := "NmbGS12", what := "guard symbols for the switching scenario of number 12" },
  { ces := ["Provided Guard Symbols for Case-7 timing", "Desired Guard Symbols for Case-7 timing"], field := "NmbGS15", what := "guard symbols for the switching scenario of number 15" },
  { ces := ["Provided Guard Symbols for Case-7 timing", "Desired Guard Symbols for Case-7 timing"], field := "NmbGS16", what := "guard symbols for the switching scenario of number 16" },
  { ces := ["Sidelink Inter-UE Coordination Information", "Enhanced Sidelink Inter-UE Coordination Information"], field := "RT", what := "codepoint of the SCI format 2-C field Resource set type, by rank" },
  { ces := ["Sidelink Inter-UE Coordination Information", "Enhanced Sidelink Inter-UE Coordination Information"], field := "RSL", what := "codepoint of the SCI format 2-C field Reference slot location, by rank" },
  { ces := ["Sidelink Inter-UE Coordination Information", "Enhanced Sidelink Inter-UE Coordination Information"], field := "LSI", what := "codepoint of the SCI format 2-C field Lowest subChannel indices, by rank" },
  { ces := ["Enhanced Sidelink Inter-UE Coordination Information"], field := "LRI", what := "codepoint of the SCI format 2-C field Lowest RB set indices, by rank" },
  { ces := ["Sidelink Inter-UE Coordination Information", "Enhanced Sidelink Inter-UE Coordination Information"], field := "RC", what := "codepoint of the SCI format 2-C field Resource combinations, by rank" },
  { ces := ["Sidelink Inter-UE Coordination Information", "Enhanced Sidelink Inter-UE Coordination Information"], field := "First resource location", what := "codepoint of the SCI format 2-C field First resource location, by rank" },
  { ces := ["Sidelink Inter-UE Coordination Request", "Enhanced Sidelink Inter-UE Coordination Request"], field := "RT", what := "codepoint of the SCI format 2-C field Resource set type, by rank" },
  { ces := ["Sidelink Inter-UE Coordination Request", "Enhanced Sidelink Inter-UE Coordination Request"], field := "RP", what := "codepoint of the SCI format 2-C field Resource reservation period, by rank" },
  { ces := ["Sidelink Inter-UE Coordination Request", "Enhanced Sidelink Inter-UE Coordination Request"], field := "Priority", what := "codepoint of the SCI format 2-C field Priority, by rank" },
  { ces := ["Sidelink Inter-UE Coordination Request", "Enhanced Sidelink Inter-UE Coordination Request"], field := "RSWL", what := "codepoint of the SCI format 2-C field Resource selection window location, by rank" },
  { ces := ["Sidelink Inter-UE Coordination Request", "Enhanced Sidelink Inter-UE Coordination Request"], field := "Number of Subchannel", what := "codepoint of the SCI format 2-C field Number of subchannels, by rank" },
  { ces := ["Enhanced Sidelink Inter-UE Coordination Request"], field := "Number of RB Set", what := "codepoint of the SCI format 2-C field Number of RB sets, by rank" },
  { ces := ["Timing Advance Report"], field := "Timing Advance", what := "least number of 15 kHz slots not below the Timing Advance", when := fun x => !atgFr1 x },
  { ces := ["Timing Advance Report"], field := "Timing Advance", what := "least number of symbols of the active BWP not below the Timing Advance", when := atgFr1 }]

/-- The fields whose values stand for words. -/
def ceWordRows : List CeWord := [
  { ces := ["LTM Candidate Timing Advance Command"], field := "TI", what := "TAG of the cell that the command is for", words := [("tag2-Id", 0), ("tag-Id", 1)], when := twoTags },
  { ces := ["Absolute Timing Advance Command", "MAC RAR", "fallbackRAR"], field := "TI", what := "TAG of the cell that the command is for", words := [("tag2-Id", 0), ("tag-Id", 1)], when := fun x => twoTags x && tag2Flag x },
  { ces := ["Absolute Timing Advance Command", "MAC RAR", "fallbackRAR"], field := "TI", what := "TAG of the cell that the command is for", words := [("tag-Id", 0), ("tag2-Id", 1)], when := fun x => twoTags x && !tag2Flag x },
  { ces := ["SP CSI-RS/CSI-IM Resource Set Activation/Deactivation", "SP CSI-RS/CSI-IM Resource Set Activation/Deactivation for Candidate Cell", "SP SRS Activation/Deactivation", "SP ZP CSI-RS Resource Set Activation/Deactivation", "Enhanced SP/AP SRS Spatial Relation Indication", "SP Positioning SRS Activation/Deactivation", "SP/AP SRS TCI State Indication", "NCR Access Link Beam Indication", "SP CLI Measurement Resource Set Activation/Deactivation"], field := "A/D", what := "order for the indicated resource set", words := [("activate", 1), ("deactivate", 0)], when := notApSet },
  { ces := ["Cross-RRH TCI State Indication for UE-specific PDCCH"], field := "Cross RRH Indicator", what := "timing adjustment after the TCI state switch", words := [("one shot large", 1), ("gradual", 0)] },
  { ces := ["SP CSI reporting on PUCCH Activation/Deactivation"], field := "L", what := "kind of the SP CSI report configurations", words := [("LTM", 1), ("not LTM", 0)], when := ltmReports },
  { ces := ["SP SRS Activation/Deactivation", "Enhanced SP/AP SRS Spatial Relation Indication", "SP/AP SRS TCI State Indication", "SP Positioning SRS Activation/Deactivation"], field := "SUL", what := "carrier that the MAC CE is for", words := [("SUL", 1), ("NUL", 0)] },
  { ces := ["PUCCH spatial relation Activation/Deactivation for multiple TRP PUCCH repetition"], field := "C", what := "number of spatial relations for the PUCCH resource, by rank", words := [("two", 1), ("one", 0)] },
  { ces := ["PUCCH Power Control Set Update for multiple TRP PUCCH repetition"], field := "C", what := "number of power control sets for the PUCCH resource, by rank", words := [("two", 1), ("one", 0)] },
  { ces := ["Recommended bit rate", "Recommended bit rate query"], field := "UL/DL", what := "direction that the bit rate is for", words := [("downlink", 0), ("uplink", 1)] },
  { ces := ["Recommended bit rate", "Recommended bit rate query"], field := "X", what := "multiplication of the bit rate by bitRateMultiplier", words := [("yes", 1), ("no", 0)], when := fun x => x.m.has "bitRateMultiplier" (toString (x.val "LCID")) },
  { ces := ["Provided Guard Symbols", "Provided Guard Symbols for Case-6 timing", "Provided Guard Symbols for Case-7 timing", "Desired Guard Symbols", "Desired Guard Symbols for Case-6 timing", "Desired Guard Symbols for Case-7 timing"], field := "SCS", what := "subcarrier spacing of reference for the guard symbols", words := [("15 kHz", 0), ("30 kHz", 1), ("60 kHz", 2), ("120 kHz", 3)] },
  { ces := ["PUSCH Pathloss Reference RS Update"], field := "T", what := "SRS resource set of the SRI IDs", words := [("first", 0), ("second", 1)], when := twoSrsSets },
  { ces := ["SP Positioning SRS Activation/Deactivation", "Aggregated SP Positioning SRS Activation/Deactivation"], field := "F0", what := "resource that gives the spatial relation, by rank", words := [("NZP CSI-RS", 0), ("SSB", 1), ("SRS", 2), ("DL-PRS", 3)] },
  { ces := ["SP Positioning SRS Activation/Deactivation", "Aggregated SP Positioning SRS Activation/Deactivation"], field := "F1", what := "kind of the SRS resource of the relation, by rank", words := [("SRS-ResourceId", 0), ("SRS-PosResourceId", 1)], start := "F0", owners := fun x => x.ranks "F0" },
  { ces := ["Aggregated SP Positioning SRS Activation/Deactivation"], field := "C1", what := "order for the first linked set", words := [("activate", 1), ("deactivate", 0)] },
  { ces := ["Aggregated SP Positioning SRS Activation/Deactivation"], field := "C2", what := "order for the second linked set", words := [("activate", 1), ("deactivate", 0)] },
  { ces := ["Aggregated SP Positioning SRS Activation/Deactivation"], field := "C3", what := "order for the third linked set", words := [("activate", 1), ("deactivate", 0)] },
  { ces := ["Positioning Measurement Gap Activation/Deactivation Request", "Positioning Measurement Gap Activation/Deactivation Command"], field := "A/D", what := "order for the positioning measurement gap", words := [("activate", 1), ("deactivate", 0)] },
  { ces := ["PPW Activation/Deactivation Command"], field := "A/D", what := "order for the PPW, by entry", words := [("activate", 1), ("deactivate", 0)] },
  { ces := ["Unified TCI States Activation/Deactivation", "Candidate Cell TCI States Activation/Deactivation"], field := "D/U", what := "kind of the TCI state, by rank", words := [("joint or downlink", 1), ("uplink", 0)] },
  { ces := ["Child IAB-DU Restricted Beam Indication"], field := "IAB-DU restricted beams type ID", what := "reference signal of the restricted beam, by rank", words := [("SSB", 0), ("SSB and STC", 1), ("CSI-RS", 3)] },
  { ces := ["Child IAB-DU Restricted Beam Indication"], field := "Associated IAB-MT's beams type ID", what := "reference signal of the IAB-MT beam, by rank", words := [("TCI state", 0), ("SSB", 1), ("CSI-RS", 2), ("SRS", 3)] },
  { ces := ["IAB-MT Recommended Beam Indication"], field := "IAB-MT beam type ID", what := "reference signal of the IAB-MT beam, by rank", words := [("TCI state", 0), ("SSB", 1), ("CSI-RS", 2), ("SRS", 3)] },
  { ces := ["DL TX Power Adjustment", "Desired DL TX Power Adjustment"], field := "IAB-MT beam type ID", what := "reference signal of the IAB-MT beam, by rank", words := [("TCI state", 0), ("SSB", 1), ("CSI-RS", 2)] },
  { ces := ["Child IAB-DU Restricted Beam Indication"], field := "Cell info type ID", what := "cells given by the cell information, by rank", words := [("IAB-MT Serving Cell and IAB-DU cell", 0), ("only IAB-DU cell", 1)] },
  { ces := ["IAB-MT Recommended Beam Indication"], field := "Cell info type ID", what := "cells given by the cell information, by rank", words := [("IAB-MT Serving Cell and IAB-DU cell", 0), ("only IAB-MT Serving Cell", 1)] },
  { ces := ["Child IAB-DU Restricted Beam Indication", "IAB-MT Recommended Beam Indication"], field := "Non-overlapping", what := "use of the multiplexing mode on non-overlapping frequency resources, by rank", words := [("yes", 1), ("no", 0)], start := "Cell info type ID", owners := fun x => x.ranks "Cell info type ID" },
  { ces := ["DL TX Power Adjustment", "Desired DL TX Power Adjustment", "Desired IAB-MT PSD range"], field := "Non-overlapping", what := "use of the multiplexing mode on non-overlapping frequency resources, by rank", words := [("yes", 1), ("no", 0)] },
  { ces := ["DL TX Power Adjustment", "Desired DL TX Power Adjustment", "Desired IAB-MT PSD range"], field := "DU resource configuration", what := "resources that the adjustment is for", words := [("FDM", 0), ("non-FDM", 1), ("FDM and non-FDM", 2)] },
  { ces := ["Timing Case Indication"], field := "Timing mode ID", what := "timing mode of the slot of this rank in slotList", words := [("Case-1", 0), ("Case-6", 1), ("Case-7", 2)] },
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], field := "RO", what := "type of the PRACH occasions", words := [("first", 0), ("second", 1)], when := fun x => x.val "C" == 1 },
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], field := "S/U", what := "carrier of the PRACH", words := [("SUL", 1), ("NUL", 0)], when := fun x => x.val "C" == 1 },
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], field := "Repetition number", what := "Msg1 repetition number", words := [("none", 0), ("2", 1), ("4", 2), ("8", 3)], when := fun x => x.val "C" == 1 },
  { ces := ["Event Triggered L1 Measurement Report", "Truncated Event Triggered L1 Measurement Report"], field := "Type", what := "list of the RS, by rank", words := [("entering", 0), ("leaving", 1), ("reported before", 2), ("none", 3)] },
  { ces := ["PUSCH Pathloss Reference RS Update"], field := "C", what := "SRI IDs in the last octet", words := [("two", 1), ("one", 0)] },
  { ces := ["NCR Access Link Beam Indication"], field := "C", what := "beam indexes in the MAC CE", words := [("present", 1), ("absent", 0)] },
  { ces := ["SP Positioning SRS Activation/Deactivation", "Aggregated SP Positioning SRS Activation/Deactivation"], field := "S", what := "spatial relations in the MAC CE", words := [("present", 1), ("absent", 0)] },
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], field := "C", what := "contention-free Random Access resources in the MAC CE", words := [("present", 1), ("absent", 0)] },
  { ces := ["LTM Cell Switch Command", "Enhanced LTM Cell Switch Command"], field := "S", what := "SR configuration in the MAC CE", words := [("present", 1), ("absent", 0)] },
  { ces := ["Single Entry PHR with assumed PUSCH"], field := "E", what := "P_CMAX for an assumed PUSCH on the PCell", words := [("reported", 1), ("not reported", 0)] },
  { ces := ["SP CSI-RS/CSI-IM Resource Set Activation/Deactivation", "SP CSI-RS/CSI-IM Resource Set Activation/Deactivation for Candidate Cell"], field := "IM", what := "optional octets that the flag announces, by rank", words := [("present", 1), ("absent", 0)] },
  { ces := ["SP SRS Activation/Deactivation", "Enhanced SP/AP SRS Spatial Relation Indication", "Serving Cell Set based SRS Spatial Relation Indication", "Serving Cell Set based SRS TCI State Indication", "SP Positioning SRS Activation/Deactivation", "Aggregated SP Positioning SRS Activation/Deactivation", "SP/AP SRS TCI State Indication", "Enhanced TCI States Activation/Deactivation for UE-specific PDSCH"], field := "C", what := "optional octets that the flag announces, by rank", words := [("present", 1), ("absent", 0)] },
  { ces := ["BFD-RS Indication"], field := "S", what := "optional octets that the flag announces, by rank", words := [("present", 1), ("absent", 0)] },
  { ces := ["SP Positioning SRS Activation/Deactivation", "Aggregated SP Positioning SRS Activation/Deactivation"], field := "PI", what := "index of the DL-PRS resource in the relation, by rank", words := [("present", 1), ("absent", 0)], start := "F0", owners := fun x => x.ranks "F0" },
  { ces := ["SP Positioning SRS Activation/Deactivation", "Aggregated SP Positioning SRS Activation/Deactivation"], field := "SI", what := "index of the SSB in the relation, by rank", words := [("present", 1), ("absent", 0)], start := "F0", owners := fun x => x.ranks "F0" },
  { ces := ["Child IAB-DU Restricted Beam Indication", "IAB-MT Recommended Beam Indication"], field := "Ci1", what := "cell configurations of the beam, by rank", words := [("present", 1), ("absent", 0)] },
  { ces := ["Child IAB-DU Restricted Beam Indication"], field := "Ci2", what := "IAB-MT beams associated with the beam, by rank", words := [("present", 1), ("absent", 0)] },
  { ces := ["Child IAB-DU Restricted Beam Indication", "IAB-MT Recommended Beam Indication"], field := "M", what := "multiplexing mode of the cell information, by rank", words := [("present", 1), ("absent", 0)] },
  { ces := ["DL TX Power Adjustment", "Desired DL TX Power Adjustment", "Desired IAB-MT PSD range"], field := "C0", what := "multiplexing mode in the MAC CE", words := [("present", 1), ("absent", 0)] },
  { ces := ["DL TX Power Adjustment", "Desired DL TX Power Adjustment", "Desired IAB-MT PSD range"], field := "C1", what := "cell information in the MAC CE", words := [("present", 1), ("absent", 0)] },
  { ces := ["DL TX Power Adjustment", "Desired DL TX Power Adjustment", "Desired IAB-MT PSD range"], field := "C2", what := "IAB-MT beams in the MAC CE", words := [("present", 1), ("absent", 0)] },
  { ces := ["BFR (one octet Ci)", "BFR (four octets Ci)", "Truncated BFR (one octet Ci)", "Truncated BFR (four octets Ci)"], field := "SP", what := "beam failure of the SpCell, told in a MAC PDU of a Random Access procedure", words := [("yes", 1), ("no", 0)] },
  { ces := ["Enhanced BFR (one octet Ci)", "Enhanced BFR (four octets Ci)", "Truncated Enhanced BFR (one octet Ci)", "Truncated Enhanced BFR (four octets Ci)"], field := "SP", what := "beam failure of the SpCell, told in a MAC PDU of a Random Access procedure", words := [("yes", 1), ("no", 0)], when := fun x => !x.isOn withTwoSets bfrSpCell },
  { ces := ["Enhanced BFR (one octet Ci)", "Enhanced BFR (four octets Ci)", "Truncated Enhanced BFR (one octet Ci)", "Truncated Enhanced BFR (four octets Ci)"], field := "SP", what := "beam failure of one BFD-RS set of the SpCell at least, with the candidate beams evaluated", words := [("yes", 1), ("no", 0)], when := fun x => x.isOn withTwoSets bfrSpCell }]

/-- The bitmaps. -/
def ceBitmapRows : List CeBitmap := [
  { ces := ["SCell Activation/Deactivation (one octet)", "SCell Activation/Deactivation (four octets)"], map := "C", what := "order for the SCell with this SCellIndex", one := "activate", zero := "deactivate" },
  { ces := ["Duplication Activation/Deactivation"], map := "D", what := "order for PDCP duplication of the DRB", one := "activate", zero := "deactivate", owner := ranked drbsWithDuplication },
  { ces := ["Aperiodic CSI Trigger State Subselection"], map := "T", what := "choice of the trigger state at this place of aperiodicTriggerStateList, from 0", one := "mapped", zero := "not mapped" },
  { ces := ["TCI States Activation/Deactivation for UE-specific PDSCH"], map := "T", what := "order for the TCI state with this TCI-StateId", one := "activate", zero := "deactivate" },
  { ces := ["SP CSI reporting on PUCCH Activation/Deactivation"], map := "S", what := "order for the SP CSI report configuration", one := "activate", zero := "deactivate", owner := fun x i => ranked (if x.val "L" == 1 then ltmPucchReports else pucchReports) x i },
  { ces := ["PUCCH spatial relation Activation/Deactivation"], map := "S", what := "order for the spatial relation with this PUCCH-SpatialRelationInfoId", one := "activate", zero := "deactivate", owner := fun _ i => toString (i + 1) },
  { ces := ["LBT failure (one octet)", "LBT failure (four octets)"], map := "C", what := "consistent LBT failure of the Serving Cell with this ServCellIndex", one := "triggered and not cancelled", zero := "none" },
  { ces := ["Multiple Entry Configured Grant Confirmation"], map := "CG", what := "PDCCH for the type 2 grant with this ConfiguredGrantConfigIndexMAC", one := "received", zero := "not received" },
  { ces := ["Duplication RLC Activation/Deactivation"], map := "RLC", what := "order for duplication in the secondary RLC entity of this rank", one := "activate", zero := "deactivate" },
  { ces := ["Sidelink Configured Grant Confirmation"], map := "C", what := "confirmation for the sidelink configured grant with this index", one := "activation", zero := "deactivation" },
  { ces := ["Unified TCI States Activation/Deactivation", "Candidate Cell TCI States Activation/Deactivation"], map := "P", what := "TCI states of the TCI codepoint of this rank, from 1", one := "downlink and uplink", zero := "only one", owner := fun _ i => toString (i + 1) },
  { ces := ["Enhanced SCell Activation/Deactivation (one octet Ci)", "Enhanced SCell Activation/Deactivation (four octets Ci)"], map := "C", what := "order for the SCell with this SCellIndex", one := "activate", zero := "deactivate" },
  { ces := ["SL LBT failure"], map := "RB", what := "sidelink consistent LBT failure in the RB set with this index", one := "triggered and not cancelled", zero := "none" },
  { ces := ["Enhanced Unified TCI States Activation/Deactivation MAC CE for Joint TCI States"], map := "FJ", what := "joint TCI state at this codepoint and place", one := "present", zero := "absent", owner := fun _ i => toString (i / 2 + 1) ++ "," ++ toString (i % 2 + 1) },
  { ces := ["Enhanced Unified TCI States Activation/Deactivation MAC CE for Separate TCI States"], map := "FS", what := "downlink or uplink TCI state at this codepoint and place", one := "present", zero := "absent", owner := fun _ i => (if i % 4 < 2 then "DL " else "UL ") ++ toString (i / 4 + 1) ++ "," ++ toString (i % 2 + 1) },
  { ces := ["PSI-Based SDU Discard Activation/Deactivation"], map := "D", what := "order for the PSI-based SDU discard of the DRB", one := "activate", zero := "deactivate", owner := ranked drbsWithLowImportance },
  { ces := ["Enhanced SP CSI reporting on PUCCH Activation/Deactivation"], map := "S", what := "order for the SP CSI report configuration", one := "activate", zero := "deactivate", owner := ranked pucchReports },
  { ces := ["UL Rate Control recommendation", "UL Rate Control query"], map := "F", what := "bit rate for the QoS flow of this rank", one := "included", zero := "not included" },
  { ces := ["On-demand SSB Activation/Deactivation (one octet Ci)", "On-demand SSB Activation/Deactivation (four octets Ci)"], map := "C", what := "order for the on-demand SSB of the SCell with this SCellIndex", one := "activate", zero := "deactivate" },
  { ces := ["Multiple Entry PHR (one octet Ci)", "Multiple Entry PHR (four octets Ci)", "Multiple Entry PHR with assumed PUSCH (one octet Ci)", "Multiple Entry PHR with assumed PUSCH (four octets Ci)", "Enhanced Multiple Entry PHR (one octet Ci)", "Enhanced Multiple Entry PHR (four octets Ci)", "Enhanced Multiple Entry PHR for multiple TRP (one octet Ci)", "Enhanced Multiple Entry PHR for multiple TRP (four octets Ci)", "Enhanced Multiple Entry PHR for multiple TRP STx2P (one octet Ci)", "Enhanced Multiple Entry PHR for multiple TRP STx2P (four octets Ci)"], map := "C", what := "PH of the Serving Cell with this ServCellIndex", one := "reported", zero := "not reported" },
  { ces := ["Long BSR", "Pre-emptive BSR", "Refined Long BSR", "Extended Long BSR", "Extended Pre-emptive BSR"], map := "LCG", what := "Buffer Size of the LCG", one := "reported", zero := "not reported" },
  { ces := ["Long Truncated BSR", "Extended Long Truncated BSR"], map := "LCG", what := "data available for the LCG", one := "yes", zero := "no" },
  { ces := ["Single Entry DSR", "Multiple Entry DSR"], map := "LCG", what := "delay information of the LCG", one := "reported", zero := "not reported" },
  { ces := ["BFR (one octet Ci)", "BFR (four octets Ci)", "Truncated BFR (one octet Ci)", "Truncated BFR (four octets Ci)", "Enhanced BFR (one octet Ci)", "Enhanced BFR (four octets Ci)", "Truncated Enhanced BFR (one octet Ci)", "Truncated Enhanced BFR (four octets Ci)"], map := "C", what := "beam failure of the SCell or of one of its BFD-RS sets, with the candidate beams evaluated", one := "yes", zero := "no" },
  { ces := ["Enhanced BFR (one octet Ci)", "Enhanced BFR (four octets Ci)", "Truncated Enhanced BFR (one octet Ci)", "Truncated Enhanced BFR (four octets Ci)"], map := "S", what := "beam failure of both BFD-RS sets of the Serving Cell, with the candidate beams of both evaluated", one := "yes", zero := "no", owner := fun x i => ((twoSetCells x)[i]?).getD "" }]

/-! ## What a whole MAC CE says -/

def CeNumber.said (r : CeNumber) (x : CeSeen) : List CeSaid :=
  if r.ces.contains x.name && r.when x then
    ((x.groups (if r.start == "" then r.field else r.start)).zip (r.owners x)).filterMap fun (g, o) => (valueIn g r.field).map fun v => ⟨r.what, o, v + r.plus, []⟩
  else []
def CeWord.said (r : CeWord) (x : CeSeen) : List CeSaid :=
  if r.ces.contains x.name && r.when x then
    ((x.groups (if r.start == "" then r.field else r.start)).zip (r.owners x)).filterMap fun (g, o) => (valueIn g r.field).map fun v => ⟨r.what, o, v, r.words⟩
  else []
def CeBitmap.said (r : CeBitmap) (x : CeSeen) : List CeSaid :=
  if r.ces.contains x.name then ((bitsOf x.g r.map).filter fun b => r.owner x b.1 != "").map fun b => ⟨r.what, r.owner x b.1, if b.2 then 1 else 0, [(r.one, 1), (r.zero, 0)]⟩ else []
def numbersSaid (x : CeSeen) : List CeSaid := ceNumberRows.flatMap (·.said x)
def wordsSaid (x : CeSeen) : List CeSaid := ceWordRows.flatMap (·.said x)
def bitsSaid (x : CeSeen) : List CeSaid := ceBitmapRows.flatMap (·.said x)

/-- The field agrees with what its writer knows: the number known, or a word that holds. -/
def CeSaid.agrees (s : CeSaid) (m : Memory) : Bool :=
  if s.words.isEmpty then (m.knows s.what s.about).all (· == s.number) else s.words.all fun (w, c) => !m.is (fact s.what w s.about) || (c : Int) == s.number
/-- The receiver takes from the field what it says. -/
def CeSaid.gives (s : CeSaid) (d : Act) : Bool :=
  s.what == d.name && s.about == d.about && (if s.words.isEmpty then d.numbers == [s.number] else s.words.any fun (w, c) => w == d.value && (c : Int) == s.number)

/-! ## The fields that no row can tell -/

def relationKind := "resource that gives the spatial relation, by rank"
def relationId := "identity of the resource that gives the spatial relation, by rank"
/-- The resource of a spatial relationship: with F at 1, an NZP CSI-RS, its index in the whole Resource ID. With F at 0, a bit of the Resource ID tells an SSB (1) from an SRS resource (0) and the six bits after it hold the index; this bit is the first one of a field of 7 bits, the second one of a field of 8 bits. -/
def relationsSaid (x : CeSeen) : List CeSaid :=
  if x.has "F" && x.has "Resource ID" then
    (((x.vals "F").zip (x.vals "Resource ID")).zipIdx).flatMap fun ((f, r), k) =>
      let code := if f == 1 then 2 else r / 64 % 2
      [⟨relationKind, toString k, code, [("SRS", 0), ("SSB", 1), ("NZP CSI-RS", 2)]⟩, ⟨relationId, toString k, if f == 1 then r else r % 64, []⟩]
  else []
def srsOfPositioning := "index of the SRS resource of the relation, by rank"
/-- The index of an SRS resource in the spatial relation of a positioning SRS: five bits, or six with E, the highest one. -/
def srsIndicesSaid (x : CeSeen) : List CeSaid :=
  ((x.groups "F0").zipIdx).filterMap fun (g, k) => (valueIn g "SRS resource ID").map fun v => ⟨srsOfPositioning, toString k, v + 32 * ((valueIn g "E").getD 0), []⟩
def tciOfCodepoint := "TCI-StateId of this codepoint and place"
/-- The one or two TCI states of each codepoint in the Enhanced TCI States Activation/Deactivation for UE-specific PDSCH: codepoint from 0, place from 1. -/
def codepointsSaid (x : CeSeen) : List CeSaid :=
  if x.name == "Enhanced TCI States Activation/Deactivation for UE-specific PDSCH" then
    ((x.groups "C").zipIdx).flatMap fun (g, k) => ((g.filter (·.name == "TCI state ID")).zipIdx).map fun (t, j) => ⟨tciOfCodepoint, toString k ++ "," ++ toString (j + 1), t.value, []⟩
  else []
def bfdRsOf := "BFD-RS of this set and place"
/-- The BFD-RS ID 0 and, when S announces it, ID 1 of failureDetectionSet1, then of failureDetectionSet2. -/
def bfdRsSaid (x : CeSeen) : List CeSaid :=
  if x.name == "BFD-RS Indication" then
    ((x.groups "S").zipIdx).flatMap fun (g, k) => ((g.filter (·.name == "BFD-RS ID")).zipIdx).map fun (t, j) => ⟨bfdRsOf, toString (k + 1) ++ "," ++ toString j, t.value, []⟩
  else []
def subReportOrder := "order for the sub-configuration of this rank in this SP CSI report configuration"
/-- The octets N of the Enhanced SP CSI reporting: one for each report configuration whose S is 1, in order, each bit for the sub-configuration with this rank by csi-ReportSubConfigID, from 0. -/
def subReportsSaid (x : CeSeen) : List CeSaid :=
  ((x.g.filter (·.name == "N")).zip (x.ones "S")).flatMap fun (n, i) => (List.range 8).map fun b =>
    ⟨subReportOrder, ranked pucchReports x i ++ "," ++ toString b, n.value / 2 ^ b % 2, [("activate", 1), ("deactivate", 0)]⟩
def rsOfReport := "SSBRI or CRI of the beam of this rank"
/-- The resource index of each beam of an L1 measurement report: the first one in one piece, each of the others with its six high bits before a reserved bit and its three low bits after it. -/
def reportedRs (x : CeSeen) : List Nat := x.vals "RSRI" ++ ((x.vals "RSRI high").zip (x.vals "RSRI low")).map fun (h, l) => 8 * h + l
def rsSaid (x : CeSeen) : List CeSaid := ((reportedRs x).zipIdx).map fun (r, k) => ⟨rsOfReport, toString k, r, []⟩
def pathlossOffsetOf := "pathloss offset in dB for the TCI state of this rank"
/-- A Pathloss Offset counts steps of 4 dB from -12 dB. -/
def offsetsSaid (x : CeSeen) : List CeSaid := ((x.vals "Pathloss Offset").zipIdx).map fun (v, k) => ⟨pathlossOffsetOf, toString k, 4 * v - 12, []⟩
def composedSaid (x : CeSeen) : List CeSaid := relationsSaid x ++ srsIndicesSaid x ++ codepointsSaid x ++ bfdRsSaid x ++ subReportsSaid x ++ rsSaid x ++ offsetsSaid x
def allSaid (x : CeSeen) : List CeSaid := numbersSaid x ++ wordsSaid x ++ bitsSaid x ++ composedSaid x

/-! ## Rules -/

/-- A node writes each MAC CE, each MAC RAR, fallbackRAR and successRAR as its figure draws it, to the last octet: each field in its place with its width, most significant bit first; a field or an octet that a flag, a value or a configuration announces is there, and no other;
each list is as long as its bitmap, its count or its configuration says, and the entries of a bitmap come in the increasing order of its bits. A MAC CE of zero bits has no octet. The whole is made of full octets. -/
abbrev cesFollowFigures : Rule (Answer "cesFollowFigures") where
  sources := [⟨"38.321", "6.1.1"⟩, ⟨"38.321", "6.1.3.1"⟩, ⟨"38.321", "6.1.3.2"⟩, ⟨"38.321", "6.1.3.3"⟩, ⟨"38.321", "6.1.3.4"⟩, ⟨"38.321", "6.1.3.4a"⟩, ⟨"38.321", "6.1.3.4b"⟩, ⟨"38.321", "6.1.3.5"⟩, ⟨"38.321", "6.1.3.6"⟩, ⟨"38.321", "6.1.3.7"⟩, ⟨"38.321", "6.1.3.8"⟩, ⟨"38.321", "6.1.3.9"⟩, ⟨"38.321", "6.1.3.10"⟩, ⟨"38.321", "6.1.3.11"⟩, ⟨"38.321", "6.1.3.12"⟩, ⟨"38.321", "6.1.3.12a"⟩, ⟨"38.321", "6.1.3.13"⟩, ⟨"38.321", "6.1.3.14"⟩, ⟨"38.321", "6.1.3.15"⟩, ⟨"38.321", "6.1.3.16"⟩, ⟨"38.321", "6.1.3.17"⟩, ⟨"38.321", "6.1.3.18"⟩, ⟨"38.321", "6.1.3.19"⟩, ⟨"38.321", "6.1.3.20"⟩, ⟨"38.321", "6.1.3.21"⟩, ⟨"38.321", "6.1.3.22"⟩, ⟨"38.321", "6.1.3.23"⟩, ⟨"38.321", "6.1.3.24"⟩, ⟨"38.321", "6.1.3.25"⟩, ⟨"38.321", "6.1.3.26"⟩, ⟨"38.321", "6.1.3.27"⟩, ⟨"38.321", "6.1.3.28"⟩, ⟨"38.321", "6.1.3.29"⟩, ⟨"38.321", "6.1.3.30"⟩, ⟨"38.321", "6.1.3.31"⟩, ⟨"38.321", "6.1.3.32"⟩, ⟨"38.321", "6.1.3.33"⟩, ⟨"38.321", "6.1.3.34"⟩, ⟨"38.321", "6.1.3.35"⟩, ⟨"38.321", "6.1.3.36"⟩, ⟨"38.321", "6.1.3.37"⟩, ⟨"38.321", "6.1.3.38"⟩, ⟨"38.321", "6.1.3.39"⟩, ⟨"38.321", "6.1.3.40"⟩, ⟨"38.321", "6.1.3.41"⟩, ⟨"38.321", "6.1.3.42"⟩, ⟨"38.321", "6.1.3.43"⟩, ⟨"38.321", "6.1.3.44"⟩, ⟨"38.321", "6.1.3.45"⟩, ⟨"38.321", "6.1.3.46"⟩, ⟨"38.321", "6.1.3.47"⟩, ⟨"38.321", "6.1.3.48"⟩, ⟨"38.321", "6.1.3.49"⟩, ⟨"38.321", "6.1.3.50"⟩, ⟨"38.321", "6.1.3.51"⟩, ⟨"38.321", "6.1.3.52"⟩, ⟨"38.321", "6.1.3.53"⟩, ⟨"38.321", "6.1.3.54"⟩, ⟨"38.321", "6.1.3.55"⟩, ⟨"38.321", "6.1.3.56"⟩, ⟨"38.321", "6.1.3.57"⟩, ⟨"38.321", "6.1.3.58"⟩, ⟨"38.321", "6.1.3.59"⟩, ⟨"38.321", "6.1.3.60"⟩, ⟨"38.321", "6.1.3.61"⟩, ⟨"38.321", "6.1.3.62"⟩, ⟨"38.321", "6.1.3.63"⟩, ⟨"38.321", "6.1.3.64"⟩, ⟨"38.321", "6.1.3.65"⟩, ⟨"38.321", "6.1.3.66"⟩, ⟨"38.321", "6.1.3.67"⟩, ⟨"38.321", "6.1.3.68"⟩, ⟨"38.321", "6.1.3.69"⟩, ⟨"38.321", "6.1.3.70"⟩, ⟨"38.321", "6.1.3.71"⟩, ⟨"38.321", "6.1.3.72"⟩, ⟨"38.321", "6.1.3.73"⟩, ⟨"38.321", "6.1.3.74"⟩, ⟨"38.321", "6.1.3.75"⟩, ⟨"38.321", "6.1.3.75a"⟩, ⟨"38.321", "6.1.3.76"⟩, ⟨"38.321", "6.1.3.77"⟩, ⟨"38.321", "6.1.3.78"⟩, ⟨"38.321", "6.1.3.79"⟩, ⟨"38.321", "6.1.3.80"⟩, ⟨"38.321", "6.1.3.81"⟩, ⟨"38.321", "6.1.3.82"⟩, ⟨"38.321", "6.1.3.83"⟩, ⟨"38.321", "6.1.3.84"⟩, ⟨"38.321", "6.1.3.85"⟩, ⟨"38.321", "6.1.3.86"⟩, ⟨"38.321", "6.1.3.87"⟩, ⟨"38.321", "6.1.3.88"⟩, ⟨"38.321", "6.2.3"⟩, ⟨"38.321", "6.2.3a"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := (ceFigureOf x.act.name).isSome = true
  demands x := (ceRead x.m x.act.name x.act.numbers).any (·.1 == 0) = true
  respected := answer _ (writesCe "Long BSR" [5, 10, 20]) []
  broken := answer _ (writesCe "Long BSR" [5, 10]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cesFollowFigures.watch : Watch cesFollowFigures where read := look (answeringAll "cesFollowFigures" (isCeWritten))

/-- Each bit R that a figure of a MAC CE or of a response to Random Access draws is set to 0 by the node that writes it, in the octets of each entry too. -/
abbrev ceReservedBitsZero : Rule (Answer "ceReservedBitsZero") where
  sources := [⟨"38.321", "6.1.3.4a"⟩, ⟨"38.321", "6.1.3.8"⟩, ⟨"38.321", "6.1.3.10"⟩, ⟨"38.321", "6.1.3.12"⟩, ⟨"38.321", "6.1.3.12a"⟩, ⟨"38.321", "6.1.3.13"⟩, ⟨"38.321", "6.1.3.16"⟩, ⟨"38.321", "6.1.3.17"⟩, ⟨"38.321", "6.1.3.18"⟩, ⟨"38.321", "6.1.3.19"⟩, ⟨"38.321", "6.1.3.20"⟩, ⟨"38.321", "6.1.3.21"⟩, ⟨"38.321", "6.1.3.22"⟩, ⟨"38.321", "6.1.3.23"⟩, ⟨"38.321", "6.1.3.24"⟩, ⟨"38.321", "6.1.3.25"⟩, ⟨"38.321", "6.1.3.26"⟩, ⟨"38.321", "6.1.3.27"⟩, ⟨"38.321", "6.1.3.28"⟩, ⟨"38.321", "6.1.3.29"⟩, ⟨"38.321", "6.1.3.35"⟩, ⟨"38.321", "6.1.3.36"⟩, ⟨"38.321", "6.1.3.37"⟩, ⟨"38.321", "6.1.3.38"⟩, ⟨"38.321", "6.1.3.40"⟩, ⟨"38.321", "6.1.3.41"⟩, ⟨"38.321", "6.1.3.42"⟩, ⟨"38.321", "6.1.3.43"⟩, ⟨"38.321", "6.1.3.44"⟩, ⟨"38.321", "6.1.3.45"⟩, ⟨"38.321", "6.1.3.46"⟩, ⟨"38.321", "6.1.3.47"⟩, ⟨"38.321", "6.1.3.48"⟩, ⟨"38.321", "6.1.3.49"⟩, ⟨"38.321", "6.1.3.50"⟩, ⟨"38.321", "6.1.3.51"⟩, ⟨"38.321", "6.1.3.53"⟩, ⟨"38.321", "6.1.3.54"⟩, ⟨"38.321", "6.1.3.55"⟩, ⟨"38.321", "6.1.3.56"⟩, ⟨"38.321", "6.1.3.57"⟩, ⟨"38.321", "6.1.3.58"⟩, ⟨"38.321", "6.1.3.59"⟩, ⟨"38.321", "6.1.3.60"⟩, ⟨"38.321", "6.1.3.61"⟩, ⟨"38.321", "6.1.3.62"⟩, ⟨"38.321", "6.1.3.63"⟩, ⟨"38.321", "6.1.3.64"⟩, ⟨"38.321", "6.1.3.66"⟩, ⟨"38.321", "6.1.3.67"⟩, ⟨"38.321", "6.1.3.68"⟩, ⟨"38.321", "6.1.3.69"⟩, ⟨"38.321", "6.1.3.70"⟩, ⟨"38.321", "6.1.3.71"⟩, ⟨"38.321", "6.1.3.72"⟩, ⟨"38.321", "6.1.3.74"⟩, ⟨"38.321", "6.1.3.75"⟩, ⟨"38.321", "6.1.3.75a"⟩, ⟨"38.321", "6.1.3.76"⟩, ⟨"38.321", "6.1.3.77"⟩, ⟨"38.321", "6.1.3.78"⟩, ⟨"38.321", "6.1.3.79"⟩, ⟨"38.321", "6.1.3.80"⟩, ⟨"38.321", "6.1.3.82"⟩, ⟨"38.321", "6.1.3.83"⟩, ⟨"38.321", "6.1.3.84"⟩, ⟨"38.321", "6.1.3.85"⟩, ⟨"38.321", "6.1.3.87"⟩, ⟨"38.321", "6.1.3.88"⟩, ⟨"38.321", "6.2.3a"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := x.ce.has "R" = true
  demands x := ∀ v ∈ x.ce.vals "R", v = 0
  respected := answer _ (writesCe "SRS Pathloss Reference RS Update" [0x05, 0x03, 0x11]) []
  broken := answer _ (writesCe "SRS Pathloss Reference RS Update" [0x05, 0x83, 0x11]) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceReservedBitsZero.watch : Watch ceReservedBitsZero where read := look (answeringAll "ceReservedBitsZero" (isCeWritten))

/-- A field that carries an identity, an index, a count or a level has the value of what its writer speaks of: as it is, or with the shift of its row (an ltm-CandidateId, a PUCCH-SpatialRelationInfoId minus 1; a power adjustment from -15 dB, a maximum power from -60 dBm).
When such a field comes several times, each value is that of the thing of its rank: of the SCells whose bit is 1 in increasing order for a TRS ID or an SSB configuration index, of the resources of the set in order for a TCI state, of the entries in order for the others. -/
abbrev ceNumbersAsKnown : Rule (Answer "ceNumbersAsKnown") where
  sources := [⟨"38.321", "6.1.3.1"⟩, ⟨"38.321", "6.1.3.2"⟩, ⟨"38.321", "6.1.3.3"⟩, ⟨"38.321", "6.1.3.4"⟩, ⟨"38.321", "6.1.3.4a"⟩, ⟨"38.321", "6.1.3.4b"⟩, ⟨"38.321", "6.1.3.12"⟩, ⟨"38.321", "6.1.3.12a"⟩, ⟨"38.321", "6.1.3.13"⟩, ⟨"38.321", "6.1.3.14"⟩, ⟨"38.321", "6.1.3.15"⟩, ⟨"38.321", "6.1.3.16"⟩, ⟨"38.321", "6.1.3.17"⟩, ⟨"38.321", "6.1.3.18"⟩, ⟨"38.321", "6.1.3.19"⟩, ⟨"38.321", "6.1.3.20"⟩, ⟨"38.321", "6.1.3.21"⟩, ⟨"38.321", "6.1.3.22"⟩, ⟨"38.321", "6.1.3.24"⟩, ⟨"38.321", "6.1.3.25"⟩, ⟨"38.321", "6.1.3.26"⟩, ⟨"38.321", "6.1.3.27"⟩, ⟨"38.321", "6.1.3.28"⟩, ⟨"38.321", "6.1.3.29"⟩, ⟨"38.321", "6.1.3.32"⟩, ⟨"38.321", "6.1.3.33"⟩, ⟨"38.321", "6.1.3.35"⟩, ⟨"38.321", "6.1.3.36"⟩, ⟨"38.321", "6.1.3.37"⟩, ⟨"38.321", "6.1.3.40"⟩, ⟨"38.321", "6.1.3.41"⟩, ⟨"38.321", "6.1.3.42"⟩, ⟨"38.321", "6.1.3.44"⟩, ⟨"38.321", "6.1.3.45"⟩, ⟨"38.321", "6.1.3.46"⟩, ⟨"38.321", "6.1.3.47"⟩, ⟨"38.321", "6.1.3.53"⟩, ⟨"38.321", "6.1.3.54"⟩, ⟨"38.321", "6.1.3.55"⟩, ⟨"38.321", "6.1.3.56"⟩, ⟨"38.321", "6.1.3.57"⟩, ⟨"38.321", "6.1.3.58"⟩, ⟨"38.321", "6.1.3.59"⟩, ⟨"38.321", "6.1.3.60"⟩, ⟨"38.321", "6.1.3.61"⟩, ⟨"38.321", "6.1.3.62"⟩, ⟨"38.321", "6.1.3.63"⟩, ⟨"38.321", "6.1.3.64"⟩, ⟨"38.321", "6.1.3.65"⟩, ⟨"38.321", "6.1.3.66"⟩, ⟨"38.321", "6.1.3.67"⟩, ⟨"38.321", "6.1.3.68"⟩, ⟨"38.321", "6.1.3.70"⟩, ⟨"38.321", "6.1.3.71"⟩, ⟨"38.321", "6.1.3.74"⟩, ⟨"38.321", "6.1.3.75"⟩, ⟨"38.321", "6.1.3.75a"⟩, ⟨"38.321", "6.1.3.76"⟩, ⟨"38.321", "6.1.3.77"⟩, ⟨"38.321", "6.1.3.80"⟩, ⟨"38.321", "6.1.3.83"⟩, ⟨"38.321", "6.1.3.84"⟩, ⟨"38.321", "6.1.3.85"⟩, ⟨"38.321", "6.1.3.87"⟩, ⟨"38.321", "6.1.3.88"⟩, ⟨"38.321", "6.2.3"⟩, ⟨"38.321", "6.2.3a"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := (numbersSaid x.ce).isEmpty = false
  demands x := ∀ s ∈ numbersSaid x.ce, s.agrees x.m = true
  respected := answer _ (writesCe "LTM Cell Switch Command" [0x21, 0x23, 0x05]) [] { facts := [known "ltm-CandidateId of the target configuration" 3 "0", known "index T_A for the target cell, 4095 when no valid one is available" 0x123 "0"] }
  broken := answer _ (writesCe "LTM Cell Switch Command" [0x31, 0x23, 0x05]) [] { facts := [known "ltm-CandidateId of the target configuration" 3 "0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceNumbersAsKnown.watch : Watch ceNumbersAsKnown where read := look (answeringAll "ceNumbersAsKnown" (isCeWritten))

/-- A field of a MAC CE whose values stand for choices has the value of the choice that its writer means: activation 1 and deactivation 0, SUL 1 and NUL 0, uplink 1 and downlink 0, one TAG or the other, the kind of a resource, a subcarrier spacing, a timing mode, the optional part present 1 or absent 0, and so on for each row. -/
abbrev ceWordsAsMeant : Rule (Answer "ceWordsAsMeant") where
  sources := [⟨"38.321", "6.1.3.4a"⟩, ⟨"38.321", "6.1.3.4b"⟩, ⟨"38.321", "6.1.3.12"⟩, ⟨"38.321", "6.1.3.12a"⟩, ⟨"38.321", "6.1.3.16"⟩, ⟨"38.321", "6.1.3.17"⟩, ⟨"38.321", "6.1.3.19"⟩, ⟨"38.321", "6.1.3.20"⟩, ⟨"38.321", "6.1.3.22"⟩, ⟨"38.321", "6.1.3.23"⟩, ⟨"38.321", "6.1.3.24"⟩, ⟨"38.321", "6.1.3.26"⟩, ⟨"38.321", "6.1.3.28"⟩, ⟨"38.321", "6.1.3.29"⟩, ⟨"38.321", "6.1.3.36"⟩, ⟨"38.321", "6.1.3.37"⟩, ⟨"38.321", "6.1.3.40"⟩, ⟨"38.321", "6.1.3.41"⟩, ⟨"38.321", "6.1.3.42"⟩, ⟨"38.321", "6.1.3.43"⟩, ⟨"38.321", "6.1.3.45"⟩, ⟨"38.321", "6.1.3.46"⟩, ⟨"38.321", "6.1.3.47"⟩, ⟨"38.321", "6.1.3.58"⟩, ⟨"38.321", "6.1.3.59"⟩, ⟨"38.321", "6.1.3.60"⟩, ⟨"38.321", "6.1.3.61"⟩, ⟨"38.321", "6.1.3.62"⟩, ⟨"38.321", "6.1.3.63"⟩, ⟨"38.321", "6.1.3.64"⟩, ⟨"38.321", "6.1.3.65"⟩, ⟨"38.321", "6.1.3.68"⟩, ⟨"38.321", "6.1.3.75"⟩, ⟨"38.321", "6.1.3.75a"⟩, ⟨"38.321", "6.1.3.76"⟩, ⟨"38.321", "6.1.3.77"⟩, ⟨"38.321", "6.1.3.78"⟩, ⟨"38.321", "6.1.3.83"⟩, ⟨"38.321", "6.1.3.84"⟩, ⟨"38.321", "6.1.3.87"⟩, ⟨"38.321", "6.2.3"⟩, ⟨"38.321", "6.2.3a"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := (wordsSaid x.ce).isEmpty = false
  demands x := ∀ s ∈ wordsSaid x.ce, s.agrees x.m = true
  respected := answer _ (writesCe "SP ZP CSI-RS Resource Set Activation/Deactivation" [0x84, 0x02]) [] { facts := [fact "order for the indicated resource set" "activate" "0"] }
  broken := answer _ (writesCe "SP ZP CSI-RS Resource Set Activation/Deactivation" [0x04, 0x02]) [] { facts := [fact "order for the indicated resource set" "activate" "0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceWordsAsMeant.watch : Watch ceWordsAsMeant where read := look (answeringAll "ceWordsAsMeant" (isCeWritten))

/-- In a bitmap, the bit of each thing is 1 when the writer means the first state of its row for this thing, 0 when it means the second: an SCell, a DRB, a TCI state or a report to activate or not, a trigger state mapped or not, a failure or a confirmation there or not, a part present or not.
The bit of a DRB or a report configuration is found by the rank of its identity, in increasing order, among those that the row names; the PUCCH spatial relation of index i + 1 has the bit i; the TCI codepoints are counted from 1. -/
abbrev ceBitsAsMeant : Rule (Answer "ceBitsAsMeant") where
  sources := [⟨"38.321", "6.1.3.1"⟩, ⟨"38.321", "6.1.3.9"⟩, ⟨"38.321", "6.1.3.10"⟩, ⟨"38.321", "6.1.3.11"⟩, ⟨"38.321", "6.1.3.13"⟩, ⟨"38.321", "6.1.3.14"⟩, ⟨"38.321", "6.1.3.16"⟩, ⟨"38.321", "6.1.3.18"⟩, ⟨"38.321", "6.1.3.23"⟩, ⟨"38.321", "6.1.3.30"⟩, ⟨"38.321", "6.1.3.31"⟩, ⟨"38.321", "6.1.3.32"⟩, ⟨"38.321", "6.1.3.34"⟩, ⟨"38.321", "6.1.3.43"⟩, ⟨"38.321", "6.1.3.47"⟩, ⟨"38.321", "6.1.3.49"⟩, ⟨"38.321", "6.1.3.51"⟩, ⟨"38.321", "6.1.3.55"⟩, ⟨"38.321", "6.1.3.69"⟩, ⟨"38.321", "6.1.3.70"⟩, ⟨"38.321", "6.1.3.71"⟩, ⟨"38.321", "6.1.3.72"⟩, ⟨"38.321", "6.1.3.73"⟩, ⟨"38.321", "6.1.3.76"⟩, ⟨"38.321", "6.1.3.79"⟩, ⟨"38.321", "6.1.3.80"⟩, ⟨"38.321", "6.1.3.82"⟩, ⟨"38.321", "6.1.3.86"⟩, ⟨"38.321", "6.1.3.88"⟩]
  strength := .must
  actors := ["gNB", "UE"]
  applies x := (bitsSaid x.ce).isEmpty = false
  demands x := ∀ s ∈ bitsSaid x.ce, s.agrees x.m = true
  respected := answer _ (writesCe "Duplication Activation/Deactivation" [0x02]) [] { facts := [configured drbsWithDuplication [7, 4], fact "order for PDCP duplication of the DRB" "activate" "7"] }
  broken := answer _ (writesCe "Duplication Activation/Deactivation" [0x01]) [] { facts := [configured drbsWithDuplication [7, 4], fact "order for PDCP duplication of the DRB" "activate" "7"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceBitsAsMeant.watch : Watch ceBitsAsMeant where read := look (answeringAll "ceBitsAsMeant" (isCeWritten))

/-- The fields that are read together say what their writer means: F with the first bits of the Resource ID tell an NZP CSI-RS, an SSB and an SRS resource apart, and the rest is its index; E adds 32 to the index of an SRS resource of a positioning relation;
the TCI states of a codepoint come in the order of their places; the BFD-RS of the first detection set come before those of the second; the octet N of a report configuration comes in the order of the S bits at 1, each bit for the sub-configuration of its rank; an index of 9 bits cut by a reserved bit keeps its value; a pathloss offset counts steps of 4 dB from -12 dB. -/
abbrev ceComposedAsKnown : Rule (Answer "ceComposedAsKnown") where
  sources := [⟨"38.321", "6.1.3.17"⟩, ⟨"38.321", "6.1.3.24"⟩, ⟨"38.321", "6.1.3.26"⟩, ⟨"38.321", "6.1.3.29"⟩, ⟨"38.321", "6.1.3.36"⟩, ⟨"38.321", "6.1.3.58"⟩, ⟨"38.321", "6.1.3.80"⟩, ⟨"38.321", "6.1.3.83"⟩, ⟨"38.321", "6.1.3.84"⟩, ⟨"38.321", "6.1.3.85"⟩]
  strength := .must
  actors := ["gNB", "UE"]
  applies x := (composedSaid x.ce).isEmpty = false
  demands x := ∀ s ∈ composedSaid x.ce, s.agrees x.m = true
  respected := answer _ (writesCe "Pathloss Offset Update" [0x04, 0x11, 0x04]) [] { facts := [known pathlossOffsetOf 4 "0"] }
  broken := answer _ (writesCe "Pathloss Offset Update" [0x04, 0x11, 0x05]) [] { facts := [known pathlossOffsetOf 4 "0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceComposedAsKnown.watch : Watch ceComposedAsKnown where read := look (answeringAll "ceComposedAsKnown" (isCeWritten))

/-- What a receiver takes from a field of a MAC CE or of a response to Random Access is what the field says by the same tables: the same number with the same shift, the same word for the same value, about the same thing. -/
abbrev ceReadAsWritten : Rule (Answer "ceReadAsWritten") where
  sources := [⟨"38.321", "6.1.3.1"⟩, ⟨"38.321", "6.1.3.2"⟩, ⟨"38.321", "6.1.3.3"⟩, ⟨"38.321", "6.1.3.4"⟩, ⟨"38.321", "6.1.3.4a"⟩, ⟨"38.321", "6.1.3.4b"⟩, ⟨"38.321", "6.1.3.9"⟩, ⟨"38.321", "6.1.3.10"⟩, ⟨"38.321", "6.1.3.11"⟩, ⟨"38.321", "6.1.3.12"⟩, ⟨"38.321", "6.1.3.12a"⟩, ⟨"38.321", "6.1.3.13"⟩, ⟨"38.321", "6.1.3.14"⟩, ⟨"38.321", "6.1.3.15"⟩, ⟨"38.321", "6.1.3.16"⟩, ⟨"38.321", "6.1.3.17"⟩, ⟨"38.321", "6.1.3.18"⟩, ⟨"38.321", "6.1.3.19"⟩, ⟨"38.321", "6.1.3.20"⟩, ⟨"38.321", "6.1.3.21"⟩, ⟨"38.321", "6.1.3.22"⟩, ⟨"38.321", "6.1.3.23"⟩, ⟨"38.321", "6.1.3.24"⟩, ⟨"38.321", "6.1.3.25"⟩, ⟨"38.321", "6.1.3.26"⟩, ⟨"38.321", "6.1.3.27"⟩, ⟨"38.321", "6.1.3.28"⟩, ⟨"38.321", "6.1.3.29"⟩, ⟨"38.321", "6.1.3.30"⟩, ⟨"38.321", "6.1.3.31"⟩, ⟨"38.321", "6.1.3.32"⟩, ⟨"38.321", "6.1.3.33"⟩, ⟨"38.321", "6.1.3.34"⟩, ⟨"38.321", "6.1.3.35"⟩, ⟨"38.321", "6.1.3.36"⟩, ⟨"38.321", "6.1.3.37"⟩, ⟨"38.321", "6.1.3.40"⟩, ⟨"38.321", "6.1.3.41"⟩, ⟨"38.321", "6.1.3.42"⟩, ⟨"38.321", "6.1.3.43"⟩, ⟨"38.321", "6.1.3.44"⟩, ⟨"38.321", "6.1.3.45"⟩, ⟨"38.321", "6.1.3.46"⟩, ⟨"38.321", "6.1.3.47"⟩, ⟨"38.321", "6.1.3.49"⟩, ⟨"38.321", "6.1.3.51"⟩, ⟨"38.321", "6.1.3.53"⟩, ⟨"38.321", "6.1.3.54"⟩, ⟨"38.321", "6.1.3.55"⟩, ⟨"38.321", "6.1.3.56"⟩, ⟨"38.321", "6.1.3.57"⟩, ⟨"38.321", "6.1.3.58"⟩, ⟨"38.321", "6.1.3.59"⟩, ⟨"38.321", "6.1.3.60"⟩, ⟨"38.321", "6.1.3.61"⟩, ⟨"38.321", "6.1.3.62"⟩, ⟨"38.321", "6.1.3.63"⟩, ⟨"38.321", "6.1.3.64"⟩, ⟨"38.321", "6.1.3.65"⟩, ⟨"38.321", "6.1.3.66"⟩, ⟨"38.321", "6.1.3.67"⟩, ⟨"38.321", "6.1.3.68"⟩, ⟨"38.321", "6.1.3.69"⟩, ⟨"38.321", "6.1.3.70"⟩, ⟨"38.321", "6.1.3.71"⟩, ⟨"38.321", "6.1.3.72"⟩, ⟨"38.321", "6.1.3.73"⟩, ⟨"38.321", "6.1.3.74"⟩, ⟨"38.321", "6.1.3.75"⟩, ⟨"38.321", "6.1.3.75a"⟩, ⟨"38.321", "6.1.3.76"⟩, ⟨"38.321", "6.1.3.77"⟩, ⟨"38.321", "6.1.3.78"⟩, ⟨"38.321", "6.1.3.79"⟩, ⟨"38.321", "6.1.3.80"⟩, ⟨"38.321", "6.1.3.82"⟩, ⟨"38.321", "6.1.3.83"⟩, ⟨"38.321", "6.1.3.84"⟩, ⟨"38.321", "6.1.3.85"⟩, ⟨"38.321", "6.1.3.86"⟩, ⟨"38.321", "6.1.3.87"⟩, ⟨"38.321", "6.1.3.88"⟩, ⟨"38.321", "6.2.3"⟩, ⟨"38.321", "6.2.3a"⟩, ⟨"38.321", "6.1.3.58"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := (x.did.any fun d => d.verb == "takes from the MAC CE" && (allSaid x.ce).any (·.what == d.name)) = true
  demands x := ∀ d ∈ x.did, d.verb = "takes from the MAC CE" → (allSaid x.ce).any (·.what == d.name) = true → (allSaid x.ce).any (·.gives d) = true
  respected := answer _ (readsCe "LTM Candidate Timing Advance Command" [0x20, 0x10]) [takesNumber "ltm-CandidateId of the candidate configuration" 2]
  broken := answer _ (readsCe "LTM Candidate Timing Advance Command" [0x20, 0x10]) [takesNumber "ltm-CandidateId of the candidate configuration" 1]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ceReadAsWritten.watch : Watch ceReadAsWritten where read := look (answeringAll "ceReadAsWritten" (isCeRead))

def ceFieldsSubject : Subject where
  title := "MAC control elements: layout, reserved bits and meanings of the fields"
  members := [⟨cesFollowFigures.watch⟩, ⟨ceReservedBitsZero.watch⟩, ⟨ceNumbersAsKnown.watch⟩, ⟨ceWordsAsMeant.watch⟩, ⟨ceBitsAsMeant.watch⟩, ⟨ceComposedAsKnown.watch⟩, ⟨ceReadAsWritten.watch⟩]
  scenario := exhibit 1 cesFollowFigures.respected .deed ++ exhibit 2 ceReservedBitsZero.respected .deed ++ exhibit 3 ceNumbersAsKnown.respected .deed ++ exhibit 4 ceWordsAsMeant.respected .deed ++ exhibit 5 ceBitsAsMeant.respected .deed ++ exhibit 6 ceComposedAsKnown.respected .deed ++ exhibit 7 ceReadAsWritten.respected
  together := Or.inr (by decide +kernel)

end FiveG.Mac
