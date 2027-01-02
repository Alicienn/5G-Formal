import FiveG.Mac.PduFormats
import FiveG.Mac.AccessStrictness

/-! The constants of 38.321 clause 7, the RNTI values and their use (7.1), the backoff values (7.2), the power offsets by preamble format (7.3) and the PRACH mask indexes (7.4); and the MAC entities of a UE (4.2.2).
The choice of a PRACH occasion under a mask index is in `AccessStrictness.lean`, the backoff taken from a response in `Response.lean`. -/
namespace FiveG.Mac

/-! ## RNTIs -/

/-- The uses of each RNTI: the transport channels and the logical channels that go with them; none for a use without a transport block, no logical channel for a Random Access Response. -/
def rntiUses : List (String × List String × List String) := [
  ("P-RNTI", ["PCH"], ["PCCH"]),
  ("SI-RNTI", ["DL-SCH"], ["BCCH"]),
  ("RA-RNTI", ["DL-SCH"], []),
  ("MSGB-RNTI", ["DL-SCH"], ["CCCH", "DCCH", "DTCH"]),
  ("Temporary C-RNTI", ["DL-SCH"], ["CCCH", "DCCH", "DTCH"]),
  ("Temporary C-RNTI", ["UL-SCH"], ["CCCH", "DCCH", "DTCH"]),
  ("C-RNTI", ["UL-SCH"], ["DCCH", "DTCH"]),
  ("MCS-C-RNTI", ["UL-SCH"], ["DCCH", "DTCH"]),
  ("C-RNTI", ["DL-SCH"], ["CCCH", "DCCH", "DTCH"]),
  ("NCR-RNTI", [], []),
  ("MCS-C-RNTI", ["DL-SCH"], ["DCCH", "DTCH"]),
  ("C-RNTI", [], []),
  ("C-RNTI", ["DL-SCH"], ["MTCH"]),
  ("CG-SDT-CS-RNTI", ["UL-SCH"], ["CCCH", "DCCH", "DTCH"]),
  ("CS-RNTI", ["DL-SCH", "UL-SCH"], ["DCCH", "DTCH"]),
  ("CS-RNTI", [], []),
  ("CS-RNTI", ["DL-SCH"], ["MTCH"]),
  ("G-CS-RNTI", ["DL-SCH"], ["MTCH"]),
  ("G-CS-RNTI", [], []),
  ("TPC-PUCCH-RNTI", [], []),
  ("TPC-PUSCH-RNTI", [], []),
  ("TPC-SRS-RNTI", [], []),
  ("INT-RNTI", [], []),
  ("SFI-RNTI", [], []),
  ("SP-CSI-RNTI", [], []),
  ("CI-RNTI", [], []),
  ("PS-RNTI", [], []),
  ("SL-RNTI", ["SL-SCH"], ["SCCH", "STCH"]),
  ("SL-CS-RNTI", ["SL-SCH"], ["SCCH", "STCH"]),
  ("SL-CS-RNTI", [], []),
  ("SL-PRS-RNTI", [], []),
  ("SL-PRS-CS-RNTI", [], []),
  ("SL Semi-Persistent Scheduling V-RNTI", ["SL-SCH"], ["STCH"]),
  ("SL Semi-Persistent Scheduling V-RNTI", [], []),
  ("AI-RNTI", [], []),
  ("G-RNTI", ["DL-SCH"], ["MTCH"]),
  ("MCCH-RNTI", ["DL-SCH"], ["MCCH"]),
  ("PEI-RNTI", [], []),
  ("Multicast MCCH-RNTI", ["DL-SCH"], ["MCCH"]),
  ("cellDTRX-RNTI", [], []),
  ("adapt-SSB-PeriodicityIndication-RNTI", [], [])]

/-- The RNTIs with a value from 0001 to FFF2. -/
def rangedRntis : List String := ["RA-RNTI", "MSGB-RNTI", "Temporary C-RNTI", "C-RNTI", "CI-RNTI", "MCS-C-RNTI", "CS-RNTI", "TPC-PUCCH-RNTI", "TPC-PUSCH-RNTI", "TPC-SRS-RNTI", "INT-RNTI", "SFI-RNTI", "SP-CSI-RNTI", "PS-RNTI", "SL-RNTI", "SL-CS-RNTI", "SL-PRS-RNTI", "SL-PRS-CS-RNTI", "SL Semi-Persistent Scheduling V-RNTI", "AI-RNTI", "G-RNTI", "G-CS-RNTI", "CG-SDT-CS-RNTI", "NCR-RNTI", "cellDTRX-RNTI", "adapt-SSB-PeriodicityIndication-RNTI"]
/-- The RNTIs with one value. -/
def fixedRntis : List (String × Nat) := [("Multicast MCCH-RNTI", 0xfffb), ("PEI-RNTI", 0xfffc), ("MCCH-RNTI", 0xfffd), ("P-RNTI", 0xfffe), ("SI-RNTI", 0xffff)]
/-- An RNTI with its value, used for a transport block of a transport channel that carries a logical channel; both empty without a transport block, the logical channel empty for a Random Access Response. -/
def usesRnti (name : String) (value : Int) (transport logical : String := "") : Act := { verb := "uses the RNTI", name, about := transport, value := logical, numbers := [value] }
def isRntiUsed (s : Step) : Bool := s.isDeed "uses the RNTI"
def listHas (l : List String) (w : String) : Bool := if l.isEmpty then w == "" else l.contains w

/-- An RNTI has a value of its range: FFFB for the multicast MCCH-RNTI, FFFC for the PEI-RNTI, FFFD for the MCCH-RNTI, FFFE for the P-RNTI, FFFF for the SI-RNTI, and from 0001 to FFF2 for every other one. The values 0000 and FFF3 to FFFA are never used. -/
abbrev rntiValue : Rule (Answer "rntiValue") where
  sources := [⟨"38.321", "7.1"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := (rangedRntis.contains x.act.name || fixedRntis.any (·.1 == x.act.name)) = true
  demands x := ∀ v ∈ x.act.numbers, if rangedRntis.contains x.act.name then 1 ≤ v ∧ v ≤ 0xfff2 else fixedRntis.contains (x.act.name, v.toNat) = true
  respected := answer _ (usesRnti "P-RNTI" 0xfffe "PCH" "PCCH") []
  broken := answer _ (usesRnti "P-RNTI" 0xfff5 "PCH" "PCCH") []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rntiValue.watch : Watch rntiValue where read := look (answeringAll "rntiValue" (isRntiUsed))

/-- An RNTI is used for the transport channel and the logical channels of one of its uses in Table 7.1-2: so a RA-RNTI is for the DL-SCH without a logical channel, a G-RNTI for an MTCH on the DL-SCH, and an RNTI for power control for no transport block. -/
abbrev rntiUsage : Rule (Answer "rntiUsage") where
  sources := [⟨"38.321", "7.1"⟩]
  strength := .must
  actors := ["gNB", "UE", "IAB-MT"]
  applies x := rntiUses.any (·.1 == x.act.name) = true
  demands x := rntiUses.any (fun u => u.1 == x.act.name && listHas u.2.1 x.act.about && listHas u.2.2 x.act.value) = true
  respected := answer _ (usesRnti "G-RNTI" 0x1000 "DL-SCH" "MTCH") []
  broken := answer _ (usesRnti "G-RNTI" 0x1000 "DL-SCH" "DTCH") []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rntiUsage.watch : Watch rntiUsage where read := look (answeringAll "rntiUsage" (isRntiUsed))

/-! ## Backoff, preamble formats and mask indexes -/

def readsBackoff (index : Int) : Act := { verb := "reads the Backoff Indicator", numbers := [index] }
def takesBackoff (ms : Int) : Act := { verb := "takes the Backoff Parameter value in ms", numbers := [ms] }
/-- The Backoff Parameter value of an index is the one of Table 7.2-1: 5, 10, 20, 30, 40, 60, 80, 120, 160, 240, 320, 480, 960 and 1920 ms for the indexes 0 to 13. The indexes 14 and 15 have none. -/
abbrev backoffParameter : Rule (Answer "backoffParameter") where
  sources := [⟨"38.321", "7.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.num.isSome = true ∧ (x.did ++ x.omitted).any (·.verb == "takes the Backoff Parameter value in ms") = true
  demands x := x.did.all (fun d => d.verb != "takes the Backoff Parameter value in ms" || (d.num.isSome && d.num == x.act.num.bind backoffValue)) = true ∧ (x.omitted.any (·.verb == "takes the Backoff Parameter value in ms") = true → (x.act.num.bind backoffValue) = none)
  respected := answer _ (readsBackoff 7) [takesBackoff 120]
  broken := answer _ (readsBackoff 7) [takesBackoff 100]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def backoffParameter.watch : Watch backoffParameter where read := look (answeringAll "backoffParameter" (causeIs "reads the Backoff Indicator"))

/-- DELTA_PREAMBLE of a preamble format, in hundredths of dB, and whether 3 dB more come for each step of the subcarrier spacing. -/
def deltaByFormat : List (String × Int × Bool) := [("0", 0, false), ("1", -300, false), ("2", -600, false), ("3", 0, false), ("A1", 800, true), ("A2", 500, true), ("A3", 300, true), ("B1", 800, true), ("B2", 500, true), ("B3", 300, true), ("B4", 0, true), ("C0", 1100, true), ("C2", 500, true)]
def preambleFormat := "preamble format given by the PRACH configuration index"
def spacingMu := "subcarrier spacing configuration of the preamble"
/-- The value that the tables give for the format and the spacing known. -/
def deltaExpected (m : Memory) : Option Int := (deltaByFormat.find? fun f => m.is (fact preambleFormat f.1)).bind fun (_, v, short) => if short then (m.knows spacingMu "").map fun k => v + 300 * k else some v
/-- DELTA_PREAMBLE is the offset of the preamble format in use: 0, -3, -6 and 0 dB for the long formats 0 to 3; for a short format, 8 dB (A1, B1), 5 dB (A2, B2, C2), 3 dB (A3, B3), 0 dB (B4) or 11 dB (C0), and 3 dB more for each step of the subcarrier spacing configuration of Msg1 or MSGA. -/
abbrev deltaPreambleByFormat : Rule (Answer "deltaPreambleByFormat") where
  sources := [⟨"38.321", "7.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (deltaExpected x.m).isSome = true
  demands x := x.act.num = deltaExpected x.m
  respected := answer _ (sets deltaPreamble 1100) [] { facts := [fact preambleFormat "A1", known spacingMu 1] }
  broken := answer _ (sets deltaPreamble 800) [] { facts := [fact preambleFormat "A1", known spacingMu 1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deltaPreambleByFormat.watch : Watch deltaPreambleByFormat where read := look (answeringAll "deltaPreambleByFormat" (fun s => s.isDeed "sets" deltaPreamble))

def givesMaskIndex (parameter : String) (index : Int) : Act := { verb := "gives the PRACH mask index", name := parameter, numbers := [index] }
/-- A PRACH mask index, in a PDCCH order, in a cell switch command or in a parameter of RRC, is from 0 to 10; the values 11 to 15 are reserved. -/
abbrev maskIndexNotReserved : Rule (Answer "maskIndexNotReserved") where
  sources := [⟨"38.321", "7.4"⟩]
  strength := .must
  actors := ["gNB"]
  applies x := x.act.num.isSome = true
  demands x := x.act.numbers.all (fun v => 0 ≤ v && v ≤ 10) = true
  respected := answer _ (givesMaskIndex "ssb-SharedRO-MaskIndex" 9) []
  broken := answer _ (givesMaskIndex "ssb-SharedRO-MaskIndex" 12) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maskIndexNotReserved.watch : Watch maskIndexNotReserved where read := look (answeringAll "maskIndexNotReserved" (fun s => s.isDeed "gives the PRACH mask index"))

def takesOccasion (index : Int) : Act := { verb := "takes the PRACH occasion of the SSB", numbers := [index] }
def maskOfOccasion := "PRACH mask index in force"
/-- The PRACH occasion taken for an SSB is one that the mask index in force allows: any for 0, the occasion of that index for 1 to 8, an even one for 9, an odd one for 10. -/
abbrev occasionByMask : Rule (Answer "occasionByMask") where
  sources := [⟨"38.321", "7.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.m.knows maskOfOccasion "").isSome = true ∧ x.act.num.isSome = true
  demands x := ∀ k ∈ x.m.knows maskOfOccasion "", x.act.numbers.all (maskAllows k) = true
  respected := answer _ (takesOccasion 4) [] { facts := [known maskOfOccasion 9] }
  broken := answer _ (takesOccasion 3) [] { facts := [known maskOfOccasion 9] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def occasionByMask.watch : Watch occasionByMask where read := look (answeringAll "occasionByMask" (fun s => s.isDeed "takes the PRACH occasion of the SSB"))

/-! ## The MAC entities of a UE -/

def setsUpEntities (ue : String) (groups : List String) : Act := { verb := "has its MAC entities", name := ue, value := ",".intercalate groups, numbers := [groups.length] }
def withScg := "configured with SCG"
def withDaps := "configured with DAPS handover"
/-- A UE configured with an SCG has two MAC entities, one for the MCG and one for the SCG. During a DAPS handover it has two, one for the source cell and one for the target cell. -/
abbrev macEntitiesOfUe : Rule (Answer "macEntitiesOfUe") where
  sources := [⟨"38.321", "4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.m.is (fact withScg) || x.m.is (fact withDaps)) = true
  demands x := (x.m.is (fact withScg) = true ∧ x.m.is (fact withDaps) = false → x.act.value = "MCG,SCG") ∧ (x.m.is (fact withDaps) = true ∧ x.m.is (fact withScg) = false → x.act.value = "source cell,target cell")
  respected := answer _ (setsUpEntities "UE" ["MCG", "SCG"]) [] { facts := [fact withScg] }
  broken := answer _ (setsUpEntities "UE" ["MCG"]) [] { facts := [fact withScg] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macEntitiesOfUe.watch : Watch macEntitiesOfUe where read := look (answeringAll "macEntitiesOfUe" (fun s => s.isDeed "has its MAC entities"))

/-- A timer, a parameter or a variable that one MAC entity takes from the other one. -/
def takesFromOther (what : String) : Act := { verb := "takes from the other MAC entity of the UE", name := what }
def sharedByText := "shared between the MAC entities by a clause of its own"
/-- The MAC entities of a UE work independently, and each has its own timers, parameters, Serving Cells, C-RNTI, radio bearers, logical channels, LCGs and HARQ entities: one takes none of them from the other, except where a clause says so. -/
abbrev macEntitiesIndependent : Rule (Answer "macEntitiesIndependent") where
  sources := [⟨"38.321", "4.2.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name ≠ ""
  demands x := x.m.is (fact sharedByText "" x.act.name) = true
  respected := answer _ (takesFromOther "power headroom of the SpCell") [] { facts := [fact sharedByText "" "power headroom of the SpCell"] }
  broken := answer _ (takesFromOther "timeAlignmentTimer") []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def macEntitiesIndependent.watch : Watch macEntitiesIndependent where read := look (answeringAll "macEntitiesIndependent" (fun s => s.isDeed "takes from the other MAC entity of the UE"))

/-- The transport channels that a MAC entity has on a cell, with their numbers: DL-SCH, UL-SCH, RACH. -/
def hasChannels (cell : String) (numbers : List Int) : Act := { verb := "has the DL-SCH, UL-SCH and RACH of a cell", about := cell, numbers }
def cellRole := "kind of the cell for the MAC entity"
/-- A MAC entity has one DL-SCH, one UL-SCH and one RACH on its SpCell; one DL-SCH, no or one UL-SCH and no or one RACH on each SCell; no or one RACH on each LTM candidate cell. -/
abbrev transportChannelsOfCell : Rule (Answer "transportChannelsOfCell") where
  sources := [⟨"38.321", "4.2.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := ["SpCell", "SCell", "LTM candidate cell"].any (fun k => x.m.is (fact cellRole k x.act.about)) = true ∧ x.act.numbers.length = 3
  demands x := (x.m.is (fact cellRole "SpCell" x.act.about) = true → x.act.numbers = [1, 1, 1]) ∧ (x.m.is (fact cellRole "SCell" x.act.about) = true → x.act.numbers.take 1 = [1] ∧ x.act.numbers.all (fun n => n == 0 || n == 1) = true)
    ∧ (x.m.is (fact cellRole "LTM candidate cell" x.act.about) = true → (x.act.numbers.drop 2).all (fun n => n == 0 || n == 1) = true)
  respected := answer _ (hasChannels "cell 1" [1, 1, 0]) [] { facts := [fact cellRole "SCell" "cell 1"] }
  broken := answer _ (hasChannels "cell 1" [1, 2, 0]) [] { facts := [fact cellRole "SCell" "cell 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportChannelsOfCell.watch : Watch transportChannelsOfCell where read := look (answeringAll "transportChannelsOfCell" (fun s => s.isDeed "has the DL-SCH, UL-SCH and RACH of a cell"))

def constantsSubject : Subject where
  title := "MAC constants: RNTIs, backoff, preamble formats, mask indexes; the MAC entities of a UE"
  members := [⟨rntiValue.watch⟩, ⟨rntiUsage.watch⟩, ⟨backoffParameter.watch⟩, ⟨deltaPreambleByFormat.watch⟩, ⟨maskIndexNotReserved.watch⟩, ⟨occasionByMask.watch⟩, ⟨macEntitiesOfUe.watch⟩, ⟨macEntitiesIndependent.watch⟩, ⟨transportChannelsOfCell.watch⟩]
  scenario := exhibit 1 rntiValue.respected .deed ++ exhibit 2 rntiUsage.respected .deed ++ exhibit 3 backoffParameter.respected ++ exhibit 4 deltaPreambleByFormat.respected .deed ++ exhibit 5 maskIndexNotReserved.respected .deed ++ exhibit 6 occasionByMask.respected .deed ++ exhibit 7 macEntitiesOfUe.respected .deed ++ exhibit 8 macEntitiesIndependent.respected .deed ++ exhibit 9 transportChannelsOfCell.respected .deed
  together := Or.inr (by decide +kernel)

end FiveG.Mac
