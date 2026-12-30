import FiveG.Mac.Control

/-! Transmission and reception without dynamic scheduling (38.321 5.8.1, 5.8.1a, 5.8.2), and the supplementary uplink (5.16).
The activation and deactivation by the PDCCH are in `Downlink.lean` and `Uplink.lean`, with the HARQ processes of configured assignments and grants.

A configuration has a name (`"SPS0"`, `"CG0"`), and its parameters are configured about it. Periodicities of configured grants are in symbols, those of SPS in ms, as a fraction `[numerator, denominator]` when they are not whole. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## The times of configured assignments and grants -/

/-- Where a configured assignment or grant was last (re-)initialised: SFN, slot, and for an uplink grant the symbol, of its first PDSCH transmission or its first PUSCH transmission opportunity. -/
def initialisedAt (config : String) (time : List Int) : Act := { verb := "knows", name := "time of the first transmission since the initialisation", about := config, numbers := time }
def nextAssignment := "next configured downlink assignment"
def nextGrant := "next configured uplink grant"
/-- The entity considers the N-th configured downlink assignment of the configuration, on this cell, to occur in this SFN and slot. -/
def placesAssignment (config c : String) (n sfn slot : Int) : Act := { verb := "sets", name := nextAssignment, value := c, about := config, numbers := [n, sfn, slot] }
/-- The entity considers the M-th configured uplink grant (1 is the first) of the N-th period of the configuration, on this cell, to occur in this H-SFN, SFN, slot and symbol. The H-SFN counts only with cg-SDT-PeriodicityExt. -/
def placesGrant (config c : String) (n m hsfn sfn slot symbol : Int) : Act := { verb := "sets", name := nextGrant, value := c, about := config, numbers := [n, m, hsfn, sfn, slot, symbol] }

def symbolsPerSlot (m : Memory) (c : String) : Option Int := m.knows "numberOfSymbolsPerSlot" c
def slotsPerFrame (m : Memory) (c : String) : Option Int := m.knows "numberOfSlotsPerFrame" c

/-- Whether the N-th assignment is placed where the formula puts it, and follows the one placed before: the next number, or a count that begins anew (at 0, or at 1 as the text does not say) after an initialisation. `none` when a value of the formula is not known. -/
def assignmentPlaced (x : Answer "spsTime") : Option Bool :=
  let first := (x.m.get "knows" "time of the first transmission since the initialisation" x.act.about).map (·.numbers)
  match slotsPerFrame x.m x.act.value, (x.m.config "periodicity" x.act.about).map (·.numbers), first, x.act.numbers with
  | some n, some (num :: rest), some (sfn0 :: slot0 :: _), [k, sfn, slot] =>
    let den := rest.headD 1
    let follows := k == 0 || k == 1 || (x.m.number nextAssignment x.act.about).all fun before => k == before + 1
    some (decide (0 ≤ k ∧ 0 ≤ sfn ∧ sfn < 1024 ∧ 0 ≤ slot ∧ slot < n) && (10 * den * (n * sfn + slot)) == (10 * den * (n * sfn0 + slot0) + k * num * n) % (10 * den * 1024 * n) && follows)
  | _, _, _, _ => none

/-- After a downlink assignment is configured for SPS, or for MBS SPS, the entity considers its occurrences one after the other: the N-th is in the slot whose number, counted from SFN 0 of the Serving Cell, is that of the first PDSCH transmission since the (re-)initialisation plus N periodicities, modulo the slots of 1024 frames. -/
abbrev spsOccurrence : Rule (Answer "spsTime") where
  sources := [⟨"38.321", "5.8.1"⟩, ⟨"38.321", "5.8.1a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (assignmentPlaced x).isSome
  demands x := assignmentPlaced x = some true
  respected := answer "spsTime" (placesAssignment "SPS0" "PCell" 3 1 3) [] { facts := [known "numberOfSlotsPerFrame" 20 "PCell", configured "periodicity" [10] "SPS0", initialisedAt "SPS0" [1022, 3]] }
  broken := answer "spsTime" (placesAssignment "SPS0" "PCell" 3 1 4) [] { facts := [known "numberOfSlotsPerFrame" 20 "PCell", configured "periodicity" [10] "SPS0", initialisedAt "SPS0" [1022, 3]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spsOccurrence.watch : Watch spsOccurrence where read := look (answering "spsTime" (deedIs "sets" nextAssignment))

def cgTypeOne := "configured grant Type 1"
def cgTypeTwo := "configured grant Type 2"
/-- The configuration is a configured grant of this type. -/
def grantOfType (config type : String) : Act := fact "a configured grant of the type" type config
def typeOfGrant (m : Memory) (config : String) : String := ((m.get "is" "a configured grant of the type" config).map (·.value)).getD ""

/-- The symbol, counted from the start of the SFN cycle (of the H-SFN cycle with cg-SDT-PeriodicityExt), where a configured grant Type 1 starts, and its period in symbols: SFN = timeReferenceSFN, preceded by timeReferenceHyperSFN with cg-SDT-PeriodicityExt, plus timeDomainOffset slots, plus S.
A reference that is not configured is 0 (38.331). -/
def typeOneStart (m : Memory) (c config : String) : Option (Int × Int) :=
  let ext := m.param "cg-SDT-PeriodicityExt" config; let ref := (m.param "timeReferenceSFN" config).getD 0
  let frame := if ext.isSome then (m.param "timeReferenceHyperSFN" config).getD 0 * 1024 + ref else ref
  match slotsPerFrame m c, symbolsPerSlot m c, m.param "timeDomainOffset" config, m.param "S" config, ext <|> m.param "periodicity" config with
  | some n, some y, some offset, some s, some period => some ((frame * n + offset) * y + s, period)
  | _, _, _, _, _ => none
/-- The same for a configured grant Type 2: the symbol where it was last initialised. -/
def typeTwoStart (m : Memory) (c config : String) : Option (Int × Int) :=
  match slotsPerFrame m c, symbolsPerSlot m c, (m.get "knows" "time of the first transmission since the initialisation" config).map (·.numbers), m.param "periodicity" config with
  | some n, some y, some [sfn, slot, symbol], some period => some ((sfn * n + slot) * y + symbol, period)
  | _, _, _, _ => none

/-- Whether the M-th grant of the N-th period is placed where the formula puts it, M is one of the grants of the period, and it follows the one placed before: the next grant of the period, the first of the next period, or the very first after an initialisation. `none` when a value of the formula is not known. -/
def grantPlaced (x : Answer "cgTime") : Option Bool :=
  let m := x.m; let config := x.act.about; let c := x.act.value; let ty := typeOfGrant m config
  let start := if ty == cgTypeOne then typeOneStart m c config else if ty == cgTypeTwo then typeTwoStart m c config else none
  match start, slotsPerFrame m c, symbolsPerSlot m c, x.act.numbers with
  | some (first, period), some n, some y, [k, i, hsfn, sfn, slot, symbol] =>
    let ext := ty == cgTypeOne && m.has "cg-SDT-PeriodicityExt" config
    let frame := if ext then hsfn * 1024 + sfn else sfn; let cycle := (if ext then 1024 * 1024 else 1024) * n * y
    let last := (m.param "nrofSlotsInCG-Period" config).getD 1
    let follows := (k == 0 && i == 1) || ((m.value nextGrant config).map (·.numbers)).all fun b => (b.headD 0 == k && b.getD 1 0 + 1 == i) || (b.headD 0 + 1 == k && i == 1)
    some (decide (0 ≤ k ∧ 1 ≤ i ∧ i ≤ last ∧ 0 ≤ sfn ∧ sfn < 1024 ∧ 0 ≤ slot ∧ slot < n ∧ 0 ≤ symbol ∧ symbol < y) && (!ext || decide (0 ≤ hsfn ∧ hsfn < 1024))
      && (frame * n + slot) * y + symbol == (first + k * period + (i - 1) * y) % cycle && follows)
  | _, _, _, _ => none

/-- The facts of a configured grant Type 1 on a cell of 20 slots a frame and 14 symbols a slot, for examples: a start in slot 2, symbol 0, and a period of 10 slots. -/
def exampleTypeOne : List Act := [known "numberOfSlotsPerFrame" 20 "PCell", known "numberOfSymbolsPerSlot" 14 "PCell", grantOfType "CG0" cgTypeOne, configured "timeDomainOffset" [2] "CG0", configured "S" [0] "CG0", configured "periodicity" [140] "CG0"]

/-- After an uplink grant is configured for a configured grant, the entity considers its occurrences one after the other. The configured uplink grant of the N-th period (N from 0), or the first one of the period for a multi-PUSCH configured grant, is in the symbol that comes N periods after the start, modulo the symbols of 1024 frames.
The start is, for Type 1, S symbols after timeDomainOffset slots after SFN timeReferenceSFN; for Type 2, the symbol of the first PUSCH transmission opportunity since the (re-)initialisation. For Type 1 with cg-SDT-PeriodicityExt, this value is the period, the start is counted from timeReferenceHyperSFN too, and the modulo is 1024 times longer.
For a multi-PUSCH configured grant, the M-th grant of a period, M up to nrofSlotsInCG-Period, is M − 1 slots after the first; without nrofSlotsInCG-Period a period has one. -/
abbrev cgOccurrence : Rule (Answer "cgTime") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (grantPlaced x).isSome
  demands x := grantPlaced x = some true
  respected := answer "cgTime" (placesGrant "CG0" "PCell" 3 1 0 1 12 0) [] { facts := exampleTypeOne }
  broken := answer "cgTime" (placesGrant "CG0" "PCell" 3 1 0 1 13 0) [] { facts := exampleTypeOne }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgOccurrence.watch : Watch cgOccurrence where read := look (answering "cgTime" (deedIs "sets" nextGrant))

/-! The other cases of the formula, checked on values worked out by hand: the extended periodicity, Type 2 across the end of the SFN cycle, the third grant of a multi-PUSCH period, and a fourth one that it does not have. -/
example : grantPlaced (answer "cgTime" (placesGrant "CG0" "PCell" 1 1 1 0 2 0) [] { facts := configured "cg-SDT-PeriodicityExt" [286720] "CG0" :: exampleTypeOne }) = some true := by decide +kernel
example : grantPlaced (answer "cgTime" (placesGrant "CG1" "PCell" 1 1 0 0 3 5) [] { facts := [known "numberOfSlotsPerFrame" 20 "PCell", known "numberOfSymbolsPerSlot" 14 "PCell", grantOfType "CG1" cgTypeTwo, initialisedAt "CG1" [1023, 13, 5], configured "periodicity" [140] "CG1"] }) = some true := by decide +kernel
example : grantPlaced (answer "cgTime" (placesGrant "CG0" "PCell" 0 3 0 0 4 0) [] { facts := configured "nrofSlotsInCG-Period" [3] "CG0" :: exampleTypeOne }) = some true := by decide +kernel
example : grantPlaced (answer "cgTime" (placesGrant "CG0" "PCell" 0 4 0 0 5 0) [] { facts := configured "nrofSlotsInCG-Period" [3] "CG0" :: exampleTypeOne }) = some false := by decide +kernel

def additionalAllocation := "additional PUSCH allocation of the configured grant"
def occurring := "occurring"
/-- With cg-nrofPUSCH-InSlot or cg-nrofSlots configured for a configured grant of either type, the entity considers that an uplink grant also occurs in each of the additional PUSCH allocations that TS 38.214 6.1.2.3 gives. -/
abbrev cgAdditionalAllocations : Rule (Answer "cgAdditional") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.m.has "cg-nrofPUSCH-InSlot" x.act.about || x.m.has "cg-nrofSlots" x.act.about) = true
  demands x := x.fulfils (considers configuredGrant occurring x.act.about) = true
  respected := answer "cgAdditional" (reaches additionalAllocation "CG0") [considers configuredGrant occurring "CG0"] { facts := [configured "cg-nrofSlots" [4] "CG0"] }
  broken := answer "cgAdditional" (reaches additionalAllocation "CG0") [] { facts := [configured "cg-nrofSlots" [4] "CG0"] } [considers configuredGrant occurring "CG0"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgAdditionalAllocations.watch : Watch cgAdditionalAllocations where read := look (answering "cgAdditional" fun s => causeIs "reaches" s && s.act.name == additionalAllocation)

/-! ## Configuration and release -/

/-- Upper layers configure a configured grant of this type for a BWP (its identifier; 0 is the initial BWP) of a cell; `frame`, `hyperframe`: the SFN and H-SFN at the reception, counted without going back to 0. Its parameters are said before, as facts. -/
def setsUpGrant (type c config : String) (bwp : Int) (frame hyperframe : Int := 0) : Act :=
  { verb := "is given a configured grant by upper layers", name := type, value := c, about := config, numbers := [bwp, frame, hyperframe] }
def bwpLabel (c : String) (bwp : Int) : String := c ++ " BWP " ++ toString bwp
/-- The configuration belongs to this BWP of a cell, such as `bwpLabel "PCell" 0`. -/
def grantOnBwp (config bwp : String) : Act := fact "a configured grant of the BWP" bwp config
/-- What the configured grant is configured for: `cgSdtProcedure`, `ltmCellSwitch` (RACH-less) or `rachLessHoName`. -/
def grantFor (config purpose : String) : Act := fact ("a configured grant for the " ++ purpose) "" config
/-- The entity takes, for the reference `timeReferenceSFN` or `timeReferenceHyperSFN` of a configuration, this frame or hyperframe, counted as in `setsUpGrant`. -/
def takesReference (parameter config : String) (at_ : Int) : Act := { verb := "takes as reference", name := parameter, about := config, numbers := [at_] }
def readSetup := look (answering "cgSetup" (causeIs "is given a configured grant by upper layers"))

/-- When upper layers configure a configured grant Type 1 for a BWP of a Serving Cell, the entity stores the uplink grant they provide as a configured uplink grant of this BWP, and initialises or re-initialises it to start in the symbol that timeDomainOffset, timeReferenceSFN and S give and to come back with periodicity;
with cg-SDT-PeriodicityExt configured, the start depends on timeReferenceHyperSFN too, and the grant comes back with cg-SDT-PeriodicityExt. -/
abbrev cgTypeOneStored : Rule (Answer "cgSetup") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name = cgTypeOne
  demands x := x.meets [{ keepsConfigured uplinkGrant x.act.value with value := bwpLabel x.act.value ((x.act.at 0).getD 0) }, initialisesConfigured configuredGrant x.act.value x.act.about] = true
    ∧ ∀ a ∈ x.did, a.verb = "initialises or re-initialises" → a.value = x.act.about → a.numbers ≠ [] → ∀ s ∈ typeOneStart x.m x.act.value x.act.about, a.numbers = [s.1, s.2]
  respected := answer "cgSetup" (setsUpGrant cgTypeOne "PCell" "CG0" 1) [{ keepsConfigured uplinkGrant "PCell" with value := "PCell BWP 1" }, { initialisesConfigured configuredGrant "PCell" "CG0" with numbers := [28, 140] }] { facts := exampleTypeOne }
  broken := answer "cgSetup" (setsUpGrant cgTypeOne "PCell" "CG0" 1) [{ keepsConfigured uplinkGrant "PCell" with value := "PCell BWP 1" }, { initialisesConfigured configuredGrant "PCell" "CG0" with numbers := [0, 140] }] { facts := exampleTypeOne }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgTypeOneStored.watch : Watch cgTypeOneStored where read := readSetup

/-- For timeReferenceSFN of a configured grant Type 1, the UE takes the last frame before the reception of the configuration whose SFN is the value configured; for timeReferenceHyperSFN, the last hyperframe whose H-SFN is the value configured. -/
abbrev cgTimeReference : Rule (Answer "cgSetup") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["UE", "MAC entity"]
  applies x := x.act.name = cgTypeOne ∧ (x.did.any fun a => a.verb == "takes as reference" && a.about == x.act.about) = true
  demands x := ∀ a ∈ x.did, a.verb = "takes as reference" → a.about = x.act.about →
    ∀ r ∈ a.num, ∀ now ∈ x.act.at (if a.name == "timeReferenceHyperSFN" then 2 else 1), r % 1024 = (x.m.param a.name x.act.about).getD 0 ∧ r ≤ now ∧ now - r ≤ 1024
  respected := answer "cgSetup" (setsUpGrant cgTypeOne "PCell" "CG0" 1 2000 1) [{ keepsConfigured uplinkGrant "PCell" with value := "PCell BWP 1" }, initialisesConfigured configuredGrant "PCell" "CG0", takesReference "timeReferenceSFN" "CG0" 1536] { facts := configured "timeReferenceSFN" [512] "CG0" :: exampleTypeOne }
  broken := answer "cgSetup" (setsUpGrant cgTypeOne "PCell" "CG0" 1 2000 1) [takesReference "timeReferenceSFN" "CG0" 512] { facts := configured "timeReferenceSFN" [512] "CG0" :: exampleTypeOne }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgTimeReference.watch : Watch cgTimeReference where read := readSetup

/-- For CG-SDT, for a RACH-less LTM cell switch and for a RACH-less handover, RRC configures only configured grants Type 1; and those for CG-SDT only on the initial BWP. -/
abbrev cgPurposeTypes : Rule (Answer "cgSetup") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["RRC"]
  applies x := ([cgSdtProcedure, ltmCellSwitch, rachLessHoName].any fun p => x.m.is (grantFor x.act.about p)) = true
  demands x := x.act.name = cgTypeOne ∧ (x.m.is (grantFor x.act.about cgSdtProcedure) = true → x.act.at 0 = some 0)
  respected := answer "cgSetup" (setsUpGrant cgTypeOne "PCell" "CG0" 0) [] { facts := [grantFor "CG0" cgSdtProcedure] }
  broken := answer "cgSetup" (setsUpGrant cgTypeOne "PCell" "CG0" 1) [] { facts := [grantFor "CG0" cgSdtProcedure] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgPurposeTypes.watch : Watch cgPurposeTypes where read := readSetup

/-- RRC may configure a configured grant on a BWP that already has one of the other type, and may make a configured grant of either type a multi-PUSCH one (nrofSlotsInCG-Period). -/
abbrev cgTypesTogether : Rule (Answer "cgSetup") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .may
  actors := ["RRC"]
  applies x := x.act.name = cgTypeOne ∨ x.act.name = cgTypeTwo
  demands x := x.m.has "nrofSlotsInCG-Period" x.act.about = true ∨ (x.m.facts.any fun f => f.name == "a configured grant of the BWP" && f.value == bwpLabel x.act.value ((x.act.at 0).getD 0) && f.about != x.act.about
    && [cgTypeOne, cgTypeTwo].contains (typeOfGrant x.m f.about) && typeOfGrant x.m f.about != x.act.name) = true
  respected := answer "cgSetup" (setsUpGrant cgTypeOne "PCell" "CG0" 0) [] { facts := [grantFor "CG0" cgSdtProcedure, grantOnBwp "CG1" "PCell BWP 0", grantOfType "CG1" cgTypeTwo] }
  broken := answer "cgSetup" (setsUpGrant cgTypeOne "PCell" "CG0" 0) [] { facts := [grantOnBwp "CG1" "PCell BWP 0", grantOfType "CG1" cgTypeOne] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgTypesTogether.watch : Watch cgTypesTogether where read := readSetup

def spsWord := "SPS"
def mbsSpsWord := "MBS SPS"
def releaseOf (what : String) : String := "release of " ++ what
def releasesConfigurations (config : String) : Act := { verb := "releases", name := "all the corresponding configurations", about := config }
/-- When upper layers release an SPS, an MBS SPS or a configured uplink grant, all the corresponding configurations are released; for a configured uplink grant, all the corresponding uplink grants are also cleared. -/
abbrev configuredReleased : Rule (Answer "cgRelease") where
  sources := [⟨"38.321", "5.8.1"⟩, ⟨"38.321", "5.8.1a"⟩, ⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.says [releasesConfigurations x.act.about, clears configuredUplinkGrants x.act.about] = true
  demands x := x.meets (releasesConfigurations x.act.about :: if x.act.name == releaseOf configuredGrant then [clears configuredUplinkGrants x.act.about] else []) = true
  respected := answer "cgRelease" (fromUpper (releaseOf configuredGrant) "CG0") [releasesConfigurations "CG0", clears configuredUplinkGrants "CG0"]
  broken := answer "cgRelease" (fromUpper (releaseOf configuredGrant) "CG0") [releasesConfigurations "CG0"] {} [clears configuredUplinkGrants "CG0"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configuredReleased.watch : Watch configuredReleased where read := look (answering "cgRelease" fun s => causeIs "is told by upper layers" s && [releaseOf spsWord, releaseOf mbsSpsWord, releaseOf configuredGrant].contains s.act.name)

/-- The configuration is an MBS SPS of this cell. -/
def mbsSpsOf (config c : String) : Act := fact "an MBS SPS of the cell" c config
/-- RRC configures an MBS SPS on this cell. -/
def setsUpMbsSps (c config : String) : Act := { verb := "is given an MBS SPS by upper layers", value := c, about := config }
/-- RRC configures MBS SPS on one Serving Cell: never on a cell while another one has an MBS SPS. -/
abbrev mbsSpsOneCell : Rule (Answer "spsSetup") where
  sources := [⟨"38.321", "5.8.1a"⟩]
  strength := .must
  actors := ["RRC"]
  applies x := x.act.value ≠ ""
  demands x := (x.m.facts.all fun f => !(f.verb == "is" && f.name == "an MBS SPS of the cell" && f.about != x.act.about) || f.value == x.act.value) = true
  respected := answer "spsSetup" (setsUpMbsSps "PCell" "SPS1") [] { facts := [mbsSpsOf "SPS0" "PCell"] }
  broken := answer "spsSetup" (setsUpMbsSps "SCell1" "SPS1") [] { facts := [mbsSpsOf "SPS0" "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsSpsOneCell.watch : Watch mbsSpsOneCell where read := look (answering "spsSetup" (causeIs "is given an MBS SPS by upper layers"))

/-- MBS SPS is for UEs in RRC_CONNECTED only: in RRC_INACTIVE, a UE receives nothing in a PDSCH duration of an MBS SPS, neither telling the physical layer to receive it nor giving it to the HARQ entity. -/
abbrev mbsSpsConnectedOnly : Rule (Answer "spsMbsUse") where
  sources := [⟨"38.321", "5.8.1a"⟩]
  strength := .must
  actors := ["UE", "MAC entity"]
  applies x := x.m.is (mbsSpsOf x.act.name x.act.value) = true ∧ x.m.is rrcInactive = true
  demands x := (x.did.all fun a => a.verb != "delivers to the HARQ entity" && !(a.verb == "instructs the physical layer" && a.name == receiveConfigured)) = true
  respected := answer "spsMbsUse" (configuredDl "PCell" "SPS1" 10 3 false) [] { facts := [mbsSpsOf "SPS1" "PCell", rrcInactive] }
  broken := answer "spsMbsUse" (configuredDl "PCell" "SPS1" 10 3 false) [instructs receiveConfigured "PCell"] { facts := [mbsSpsOf "SPS1" "PCell", rrcInactive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsSpsConnectedOnly.watch : Watch mbsSpsConnectedOnly where read := look (answering "spsMbsUse" (causeIs "reaches a PDSCH duration of a configured downlink assignment"))

/-! ## Several configurations -/

/-- The PDCCH activates or deactivates a DL SPS or a configured grant Type 2: it is for the CS-RNTI, with NDI 0. -/
def isConfiguredSignal (s : Step) : Bool :=
  s.saying == .cause && s.act.name == csRnti && s.act.at 0 == some 0
  && ((s.act.verb == "receives a downlink assignment" && (s.act.flagged 1 dlFlags spsActivation || s.act.flagged 1 dlFlags spsDeactivation))
    || (s.act.verb == "receives an uplink grant" && (s.act.flagged 1 grantFlags cgActivation || s.act.flagged 1 grantFlags cgDeactivation)))
/-- What activation and deactivation do to configured assignments and grants. -/
def changesConfigured (a : Act) : Bool :=
  a.verb == "stores as configured" || (a.verb == "initialises or re-initialises" && (a.name == configuredAssignment || a.name == configuredGrant)) || (a.verb == "clears" && (a.name == configuredAssignment || a.name == configuredUplinkGrants))
/-- DL SPS, and configured grants Type 2, are activated and deactivated for each Serving Cell apart: the PDCCH that does it for one cell stores, initialises and clears nothing for another. -/
abbrev activationPerCell : Rule (Answer "cgPerCell") where
  sources := [⟨"38.321", "5.8.1"⟩, ⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.did.any changesConfigured) = true
  demands x := (x.did.all fun a => !changesConfigured a || a.about == x.act.value) = true
  respected := answer "cgPerCell" (dlAssignment csRnti "PCell" "PCell HARQ 0" 0 [spsDeactivation]) [clears configuredAssignment "PCell"]
  broken := answer "cgPerCell" (dlAssignment csRnti "PCell" "PCell HARQ 0" 0 [spsDeactivation]) [clears configuredAssignment "PCell", clears configuredAssignment "SCell1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def activationPerCell.watch : Watch activationPerCell where read := look (answering "cgPerCell" isConfiguredSignal)

/-- This configured downlink assignment or uplink grant (`configuredAssignment`, `configuredGrant`) is active, on the active BWP of the cell. -/
def activeConfigured (what config c : String) : Act := fact ("active: " ++ what) c config
/-- Several configured downlink assignments, of SPS or MBS SPS, and several configured grants may be active at once in the same BWP: one is initialised while another is active there, and the other stays. -/
abbrev severalActive : Rule (Answer "cgSeveral") where
  sources := [⟨"38.321", "5.8.1"⟩, ⟨"38.321", "5.8.1a"⟩, ⟨"38.321", "5.8.2"⟩]
  strength := .may
  actors := ["MAC entity"]
  applies x := x.act.name = configuredAssignment ∨ x.act.name = configuredGrant
  demands x := (x.m.facts.any fun f => f.verb == "is" && f.name == "active: " ++ x.act.name && f.value == x.act.about && f.about != x.act.value && x.act.value != "" && !x.did.any (fun a => a.verb == "clears" && a.about == f.about)) = true
  respected := answer "cgSeveral" (initialisesConfigured configuredGrant "PCell" "CG1") [] { facts := [activeConfigured configuredGrant "CG0" "PCell"] }
  broken := answer "cgSeveral" (initialisesConfigured configuredGrant "PCell" "CG1") [clears configuredUplinkGrants "CG0"] { facts := [activeConfigured configuredGrant "CG0" "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalActive.watch : Watch severalActive where read := look (answering "cgSeveral" (deedIs "initialises or re-initialises"))

/-! ## The grants that may be used -/

def saidUnused := "indicated to lower layers as unused"
def meetsValidity := "meets the validity conditions of a multi-PUSCH configured grant"
def grantComesFlags : List String := [saidUnused, meetsValidity]
/-- A configured uplink grant of this configuration comes; the flags say whether the entity told lower layers that it is unused for PUSCH, and whether it meets the conditions of TS 38.214 6.1. -/
def grantComes (config : String) (fl : List String := []) : Act := reaches configuredGrant config (flags grantComesFlags fl)
def availableForUse := "available for use"
/-- The entity takes the UL-SCH resource of the configured uplink grant into account in a procedure, such as the reception of grants or scheduling requests. -/
def countsGrant (config : String) : Act := { verb := "takes into account the UL-SCH resource", name := configuredGrant, about := config }
def grantAvailable (x : Answer "cgAvailability") : Bool :=
  (!x.m.has "nrofBitsInUTO-UCI" x.act.about || !x.act.flagged 0 grantComesFlags saidUnused) && (!x.m.has "nrofSlotsInCG-Period" x.act.about || x.act.flagged 0 grantComesFlags meetsValidity)
def readGrantComes := look (answering "cgAvailability" fun s => causeIs "reaches" s && s.act.name == configuredGrant)

/-- A configured uplink grant is considered available for use when, if its configured grant has UTO-UCI, it was not indicated to lower layers as unused for PUSCH, and, if its configured grant is a multi-PUSCH one, it meets the validity conditions of TS 38.214 6.1. Otherwise it is not. -/
abbrev cgAvailable : Rule (Answer "cgAvailability") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.says [considers configuredGrant availableForUse x.act.about] = true
  demands x := x.exactly (considers configuredGrant availableForUse x.act.about) (grantAvailable x) = true
  respected := answer "cgAvailability" (grantComes "CG0") [considers configuredGrant availableForUse "CG0", countsGrant "CG0"]
  broken := answer "cgAvailability" (grantComes "CG0" [saidUnused]) [considers configuredGrant availableForUse "CG0"] { facts := [configured "nrofBitsInUTO-UCI" [4] "CG0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgAvailable.watch : Watch cgAvailable where read := readGrantComes

/-- The UL-SCH resource of a configured uplink grant that is not available for use has no part in the procedures of the entity: it is not taken into account, and no grant goes to the HARQ entity for it. -/
abbrev cgUnavailableLeftOut : Rule (Answer "cgAvailability") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := grantAvailable x = false
  demands x := (x.did.all fun a => a.verb != "delivers to the HARQ entity" && a.verb != "takes into account the UL-SCH resource") = true
  respected := { answer "cgAvailability" (grantComes "CG0" [saidUnused]) [] { facts := [configured "nrofBitsInUTO-UCI" [4] "CG0"] } with omitted := [considers configuredGrant availableForUse "CG0"] }
  broken := answer "cgAvailability" (grantComes "CG0" [saidUnused]) [countsGrant "CG0"] { facts := [configured "nrofBitsInUTO-UCI" [4] "CG0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgUnavailableLeftOut.watch : Watch cgUnavailableLeftOut where read := readGrantComes

def grantUse := "use of the configured uplink grant for PUSCH"
/-- The entity determines whether it is going to use, for a PUSCH transmission, the configured uplink grant in this place (1 is the next) among the coming valid occasions of the configuration; `data`, `others`: it took into account the amount of buffered data that can go on the available occasions of the configured grant, and the other available UL-SCH resources. -/
def determinesUse (config : String) (place : Int) (used data others : Bool) : Act := considers grantUse "" config [place, if used then 1 else 0, if data then 1 else 0, if others then 1 else 0]
/-- The indication to lower layers for the UTO-UCI. -/
def indicatesUse (config : String) (place : Int) (used : Bool) : Act := indicates lower grantUse config [place, if used then 1 else 0]
def withinUto (x : Answer "cgUto") : Bool := match x.m.param "nrofBitsInUTO-UCI" x.act.about, x.act.at 0 with
  | some n, some place => decide (1 ≤ place ∧ place ≤ n)
  | _, _ => false
def readUse := look (answering "cgUto" (deedIs "considers" grantUse))

/-- For a configured grant with UTO-UCI, once the entity has determined whether it is going to use one of the next nrofBitsInUTO-UCI valid occasions for PUSCH, it indicates this to lower layers. -/
abbrev utoIndicated : Rule (Answer "cgUto") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := withinUto x = true
  demands x := x.does (indicates lower grantUse x.act.about (x.act.numbers.take 2)) = true
  respected := answer "cgUto" (determinesUse "CG0" 2 false true true) [indicatesUse "CG0" 2 false] { facts := [configured "nrofBitsInUTO-UCI" [4] "CG0"] }
  broken := answer "cgUto" (determinesUse "CG0" 2 false true true) [indicatesUse "CG0" 2 true] { facts := [configured "nrofBitsInUTO-UCI" [4] "CG0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def utoIndicated.watch : Watch utoIndicated where read := readUse

/-- For a configured grant with UTO-UCI, the entity determines whether it is going to use one of the next nrofBitsInUTO-UCI valid occasions from at least the buffered data that the available occasions of the configured grant can carry and the other available UL-SCH resources. What else it considers is its own choice. -/
abbrev utoBasis : Rule (Answer "cgUto") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := withinUto x = true
  demands x := x.act.at 2 = some 1 ∧ x.act.at 3 = some 1
  respected := answer "cgUto" (determinesUse "CG0" 1 true true true) [indicatesUse "CG0" 1 true] { facts := [configured "nrofBitsInUTO-UCI" [4] "CG0"] }
  broken := answer "cgUto" (determinesUse "CG0" 1 true true false) [indicatesUse "CG0" 1 true] { facts := [configured "nrofBitsInUTO-UCI" [4] "CG0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def utoBasis.watch : Watch utoBasis where read := readUse

/-- This configured grant Type 1 of the cell, with its index, is the one of pusch-ResourceOfModeB, for CSI reports in mode B that the UE initiates. -/
def modeBGrant (config c : String) (index : Int) : Act := { fact "the configured grant of mode-B UE-initiated CSI reporting" c config with numbers := [index] }
/-- What started the answer uses the configured grant of mode B: its PUSCH duration, or a new transmission on a configured grant Type 1 with its index. -/
def onModeB (x : Answer "cgModeB") : Bool := x.m.facts.any fun f =>
  f.name == "the configured grant of mode-B UE-initiated CSI reporting" && f.value == x.act.value
  && (if x.act.verb == "reaches a PUSCH duration of a configured uplink grant" then f.about == x.act.name else configuredKind x.act.name && x.act.at 3 == some 1 && x.act.at 4 == f.num)
/-- The configured grant Type 1 for mode-B UE-initiated CSI reporting generates no MAC PDU for UL-SCH data: neither in its PUSCH duration nor for a new transmission on it. -/
abbrev modeBNoPdu : Rule (Answer "cgModeB") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := onModeB x = true
  demands x := (x.did.all fun a => a.verb != "generates a MAC PDU for the HARQ entity" && a.verb != "obtains the MAC PDU") = true
  respected := answer "cgModeB" (configuredUl "PCell" "CG3" 1 0 0 0 0) [] { facts := [modeBGrant "CG3" "PCell" 3] }
  broken := answer "cgModeB" (txInfo configuredGrant "PCell" "PCell HARQ 1" 1 14 0 true 3 (-1) (-1) 100) [generatesPdu "PCell HARQ 1"] { facts := [modeBGrant "CG3" "PCell" 3] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modeBNoPdu.watch : Watch modeBNoPdu where
  read := look (answering "cgModeB" fun s => causeIs "reaches a PUSCH duration of a configured uplink grant" s || causeIs "receives uplink transmission information for a new transmission" s)

/-! ## The SSB of a configured grant for CG-SDT, a RACH-less LTM cell switch or a RACH-less handover -/

/-- A configured uplink grant Type 1 comes, for this purpose (`cgSdtProcedure`, `ltmCellSwitch`, `rachLessHoName`), valid as TS 38.214 says and in a symbol of the formula, with the SSBs that correspond to it. For CG-SDT it is on the selected uplink carrier. -/
def ssbGrantComes (purpose config : String) (ssbs : List Int) : Act := { verb := "reaches a configured uplink grant tied to SSBs", name := purpose, about := config, numbers := ssbs }
/-- The SS-RSRP of an SSB. -/
def ssRsrpOf (i v : Int) : Act := known "SS-RSRP" v (toString i)
def ssbFact (what : String) (i : Int) (about : String := "") : Act := { fact what "" about with numbers := [i] }
/-- The SSB selected for the first transmission, now performed: the initial CG-SDT transmission with CCCH message, or the first PUSCH transmission of the RACH-less handover. -/
def ssbOfFirst (purpose : String) (i : Int) : Act := ssbFact "in possession of the SSB of the first transmission" i purpose
/-- The SSB selected for the previous CG-SDT transmission. -/
def ssbOfPrevious (i : Int) : Act := ssbFact "in possession of the SSB of the previous CG-SDT transmission" i
/-- The SSB of the TCI state that the (Enhanced) LTM Cell Switch Command MAC CE indicates: by its UL TCI state ID field when it is present, by its TCI state ID field otherwise. -/
def ssbOfCommand (i : Int) : Act := ssbFact "in possession of the SSB of the LTM cell switch command" i
/-- An SSB selected in the conditional LTM (5.36.3), or the SSB associated with a CSI-RS selected there. -/
def ssbOfCltm (i : Int) : Act := ssbFact "in possession of an SSB selected for conditional LTM" i (toString i)
def ssbIndexWord := "SSB index"
/-- The verdict on a configured uplink grant for CG-SDT, `considers configuredGrant validWord config`.
Differs: FiveG.Mac.validOccasion, the verdict on the PUSCH occasion of an MSGA, where this one is the verdict on a configured uplink grant -/
def validWord := "valid"
def notValidWord := "not valid"

def firstOf (m : Memory) (purpose : String) : Option Int := (m.get "is" "in possession of the SSB of the first transmission" purpose).bind (·.num)
/-- The SSBs among these with an SS-RSRP above the threshold configured; `none` when one of them, or the threshold, is not known. -/
def ssbsAbove (m : Memory) (threshold : String) (ssbs : List Int) : Option (List Int) :=
  (m.param threshold).bind fun th => if ssbs.all fun i => (m.knows "SS-RSRP" (toString i)).isSome then some (ssbs.filter fun i => (m.knows "SS-RSRP" (toString i)).any (· > th)) else none
def sdtThreshold := "cg-SDT-RSRP-ThresholdSSB"
def hoThreshold := "cg-RRC-RSRP-ThresholdSSB"

/-- The SSBs that the text lets the entity take for the grant; empty when the grant does not become valid; `none` when a value is not known. -/
def ssbChoices (x : Answer "cgSsb") : Option (List Int) :=
  let ssbs := x.act.numbers; let m := x.m; let again := fun (i : Int) => if ssbs.contains i then [i] else []
  if x.act.name == cgSdtProcedure then
    match firstOf m cgSdtProcedure, m.is cgSdtAnswered with
    | some i, false => some (again i)
    | none, _ => ssbsAbove m sdtThreshold ssbs
    | some _, true =>
      match (m.get "is" "in possession of the SSB of the previous CG-SDT transmission").bind (·.num) with
      | none => none
      | some p => match ssbsAbove m sdtThreshold ssbs, ssbsAbove m sdtThreshold [p] with
        | some l, some [] => some l
        | some _, some _ => some (again p)
        | _, _ => none
  else if x.act.name == ltmCellSwitch then
    some (ssbs.filter fun i => m.is (ssbOfCommand i) && (m.get "is" (ssbOfCommand i).name).bind (·.num) == some i || m.is (ssbOfCltm i))
  else match firstOf m rachLessHoName with
    | some i => some (again i)
    | none => ssbsAbove m hoThreshold ssbs

/-- The grant became valid with one of the choices: this SSB, and no other, is selected and indicated to lower layers, and the grant is considered valid; or, without a choice, nothing of this is done. -/
def ssbTaken (x : Answer "cgSsb") (choices : List Int) (selection : Bool) : Bool :=
  let valid := considers configuredGrant validWord x.act.about; let told := x.did.filter fun a => a.verb == "indicates" && a.value == lower && a.name == ssbIndexWord
  let picked := x.did.filter fun a => a.verb == "selects" && a.name == ssb
  if choices.isEmpty then !x.does valid && told.isEmpty && picked.isEmpty
  else x.fulfils valid && !x.does (considers configuredGrant notValidWord x.act.about) && !(selection && x.omitted.any fun a => a.verb == "selects" && a.name == ssb)
    && choices.any fun i => !told.isEmpty && told.all (·.numbers == [i]) && picked.all (·.numbers == [i])
def readSsbGrant := look (answering "cgSsb" (causeIs "reaches a configured uplink grant tied to SSBs"))
/-- What the entity does when it takes this SSB. -/
def takesSsb (config : String) (i : Int) : List Act := [selects ssb "" [i], indicates lower ssbIndexWord "" [i], considers configuredGrant validWord config]

/-- During a CG-SDT procedure, a configured uplink grant for it is considered valid, with an SSB selected for it whose index is indicated to lower layers, in these cases only.
The initial transmission with CCCH message was performed and no PDCCH for the C-RNTI came since: the grant corresponds to the SSB of that transmission, which is taken. Otherwise, one of its SSBs has an SS-RSRP above cg-SDT-RSRP-ThresholdSSB, and:
for the initial transmission, one of these is taken, whichever; after a PDCCH for the C-RNTI, the SSB of the previous CG-SDT transmission when it is above the threshold and belongs to the grant, or any SSB of the grant above the threshold when that previous SSB is not above it. When the previous SSB is above the threshold but not one of the grant, the grant does not become valid. -/
abbrev sdtGrantSsb : Rule (Answer "cgSsb") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name = cgSdtProcedure ∧ x.m.is cgSdtOngoing = true ∧ (ssbChoices x).isSome
  demands x := ∀ l ∈ ssbChoices x, ssbTaken x l true = true
  respected := answer "cgSsb" (ssbGrantComes cgSdtProcedure "CG0" [1, 2]) (takesSsb "CG0" 2) { facts := [cgSdtOngoing, configured sdtThreshold [-10000], ssRsrpOf 1 (-11000), ssRsrpOf 2 (-9000)] }
  broken := answer "cgSsb" (ssbGrantComes cgSdtProcedure "CG0" [1, 2]) (takesSsb "CG0" 1) { facts := [cgSdtOngoing, configured sdtThreshold [-10000], ssRsrpOf 1 (-11000), ssRsrpOf 2 (-9000)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdtGrantSsb.watch : Watch sdtGrantSsb where read := readSsbGrant

/-- During a RACH-less LTM cell switch, conditional or not, a configured uplink grant for it is considered valid, and the index of the SSB indicated to lower layers, when one of its SSBs is the one of the TCI state in the (Enhanced) LTM Cell Switch Command MAC CE, which is then selected,
or the one selected for conditional LTM (or associated with the CSI-RS selected there). Otherwise it is considered not valid. -/
abbrev ltmGrantSsb : Rule (Answer "cgSsb") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name = ltmCellSwitch ∧ (x.m.is rachLessLtmOngoing || x.m.is rachLessCltmOngoing) = true
  demands x := ∀ l ∈ ssbChoices x, ssbTaken x l (l.any fun i => (x.m.get "is" (ssbOfCommand i).name).bind (·.num) == some i) = true ∧ (l = [] → x.fulfils (considers configuredGrant notValidWord x.act.about) = true)
  respected := answer "cgSsb" (ssbGrantComes ltmCellSwitch "CG0" [1, 2]) (takesSsb "CG0" 2) { facts := [rachLessLtmOngoing, ssbOfCommand 2] }
  broken := answer "cgSsb" (ssbGrantComes ltmCellSwitch "CG0" [1]) (takesSsb "CG0" 1) { facts := [rachLessLtmOngoing, ssbOfCommand 2] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmGrantSsb.watch : Watch ltmGrantSsb where read := readSsbGrant

/-- Until a RACH-less handover is successfully completed, a configured uplink grant for it is considered valid, with an SSB selected for it whose index is indicated to lower layers, in these cases only: after the first PUSCH transmission of the handover, when the grant corresponds to the SSB of that transmission, which is taken;
before it, when one of its SSBs has an SS-RSRP above cg-RRC-RSRP-ThresholdSSB, and one of these is taken, whichever. -/
abbrev hoGrantSsb : Rule (Answer "cgSsb") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name = rachLessHoName ∧ x.m.is rachLessHoOngoing = true ∧ (ssbChoices x).isSome
  demands x := ∀ l ∈ ssbChoices x, ssbTaken x l true = true
  respected := answer "cgSsb" (ssbGrantComes rachLessHoName "CG0" [1, 2]) (takesSsb "CG0" 1) { facts := [rachLessHoOngoing, ssbOfFirst rachLessHoName 1] }
  broken := answer "cgSsb" (ssbGrantComes rachLessHoName "CG0" [2]) (takesSsb "CG0" 2) { facts := [rachLessHoOngoing, ssbOfFirst rachLessHoName 1] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def hoGrantSsb.watch : Watch hoGrantSsb where read := readSsbGrant

/-! The cases of CG-SDT after a PDCCH for the C-RNTI: the previous SSB again; not above the threshold, another one; above it but not of the grant, none. -/
def sdtLater (previous rsrp1 : Int) (ssbs : List Int) : Answer "cgSsb" :=
  answer "cgSsb" (ssbGrantComes cgSdtProcedure "CG0" ssbs) [] { facts := [cgSdtOngoing, cgSdtAnswered, configured sdtThreshold [-10000], ssRsrpOf 1 rsrp1, ssRsrpOf 2 (-9000), ssbOfFirst cgSdtProcedure 1, ssbOfPrevious previous] }
example : ssbChoices (sdtLater 1 (-9500) [1, 2]) = some [1] ∧ ssbChoices (sdtLater 1 (-11000) [1, 2]) = some [2] ∧ ssbChoices (sdtLater 1 (-9500) [2]) = some [] := by decide +kernel

/-- Lower layers give the SS-RSRP of all the SSBs configured for CG-SDT (`cgSdtProcedure`) or for the RACH-less handover (`rachLessHoName`): the number of each SSB, then its SS-RSRP. -/
def measuresSsbs (purpose : String) (values : List Int) : Act := { verb := "receives the SS-RSRP of the SSBs", name := purpose, numbers := values }
def noneAbove (th : Int) : List Int → Bool
  | _ :: v :: r => v ≤ th && noneAbove th r
  | _ => true
/-- Data is available for transmission for an RB configured for SDT. -/
def sdtRbData := fact "in possession of data for an RB configured for SDT"
/-- When no SSB configured for CG-SDT has an SS-RSRP above cg-SDT-RSRP-ThresholdSSB, a PDCCH for the C-RNTI came after the initial CG-SDT transmission with CCCH message, and an RB configured for SDT has data to transmit, the entity initiates a Random Access procedure;
when no SSB configured for the RACH-less handover under way has one above cg-RRC-RSRP-ThresholdSSB, it initiates one too. -/
abbrev noSsbRandomAccess : Rule (Answer "cgNoSsb") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (if x.act.name == cgSdtProcedure then x.m.is cgSdtAnswered && x.m.is sdtRbData && (x.m.param sdtThreshold).any (noneAbove · x.act.numbers)
    else x.act.name == rachLessHoName && x.m.is rachLessHoOngoing && (x.m.param hoThreshold).any (noneAbove · x.act.numbers)) = true
  demands x := (x.omitted.all fun a => !(a.verb == "initiates" && a.name == raProcedure)) = true
  respected := answer "cgNoSsb" (measuresSsbs rachLessHoName [1, -11000, 2, -12000]) [initiates "PCell"] { facts := [rachLessHoOngoing, configured hoThreshold [-10000]] }
  broken := answer "cgNoSsb" (measuresSsbs rachLessHoName [1, -11000, 2, -12000]) [] { facts := [rachLessHoOngoing, configured hoThreshold [-10000]] } [initiates "PCell"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSsbRandomAccess.watch : Watch noSsbRandomAccess where read := look (answering "cgNoSsb" (causeIs "receives the SS-RSRP of the SSBs"))

/-! ## Confirmation, clearing and retransmission -/

def cgConfirmationCe := "MAC CE for Configured Grant Confirmation"
def cgConfirmationMultipleCe := "MAC CE for Multiple Entry Configured Grant Confirmation"
/-- The entity instructs the Multiplexing and assembly procedure to generate this MAC CE. -/
def asksForCe (ce : String) : Act := indicates mux ("generate the " ++ ce)
/-- When UL resources are allocated for a new transmission while a configured uplink grant confirmation is triggered and not cancelled, the entity instructs the Multiplexing and assembly procedure to generate the Multiple Entry Configured Grant Confirmation MAC CE when a configured uplink grant of the entity is configured by configuredGrantConfigToAddModList,
the Configured Grant Confirmation MAC CE otherwise, and cancels all the triggered confirmations. Without a triggered confirmation it asks for neither. -/
abbrev cgConfirmationSent : Rule (Answer "cgConfirm") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (pendingFact cgConfirmation) = true ∨ (x.did.any fun a => a == asksForCe cgConfirmationCe || a == asksForCe cgConfirmationMultipleCe) = true
  demands x := let waiting := x.m.is (pendingFact cgConfirmation); let several := hasAny x.m "configuredGrantConfigToAddModList"
    x.exactly (asksForCe cgConfirmationMultipleCe) (waiting && several) = true ∧ x.exactly (asksForCe cgConfirmationCe) (waiting && !several) = true ∧ x.skips (cancelsReport cgConfirmation) = false
  respected := answer "cgConfirm" (txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100) [asksForCe cgConfirmationCe, cancelsReport cgConfirmation] { facts := [pendingFact cgConfirmation] }
  broken := answer "cgConfirm" (txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100) [asksForCe cgConfirmationCe, cancelsReport cgConfirmation] { facts := [pendingFact cgConfirmation, configured "configuredGrantConfigToAddModList" [] "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgConfirmationSent.watch : Watch cgConfirmationSent where read := look (answering "cgConfirm" (causeIs "receives uplink transmission information for a new transmission"))

/-- The first transmission of a MAC CE (`cgConfirmationCe`, `cgConfirmationMultipleCe`) that confirms the deactivation of the configured grants with the fact `deactivationToConfirm`. -/
def confirmationTransmitted (ce : String) : Act := { verb := "transmits for the first time the confirmation of a deactivation", name := ce }
/-- The PDCCH deactivated this configured grant Type 2, and the confirmation was not transmitted yet. -/
def deactivationToConfirm (config : String) : Act := fact "deactivated, the confirmation not transmitted yet" "" config
/-- For a configured grant Type 2, right after the first transmission of the (Multiple Entry) Configured Grant Confirmation MAC CE that confirms its deactivation, the entity clears its configured uplink grants. -/
abbrev cgClearedOnceConfirmed : Rule (Answer "cgConfirmed") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.m.facts.any fun f => f.name == "deactivated, the confirmation not transmitted yet") = true
  demands x := (x.m.facts.all fun f => f.name != "deactivated, the confirmation not transmitted yet" || !x.skips (clears configuredUplinkGrants f.about)) = true
  respected := answer "cgConfirmed" (confirmationTransmitted cgConfirmationCe) [clears configuredUplinkGrants "CG1"] { facts := [deactivationToConfirm "CG1"] }
  broken := answer "cgConfirmed" (confirmationTransmitted cgConfirmationCe) [] { facts := [deactivationToConfirm "CG1"] } [clears configuredUplinkGrants "CG1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgClearedOnceConfirmed.watch : Watch cgClearedOnceConfirmed where read := look (answering "cgConfirmed" (causeIs "transmits for the first time the confirmation of a deactivation"))

/-- The PDCCH that deactivates a configured grant Type 2 does not make the entity clear its configured uplink grants yet: this waits for the first transmission of the confirmation. -/
abbrev cgNotClearedBefore : Rule (Answer "cgDeactivated") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name = csRnti ∧ x.act.at 0 = some 0 ∧ x.act.flagged 1 grantFlags cgDeactivation = true
  demands x := (x.did.all fun a => !(a.verb == "clears" && a.name == configuredUplinkGrants)) = true
  respected := answer "cgDeactivated" (ulGrantOn csRnti "PCell" "PCell HARQ 0" 0 [cgDeactivation]) [triggersReport cgConfirmation]
  broken := answer "cgDeactivated" (ulGrantOn csRnti "PCell" "PCell HARQ 0" 0 [cgDeactivation]) [triggersReport cgConfirmation, clears configuredUplinkGrants "CG1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgNotClearedBefore.watch : Watch cgNotClearedBefore where read := look (answering "cgDeactivated" (causeIs "receives an uplink grant"))

def onConfiguredUl (a : Act) : Bool := a.verb == "reaches a PUSCH duration of a configured uplink grant"
/-- The PUSCH duration is a repetition: part of a bundle. -/
def isRepetition (a : Act) : Bool := a.flagged 5 occasionFlags inBundleGrant
def cgRetxTimers : List String := [cgRetxTimer, cgSdtRetxTimer, cgRrcRetxTimer]
def readRetx := look (answering "cgRetx" (deedIs "instructs the HARQ process" retx))

/-- While cg-RetransmissionTimer, cg-SDT-RetransmissionTimer or cg-RRC-RetransmissionTimer runs for a HARQ process, the UE does not retransmit this process by itself, on a configured uplink grant; repetitions in a bundle are not such retransmissions. -/
abbrev cgRetxWaits : Rule (Answer "cgRetx") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["UE", "MAC entity"]
  applies x := onConfiguredUl x.cause = true ∧ isRepetition x.cause = false
  demands x := (cgRetxTimers.any fun t => x.m.runs t x.act.about) = false
  respected := { m := { facts := [configured cgRetxTimer [2] "CG0", previousUl "PCell HARQ 1" configuredGrant] }, act := instructsProcess retx "PCell HARQ 1", cause := configuredUl "PCell" "CG0" 1 10 0 0 0 }
  broken := { m := { facts := [configured cgRetxTimer [2] "CG0"], timers := [(cgRetxTimer, "PCell HARQ 1")] }, act := instructsProcess retx "PCell HARQ 1", cause := configuredUl "PCell" "CG0" 1 10 0 0 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgRetxWaits.watch : Watch cgRetxWaits where read := readRetx

/-- What was sent on a configured uplink grant is retransmitted by a repetition of configured uplink grants, on an uplink grant for the CS-RNTI, or on a configured uplink grant with cg-RetransmissionTimer, cg-RRC-RetransmissionTimer or cg-SDT-RetransmissionTimer configured, and by nothing else. -/
abbrev cgRetxMeans : Rule (Answer "cgRetx") where
  sources := [⟨"38.321", "5.8.2"⟩]
  strength := .must
  actors := ["UE", "MAC entity"]
  applies x := configuredKind (prevUl x.m x.act.about) = true
  demands x := (x.cause.verb = "receives an uplink grant" ∧ x.cause.name = csRnti) ∨ (onConfiguredUl x.cause = true ∧ (isRepetition x.cause || cgRetxTimers.any fun t => x.m.has t x.cause.name) = true)
  respected := { m := { facts := [previousUl "PCell HARQ 1" configuredGrant] }, act := instructsProcess retx "PCell HARQ 1", cause := ulGrantOn csRnti "PCell" "PCell HARQ 1" 1 }
  broken := { m := { facts := [previousUl "PCell HARQ 1" configuredGrant] }, act := instructsProcess retx "PCell HARQ 1", cause := configuredUl "PCell" "CG0" 1 10 0 0 0 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgRetxMeans.watch : Watch cgRetxMeans where read := readRetx

/-! ## The supplementary uplink (5.16) -/

/-- An uplink grant that indicates an SUL switch, received while a Random Access procedure is ongoing, is ignored: it is not delivered to the HARQ entity and nothing is initialised with it. -/
abbrev sulGrantIgnored : Rule (Answer "sulGrant") where
  sources := [⟨"38.321", "5.16"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.ongoing = true ∧ x.m.is (sulSwitch x.act.value) = true
  demands x := x.skips (ignores uplinkGrant) = false ∧ (x.did.all fun a => a.verb != "delivers to the HARQ entity" && a.verb != "stores as configured" && a.verb != "switches the uplink carrier") = true
  respected := answer "sulGrant" (ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData]) [ignores uplinkGrant] { ongoing := true, facts := [sulSwitch "PCell"] }
  broken := answer "sulGrant" (ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData]) [delivers ulInfo "PCell" "PCell HARQ 0"] { ongoing := true, facts := [sulSwitch "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sulGrantIgnored.watch : Watch sulGrantIgnored where read := look (answering "sulGrant" (causeIs "receives an uplink grant"))

/-- The uplink transmissions of the cell move to this carrier (`nul`, `sul`); `means`: what makes them move, `byDci`, `raProcedure` or `sdtProcedure`. -/
def switchesCarrier (c carrier means : String) : Act := { verb := "switches the uplink carrier", name := means, value := carrier, about := c }
def byDci := "indication in DCI"
def sdtProcedure := "SDT procedure"
/-- The uplink transmissions of a cell move between the NUL and the SUL carrier only by an indication in DCI, by the Random Access procedure or by the SDT procedure. -/
abbrev sulSwitchMeans : Rule (Answer "sulMove") where
  sources := [⟨"38.321", "5.16"⟩]
  strength := .must
  actors := ["UE", "MAC entity"]
  applies x := x.act.value = nul ∨ x.act.value = sul
  demands x := x.act.name = byDci ∨ x.act.name = raProcedure ∨ x.act.name = sdtProcedure
  respected := answer "sulMove" (switchesCarrier "PCell" sul byDci) []
  broken := answer "sulMove" (switchesCarrier "PCell" sul "decision of the UE") []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sulSwitchMeans.watch : Watch sulSwitchMeans where read := look (answering "sulMove" (deedIs "switches the uplink carrier"))

/-- What is configured about the TAG and the supplementary uplink of a cell, once this fact is said. -/
def carrierFacts (s : Step) (_ : List Step) : List (Answer "sulTag") :=
  if s.saying == .fact && s.act.verb == "is" && (s.act.name == "in the TAG" || s.act.name == (withSul "").name) then [{ m := s.after, act := s.act, cause := s.cause }] else []
/-- A Serving Cell configured with supplementaryUplink belongs to one TAG, never to two. -/
abbrev sulOneTag : Rule (Answer "sulTag") where
  sources := [⟨"38.321", "5.16"⟩]
  strength := .must
  actors := ["RRC"]
  applies x := x.m.is (withSul x.act.about) = true
  demands x := (x.m.tagsOf x.act.about).length ≤ 1
  respected := answer "sulTag" (withSul "PCell") [] { facts := [withSul "PCell", inTag "PCell" "TAG0"] }
  broken := answer "sulTag" (withSul "PCell") [] { facts := [withSul "PCell", inTag "PCell" "TAG0", inTag "PCell" "TAG1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sulOneTag.watch : Watch sulOneTag where read := look carrierFacts

end FiveG.Mac
