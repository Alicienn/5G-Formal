import FiveG.NrRrc.MeasGaps

/-! When a UE measures reference signals and the RSSI: the SMTC and the RMTC (38.331 5.5.2.10, 5.5.2.10a).

An SMTC is named after the field that gives it and after its measurement object, "smtc1 of measObject 2", with its place for an entry of a list, "smtc3list 1 of measObject 2". Its parameters are numbers of the message, in subframes: `("periodicity of smtc1 of measObject 2", 20)`, `("offset of smtc1 of measObject 2", 3)`, `("duration of smtc1 of measObject 2", 2)`. Its cells are the entries of `("pci-List of smtc2 of measObject 2", "17")`. For the choice of a cell, "frequency F" stands for the object, in the message SIB2 or SIB4. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

/-- An occasion that begins at this SFN and subframe follows the periodicity and the offset, in subframes: T is the periodicity divided by 10 and rounded up; SFN mod T is the offset divided by 10 and rounded down; the subframe is the offset mod 10, or, with a periodicity of 5, the offset or the offset plus 5. -/
def measOccasion (periodicity offset sfn subframe : Nat) : Bool :=
  periodicity != 0 && sfn % ((periodicity + 9) / 10) == offset / 10 && (if periodicity > 5 then subframe == offset % 10 else subframe == offset || subframe == offset + 5)
/-- Where an additional SMTC takes its three numbers from: its own field or the one of the main SMTC; and the cell whose SFN counts.
From: 38.331 5.5.2.10 -/
structure MeasSmtc where
  field : String
  periodicity : String
  offset : String
  duration : String
  counts : String
  deriving DecidableEq
def measOwn := "its own field"
def measMain := "the main SMTC"
def measNrSpCell := "NR SpCell"
def measNrServing := "NR serving cell"
def measSmtcTable : List MeasSmtc :=
  [⟨"smtc1", measOwn, measOwn, measOwn, measNrSpCell⟩, ⟨"smtc2", measOwn, measMain, measMain, measNrSpCell⟩, ⟨"smtc3list", measOwn, measOwn, measOwn, measNrSpCell⟩, ⟨"smtc4list", measMain, measOwn, measMain, measNrServing⟩, ⟨"smtc5list", measOwn, measOwn, measMain, measNrServing⟩]
def measSmtcLp : List MeasSmtc := [⟨"smtc2-LP", measOwn, measMain, measMain, "NR SpCell or serving cell"⟩]

def measSmtcSetting := "setup of the SMTC"
/-- Deed: the UE sets up this SMTC for these cells, all when none is named; an occasion begins at this SFN and subframe of this cell. -/
def measSmtcSetup (smtc counts : String) (periodicity offset duration sfn subframe : Nat) (cells : List String := []) (ssb : List (String × String) := []) : Act :=
  rcfAct measSmtcSetting smtc (("SFN of", counts) :: cells.map (("cell", ·)) ++ ssb) [("periodicity", periodicity), ("offset", offset), ("duration", duration), ("SFN", sfn), ("subframe", subframe)]
/-- The SMTCs of this row that the message gives: the name, and the object or frequency. `main` is the field of the main SMTC. -/
def measSmtcGiven {l : List Act} (x : RrcDeed l) (kind list : String) (row : MeasSmtc) : List (String × String) :=
  (x.message.all list).flatMap fun n => let o := kind ++ " " ++ n; (x.message.all (resumeEntryOf row.field o)).map fun i => (resumeEntryOf (if row.field.endsWith "list" then row.field ++ " " ++ i else row.field) o, o)
/-- The deed is the setup of this SMTC with the values of the row. An offset taken from the main SMTC counts modulo the periodicity, as the description of smtc2 says. -/
def measSmtcRight {l : List Act} (x : RrcDeed l) (row : MeasSmtc) (main smtc object : String) : Bool :=
  let value (f whence : String) : Nat := gapNumber x (resumeEntryOf f (if whence == measOwn then smtc else resumeEntryOf main object))
  let p := value "periodicity" row.periodicity
  let o := if row.offset == measOwn then value "offset" row.offset else value "offset" row.offset % p
  measDeedNumber x "periodicity" == p && measDeedNumber x "offset" == o && measDeedNumber x "duration" == value "duration" row.duration && measOccasion p o (measDeedNumber x "SFN") (measDeedNumber x "subframe") &&
  (rcfEntry x).says "SFN of" row.counts && (rcfEntry x).all "cell" == x.message.all (resumeEntryOf "pci-List" smtc) && (row.field != "smtc3list" || (rcfEntry x).get "ssb-ToMeasure" == x.message.get (resumeEntryOf "ssb-ToMeasure" smtc))
def measSmtcDemand {l : List Act} (x : RrcDeed l) (kind list main : String) (rows : List MeasSmtc) : Bool :=
  x.done == rows.any fun row => (measSmtcGiven x kind list row).any fun (smtc, o) => smtc == (rcfEntry x).name && measSmtcRight x row main smtc o
/-- For each measurement object of measObjectToAddModList, the UE sets up an SMTC by smtc1, and, when these fields are there, an additional one for the cells of the pci-List of smtc2 and of each entry of smtc3list, smtc4list and smtc5list. Only an IAB-MT does so for smtc3list. It sets up each with these values and no other:
    smtc1 and smtc3list: their own periodicity, offset and duration, and for smtc3list its own ssb-ToMeasure; smtc2: its own periodicity, with the offset and the duration of smtc1; smtc4list: its own offset, with the periodicity and the duration of smtc1; smtc5list: its own periodicity and offset, with the duration of smtc1.
    The first subframe of each occasion is where `measOccasion` says, at an SFN and a subframe of the NR SpCell for smtc1, smtc2 and smtc3list, of the NR serving cell for smtc4list and smtc5list. -/
abbrev measSmtcSetUp : Rule (RrcDeed [rcfKind measSmtcSetting]) where
  sources := [⟨"38.331", "5.5.2.10"⟩]
  strength := .must
  actors := ["UE", "IAB-MT"]
  applies x := measHeeds x ∧ (x.is iabMt = true ∨ (measSmtcGiven x "measObject" "measObjectToAddModList" ⟨"smtc3list", "", "", "", ""⟩).any (·.1 == (rcfEntry x).name) = false)
  demands x := measSmtcDemand x "measObject" "measObjectToAddModList" "smtc1" measSmtcTable = true
  respected := gets { name := rrcReconfiguration, fields := [("measConfig", present), ("measObjectToAddModList", "2"), ("smtc1 of measObject 2", present), ("smtc2 of measObject 2", present), ("pci-List of smtc2 of measObject 2", "17")], numbers := [("periodicity of smtc1 of measObject 2", 20), ("offset of smtc1 of measObject 2", 3), ("duration of smtc1 of measObject 2", 2), ("periodicity of smtc2 of measObject 2", 5)] }
    (measSmtcSetup "smtc2 of measObject 2" measNrSpCell 5 3 2 9 8 ["17"])
  broken := gets { name := rrcReconfiguration, fields := [("measConfig", present), ("measObjectToAddModList", "2"), ("smtc1 of measObject 2", present)], numbers := [("periodicity of smtc1 of measObject 2", 20), ("offset of smtc1 of measObject 2", 13), ("duration of smtc1 of measObject 2", 2)] }
    (measSmtcSetup "smtc1 of measObject 2" measNrSpCell 20 13 2 4 3)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measSmtcSetUp.watch : Watch measSmtcSetUp where read := rrcDeeds [rcfKind measSmtcSetting]

/-- For cell reselection, when smtc2-LP is there for a frequency in SIB2 (the same frequency) or SIB4 (another one), the UE sets up an additional SMTC for the cells of its pci-List, with the periodicity of smtc2-LP and the offset and the duration of smtc for that frequency. The first subframe of each occasion follows the same condition, on the NR SpCell or the serving cell. It sets up none with other values. -/
abbrev measSmtcReselection : Rule (RrcDeed [rcfKind measSmtcSetting]) where
  sources := [⟨"38.331", "5.5.2.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.got "SIB2" ∨ x.got "SIB4") ∧ (rcfEntry x).name.startsWith "smtc2-LP of " = true
  demands x := measSmtcDemand x "frequency" "frequency" "smtc" measSmtcLp = true
  respected := gets { name := "SIB4", fields := [("frequency", "1"), ("smtc2-LP of frequency 1", present), ("pci-List of smtc2-LP of frequency 1", "17")], numbers := [("offset of smtc of frequency 1", 3), ("duration of smtc of frequency 1", 2), ("periodicity of smtc2-LP of frequency 1", 40)] } (measSmtcSetup "smtc2-LP of frequency 1" "NR SpCell or serving cell" 40 3 2 8 3 ["17"])
  broken := gets { name := "SIB4", fields := [("frequency", "1"), ("smtc2-LP of frequency 1", present), ("pci-List of smtc2-LP of frequency 1", "17")], numbers := [("offset of smtc of frequency 1", 3), ("duration of smtc of frequency 1", 2), ("periodicity of smtc2-LP of frequency 1", 40)] } (measSmtcSetup "smtc2-LP of frequency 1" "NR SpCell or serving cell" 40 3 2 9 3 ["17"])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measSmtcReselection.watch : Watch measSmtcReselection where read := rrcDeeds [rcfKind measSmtcSetting]

/-! ## The SMTC of a serving cell whose SS/PBCH blocks come on demand, or change their period -/

/-- Cause: the UE measures a serving cell on this measurement object. -/
def measServes (object : String) : Act := meetsInRrc "measurement of a serving cell on its measurement object" object
/-- Facts: the OD-SSB configuration with this OD-SSB-ConfigId is activated, 0 for the first; the serving cell is activated; its PCI is in the pci-List of smtc2; the last indication of lower layers on the SSB adaptation gives this periodicity. -/
def measOdSsb (config : String) : Act := configuredWith "activated OD-SSB configuration" config
def measServingOn := fact "with the serving cell activated"
def measInSmtc2 := fact "with the serving cell in the pci-List of smtc2"
def measAdapted (periodicity : String) : Act := configuredWith "SSB periodicity by the last indication of SSB adaptation" periodicity
def measAdaptOwn := "ssb-periodicityServingCell"
def measAdaptFirst := "first of ssb-BurstPeriodicityList"
def measAdaptSecond := "second of ssb-BurstPeriodicityList"
def measServingSmtc := "setup of the SMTC of a serving cell"
def measServesBy (smtc : String) (sfn subframe : Nat) : Act := rcfAct measServingSmtc smtc [] [("SFN", sfn), ("subframe", subframe)]
/-- The OD-SSB configurations that are activated, by their identity. -/
def measOdActive {l : List Act} (x : RrcDeed l) : List Nat := (List.range 16).filter fun k => x.is (measOdSsb (toString k))
/-- The SMTC to use, among those of the object; none when neither field decides. -/
def measServingChoice {l : List Act} (x : RrcDeed l) : Option String :=
  let o := measHeld x measObjectKind x.cause.value
  if o.has "smtc6list" then if !x.is measServingOn then none else (measOdActive x).head?.map fun k => "smtc6list " ++ toString (k + 1)
  else if o.has "smtc7-SSBAdapt" then
    if x.is (measAdapted measAdaptFirst) then some "smtc7-SSBAdapt 1" else if x.is (measAdapted measAdaptSecond) then some "smtc7-SSBAdapt 2" else if x.is measInSmtc2 then some "smtc2" else some "smtc1"
  else none
/-- The numbers of this SMTC; smtc2 has the offset of smtc1. -/
def measServingAligned {l : List Act} (x : RrcDeed l) (smtc : String) : Bool :=
  let o := measHeld x measObjectKind x.cause.value
  let p := (o.number (resumeEntryOf "periodicity" smtc)).getD 0
  measOccasion p ((o.number (resumeEntryOf "offset" (if smtc == "smtc2" then "smtc1" else smtc))).getD 0 % p) (measDeedNumber x "SFN") (measDeedNumber x "subframe")
/-- For the measurements of a serving cell on a measurement object with smtc6list, when the cell and OD-SSB are activated, the UE sets up the SMTC of the first entry of smtc6list if the OD-SSB configuration 0 is activated, of the second if it is the configuration 1, and so on.
    On an object with smtc7-SSBAdapt, it sets up the SMTC of the first or of the second entry of smtc7-SSBAdapt when the last indication of lower layers on SSB adaptation gives the first or the second period of ssb-BurstPeriodicityList; without an indication, or when this gives ssb-periodicityServingCell, that of smtc2 if the serving cell is in its pci-List, and otherwise that of smtc1.
    It sets up no other in these cases, and each occasion begins where `measOccasion` says, on the NR serving cell. An object with both fields, and a cell with two activated configurations, are not judged. -/
abbrev measServingTiming : Rule (RrcDeed [rcfKind measServingSmtc]) where
  sources := [⟨"38.331", "5.5.2.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measServes x.cause.value) ∧ (measServingChoice x).isSome = true ∧ (measOdActive x).length ≤ 1 ∧ ((measHeld x measObjectKind x.cause.value).has "smtc6list" && (measHeld x measObjectKind x.cause.value).has "smtc7-SSBAdapt") = false
  demands x := x.done = (measServingChoice x == some (rcfEntry x).name && measServingAligned x (rcfEntry x).name)
  respected := siOn (measServes "MCG 2") (measServesBy "smtc7-SSBAdapt 2" 12 4) [measAdapted measAdaptSecond, measObject "MCG 2" [("smtc7-SSBAdapt", present)] [("periodicity of smtc7-SSBAdapt 2", 40), ("offset of smtc7-SSBAdapt 2", 4)]]
  broken := siOn (measServes "MCG 2") (measServesBy "smtc6list 1" 12 4) [measServingOn, measOdSsb "1", measObject "MCG 2" [("smtc6list", present)] [("periodicity of smtc6list 1", 40), ("offset of smtc6list 1", 4)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measServingTiming.watch : Watch measServingTiming where read := rrcDeeds [rcfKind measServingSmtc]

/-! ## Outside the occasions -/

/-- Deed: the UE takes into account, for this measurement, what it receives outside the occasions of its timing configuration. -/
def measOutside (timing use : String) : Act := considering ("reception outside the " ++ timing ++ " occasions") use
def measOutsideSmtc : List Act := ["RRM measurement based on SS/PBCH blocks", "RRM measurement based on CSI-RS"].map (measOutside "SMTC")
/-- Facts: this measurement is one of the SFTD; of OD-SSB. -/
def measIsSftd := fact "measuring the SFTD"
def measIsOdSsb := fact "measuring OD-SSB"
/-- On the ssbFrequency indicated, the UE does not take into account SS/PBCH blocks in subframes outside the SMTC occasion, whether the radio resource management measurement is based on SS/PBCH blocks or on CSI-RS. The SFTD measurement and the OD-SSB measurements are exempt. -/
abbrev measStaysInSmtc : Rule (RrcDeed measOutsideSmtc) where
  sources := [⟨"38.331", "5.5.2.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot measIsSftd ∧ x.isNot measIsOdSsb
  demands x := x.done = false
  respected := siOn (measServes "MCG 2") (measOutside "SMTC" "RRM measurement based on CSI-RS") [] (done := false)
  broken := siOn (measServes "MCG 2") (measOutside "SMTC" "RRM measurement based on SS/PBCH blocks")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measStaysInSmtc.watch : Watch measStaysInSmtc where read := rrcDeeds measOutsideSmtc

/-! ## 5.5.2.10a: the RMTC -/

def measRmtcField := "rmtc-Config"
def measRmtcSetting := "setup of the RMTC of the measurement object"
/-- Deed: the UE sets up the RMTC of this object; an occasion begins at the first symbol of this SFN and subframe of the NR SpCell. -/
def measRmtcSetup (object : String) (sfn subframe : Nat) : Act := rcfAct measRmtcSetting object [] [("SFN", sfn), ("subframe", subframe)]
/-- For each object of measObjectToAddModList whose rmtc-Config is set to setup, and for no other, the UE sets up the RMTC. With rmtc-SubframeOffset, each occasion begins with the first symbol of an SFN and a subframe of the NR SpCell such that SFN mod T is this offset divided by 10 and rounded down, and the subframe is the offset mod 10, where T is rmtc-Periodicity divided by 10. Without rmtc-SubframeOffset, only the setup is judged. -/
abbrev measRmtcSetUp : Rule (RrcDeed [rcfKind measRmtcSetting]) where
  sources := [⟨"38.331", "5.5.2.10a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := measHeeds x
  demands x := if (x.message.all "measObjectToAddModList").contains (rcfEntry x).name && x.message.says (resumeEntryOf measRmtcField ("measObject " ++ (rcfEntry x).name)) setupValue then x.done = true ∧ ((x.message.number (resumeEntryOf "rmtc-SubframeOffset" ("measObject " ++ (rcfEntry x).name))).isNone = true ∨ measDeedAligned x (gapNumber x (resumeEntryOf "rmtc-Periodicity" ("measObject " ++ (rcfEntry x).name)) / 10) (gapNumber x (resumeEntryOf "rmtc-SubframeOffset" ("measObject " ++ (rcfEntry x).name))) = true) else x.done = false
  respected := gets { name := rrcReconfiguration, fields := [("measConfig", present), ("measObjectToAddModList", "2"), ("rmtc-Config of measObject 2", setupValue)], numbers := [("rmtc-Periodicity of measObject 2", 40), ("rmtc-SubframeOffset of measObject 2", 27)] } (measRmtcSetup "2" 6 7)
  broken := gets { name := rrcReconfiguration, fields := [("measConfig", present), ("measObjectToAddModList", "2"), ("rmtc-Config of measObject 2", setupValue)], numbers := [("rmtc-Periodicity of measObject 2", 40), ("rmtc-SubframeOffset of measObject 2", 27)] } (measRmtcSetup "2" 7 7)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measRmtcSetUp.watch : Watch measRmtcSetUp where read := rrcDeeds [rcfKind measRmtcSetting]

def measOutsideRmtc : List Act := ["RSSI measurement", "channel occupancy measurement"].map (measOutside "RMTC")
/-- On the frequency of rmtc-Frequency, the UE does not take into account RSSI measured outside the RMTC occasion, which lasts measDurationSymbols, for its RSSI and its channel occupancy measurements. -/
abbrev measStaysInRmtc : Rule (RrcDeed measOutsideRmtc) where
  sources := [⟨"38.331", "5.5.2.10a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.deed ∈ measOutsideRmtc
  demands x := x.done = false
  respected := siOn (meetsInRrc "RSSI measurement") (measOutside "RMTC" "channel occupancy measurement") [] (done := false)
  broken := siOn (meetsInRrc "RSSI measurement") (measOutside "RMTC" "RSSI measurement")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measStaysInRmtc.watch : Watch measStaysInRmtc where read := rrcDeeds measOutsideRmtc

/-- Cause: the UE measures the RSSI for this measurement object. Facts: the measurement lies within the active DL BWP; it is an inter-frequency one in FR2-2; the UE has a serving cell in FR2-2. -/
def measRssi (object : String) : Act := meetsInRrc "RSSI measurement on a measurement object" object
def measWithinBwp := fact "measuring the RSSI within the active DL BWP"
def measRssiFr22 := fact "measuring the RSSI on another frequency of FR2-2"
def measServedFr22 := fact "with a serving cell in FR2-2"
/-- Deed: the UE measures the RSSI with this parameter of this value. -/
def measRssiUse := "RSSI measurement with a parameter"
def measRssiWith (what value : String) : Act := rcfAct measRssiUse what [("value", value)]
/-- What the object settles for an RSSI measurement: the parameter and its value there, which for the TCI state is the one with its BWP and its serving cell. -/
def measRssiFixed {l : List Act} (x : RrcDeed l) (what : String) : Option String :=
  let o := measHeld x measObjectKind x.cause.value
  if what == "duration" then (o.get "measDurationSymbols").bind fun d => (o.get "ref-SCS-CP").map (d ++ " of " ++ ·)
  else if what == "numerology" then if x.is measWithinBwp then some "of the active DL BWP" else none
  else if what == "bandwidth" then o.get "rmtc-Bandwidth"
  else if what == "TCI state" then (o.get "tci-StateId").bind fun t => (o.get "ref-BWPId").bind fun b => (o.get "ref-ServCellId").map fun c => t ++ " in BWP " ++ b ++ " of serving cell " ++ c
  else none
/-- The UE measures the RSSI for a duration derived from measDurationSymbols together with ref-SCS-CP; with the numerology of the active DL BWP, at least when the measurement lies within this BWP; on the bandwidth of rmtc-Bandwidth, if it is configured; and with the TCI state tci-StateId, in the BWP ref-BWPId of the serving cell ref-ServCellId, if it is configured. It uses no other value for these. -/
abbrev measRssiParameters : Rule (RrcDeed [rcfKind measRssiUse]) where
  sources := [⟨"38.331", "5.5.2.10a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (measRssi x.cause.value) ∧ (measRssiFixed x (rcfEntry x).name).isSome = true
  demands x := x.done = (measRssiFixed x (rcfEntry x).name == (rcfEntry x).get "value")
  respected := siOn (measRssi "MCG 2") (measRssiWith "duration" "sym14or12 of kHz30") [measObject "MCG 2" [("measDurationSymbols", "sym14or12"), ("ref-SCS-CP", "kHz30")]]
  broken := siOn (measRssi "MCG 2") (measRssiWith "numerology" "of the UE's choice") [measWithinBwp, measObject "MCG 2" []]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measRssiParameters.watch : Watch measRssiParameters where read := rrcDeeds [rcfKind measRssiUse]

def measRssiFree : List (Act × SiCase) :=
  [(considering "numerology of the RSSI measurement" "the UE's own choice", fun x => !x.is measWithinBwp), (considering "spatial domain filter of the RSSI measurement" "the UE's own choice", fun x => x.is measRssiFr22 && !x.is measServedFr22)]
/-- The UE is free to choose the numerology of an RSSI measurement that is not within the active DL BWP, and the spatial domain filter of an inter-frequency one in FR2-2 when it has no serving cell in FR2-2. -/
abbrev measRssiChoices : Rule (RrcDeed (measRssiFree.map (·.1))) where
  sources := [⟨"38.331", "5.5.2.10a"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.after (measRssi x.cause.value) ∧ siDue x measRssiFree
  demands x := x.done = true
  respected := siOn (measRssi "MCG 2") (considering "numerology of the RSSI measurement" "the UE's own choice")
  broken := siOn (measRssi "MCG 2") (considering "spatial domain filter of the RSSI measurement" "the UE's own choice") [measRssiFr22] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def measRssiChoices.watch : Watch measRssiChoices where read := rrcDeeds (measRssiFree.map (·.1))

/-! ## The subjects -/

/-- A UE gets a measurement object with smtc1, smtc2 and smtc4list, and an RMTC; another UE reads SIB4 to choose a cell; a third has a serving cell with SS/PBCH blocks on demand. -/
def measTimingScenario : List Event :=
  let m : RrcMessage := { name := rrcReconfiguration, fields := [("measConfig", present), ("measObjectToAddModList", "2"), ("smtc1 of measObject 2", present), ("smtc2 of measObject 2", present), ("pci-List of smtc2 of measObject 2", "17"), ("smtc4list of measObject 2", "1"), ("pci-List of smtc4list 1 of measObject 2", "18"), ("rmtc-Config of measObject 2", setupValue)],
                          numbers := [("periodicity of smtc1 of measObject 2", 20), ("offset of smtc1 of measObject 2", 3), ("duration of smtc1 of measObject 2", 2), ("periodicity of smtc2 of measObject 2", 10), ("offset of smtc4list 1 of measObject 2", 14), ("rmtc-Periodicity of measObject 2", 40), ("rmtc-SubframeOffset of measObject 2", 27)] }
  siCourse [siPlain (receivesRrc m) [asSecurityOn] [measSmtcSetup "smtc1 of measObject 2" measNrSpCell 20 3 2 6 3, measSmtcSetup "smtc2 of measObject 2" measNrSpCell 10 3 2 7 3 ["17"], measSmtcSetup "smtc4list 1 of measObject 2" measNrServing 20 14 2 7 4 ["18"], measRmtcSetup "2" 6 7] [measRmtcSetup "3" 0 0],
    siPlain (receivesRrc { name := "SIB4", fields := [("frequency", "1"), ("smtc2-LP of frequency 1", present), ("pci-List of smtc2-LP of frequency 1", "17")], numbers := [("offset of smtc of frequency 1", 3), ("duration of smtc of frequency 1", 2), ("periodicity of smtc2-LP of frequency 1", 40)] }) [] [measSmtcSetup "smtc2-LP of frequency 1" "NR SpCell or serving cell" 40 3 2 8 3 ["17"]],
    siPlain (measServes "MCG 2") [measServingOn, measOdSsb "1", measObject "MCG 2" [("smtc6list", present)] [("periodicity of smtc6list 2", 40), ("offset of smtc6list 2", 4)]] [measServesBy "smtc6list 2" 12 4] (measServesBy "smtc1" 0 0 :: measOutsideSmtc)]
def measTimingSubject : Subject where
  title := "When reference signals are measured"
  members := [⟨measSmtcSetUp.watch⟩, ⟨measSmtcReselection.watch⟩, ⟨measServingTiming.watch⟩, ⟨measStaysInSmtc.watch⟩, ⟨measRmtcSetUp.watch⟩]
  scenario := measTimingScenario
  together := Or.inr (by decide +kernel)

/-- A UE measures the RSSI, first outside its active BWP, then within it. -/
def measRssiScenario : List Event :=
  let o := measObject "MCG 2" [("measDurationSymbols", "sym14or12"), ("ref-SCS-CP", "kHz30"), ("rmtc-Bandwidth", "mhz100")]
  siCourse [siPlain (measRssi "MCG 2") [o] [measRssiWith "duration" "sym14or12 of kHz30", measRssiWith "bandwidth" "mhz100", considering "numerology of the RSSI measurement" "the UE's own choice"] measOutsideRmtc, siPlain (measRssi "MCG 2") [o, measWithinBwp] [measRssiWith "numerology" "of the active DL BWP"]]
def measRssiSubject : Subject where
  title := "How the RSSI is measured"
  members := [⟨measStaysInRmtc.watch⟩, ⟨measRssiParameters.watch⟩, ⟨measRssiChoices.watch⟩]
  scenario := measRssiScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
