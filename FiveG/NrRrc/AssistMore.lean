import FiveG.NrRrc.AssistContents

/-! What UEAssistanceInformation tells of IDC problems and of MUSIM (38.331 5.7.4.3), and what the network does with the MUSIM restrictions.

* **IDC.** An affected frequency range or a combination has a name of its own, such as `632000` or `632000+640000`; what is said of it is a field `… of 632000`.
* **MUSIM.** A gap is named `gap 1`, an entry of the lists of bands `entry 1`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops)
open FiveG.Gtpu (pack unpack)

/-! ## IDC problems -/

/-- Fact: this carrier frequency is in candidateServingFreqListNR, this affected frequency range overlaps one of candidateServingFreqRangeListNR and has its centre frequency inside it, or every member of this combination does so. -/
def assistCandidate (entry : String) : Act := { verb := "has among its candidates, or overlapping one with its centre inside it, for IDC", value := entry }
/-- The entries of this list on which the UE has problems that it cannot solve by itself, and that the candidates cover. -/
def assistAffected {l : List Act} (x : RrcDeed l) (kind list : String) : List String := ((assistHeld x kind).all list).filter fun e => x.is (assistCandidate e)
/-- Each of these is said of the entry as the UE finds it. -/
def assistSaysOf (m own : RrcMessage) (entry : String) (parts : List String) : Bool := parts.all fun p => m.has (resumeEntryOf p entry) && assistSame m own (resumeEntryOf p entry) (resumeEntryOf p entry)
def assistDirections : List String := ["nr", "other", "both"]
def assistDirectionRight (m own : RrcMessage) (e : String) : Bool := assistSaysOf m own e ["interferenceDirection"] && (m.get (resumeEntryOf "interferenceDirection" e)).any assistDirections.contains
/-- A message for IDC information based on candidate frequencies has affectedCarrierFreqList if the UE has problems that it cannot solve by itself on a carrier frequency of candidateServingFreqListNR, with one entry for each such frequency and no other, and for each the interferenceDirection as the UE finds it: nr if only NR suffers, other if only the other radio does, both if both do. Without such a frequency the list is absent. -/
abbrev assistFreqsTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "idc-Assistance"
  demands x := x.sent.all "affectedCarrierFreqList" = assistAffected x "idc-Assistance" "affectedCarrierFreqList" ∧ (x.sent.all "affectedCarrierFreqList").all (assistDirectionRight x.sent (assistHeld x "idc-Assistance"))
  respected := assistMsg [assistProvides "idc-Assistance"] [assistCandidate "632000", assistOwn "idc-Assistance" "MCG" [("affectedCarrierFreqList", "632000"), ("affectedCarrierFreqList", "640000"), ("interferenceDirection of 632000", "both")]]
    [("idc-Assistance", present), ("affectedCarrierFreqList", "632000"), ("interferenceDirection of 632000", "both")]
  broken := assistMsg [assistProvides "idc-Assistance"] [assistCandidate "632000", assistOwn "idc-Assistance" "MCG" [("affectedCarrierFreqList", "632000"), ("interferenceDirection of 632000", "both")]] [("idc-Assistance", present), ("affectedCarrierFreqList", "632000")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistFreqsTold.watch : Watch assistFreqsTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- The types of victim of an interference from NR. -/
def assistVictims : List String := ["gps", "glonass", "bds", "galileo", "navIC", "wlan", "bluetooth", "uwb"]
def assistVictimsRight (m own : RrcMessage) (e : String) : Bool := (m.all (resumeEntryOf "victimSystemType" e)).all assistVictims.contains && assistSame m own (resumeEntryOf "victimSystemType" e) (resumeEntryOf "victimSystemType" e)
/-- This combination is one of UL CA whose victim is WLAN or Bluetooth. -/
def assistComboDue (own : RrcMessage) (e : String) : Bool := own.says (resumeEntryOf "combination" e) "UL CA" && ["wlan", "bluetooth"].any (own.says (resumeEntryOf "victimSystemType" e))
/-- In a message for IDC information based on candidate frequencies, affectedCarrierFreqCombList has entries only for supported UL CA or NR-DC combinations of carrier frequencies of candidateServingFreqListNR on which the UE has problems that it cannot solve by itself, each with victimSystemType: the systems that NR disturbs, among GPS, GLONASS, BDS, Galileo, NavIC, WLAN, Bluetooth and UWB. Each such UL CA combination whose victim is WLAN or Bluetooth has an entry; for the others the UE may leave it out. -/
abbrev assistCombosTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "idc-Assistance"
  demands x := (let own := assistHeld x "idc-Assistance"; let due := assistAffected x "idc-Assistance" "affectedCarrierFreqCombList"; let sent := x.sent.all "affectedCarrierFreqCombList"
  sent.all (fun e => due.contains e && x.sent.has (resumeEntryOf "victimSystemType" e) && assistVictimsRight x.sent own e) && (due.filter (assistComboDue own)).all sent.contains) = true
  respected := assistMsg [assistProvides "idc-Assistance"] [assistCandidate "1+2", assistCandidate "1+3", assistOwn "idc-Assistance" "MCG" [("affectedCarrierFreqCombList", "1+2"), ("combination of 1+2", "UL CA"), ("victimSystemType of 1+2", "wlan"), ("affectedCarrierFreqCombList", "1+3"), ("combination of 1+3", "NR-DC"), ("victimSystemType of 1+3", "gps")]]
    [("idc-Assistance", present), ("affectedCarrierFreqCombList", "1+2"), ("victimSystemType of 1+2", "wlan")]
  broken := assistMsg [assistProvides "idc-Assistance"] [assistCandidate "1+2", assistOwn "idc-Assistance" "MCG" [("affectedCarrierFreqCombList", "1+2"), ("combination of 1+2", "UL CA"), ("victimSystemType of 1+2", "bluetooth")]] [("idc-Assistance", present)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistCombosTold.watch : Watch assistCombosTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- A list of enhanced FDM information, with what is said of each range in it. Once one affected entry is covered by the candidates, all affected entries may be there, and the covered ones must. -/
def assistRangesRight {l : List Act} (x : RrcDeed l) (list : String) (members : String → List String) : Bool :=
  let own := assistHeld x "idc-FDM-Assistance"; let due := assistAffected x "idc-FDM-Assistance" list; let sent := x.sent.all list
  due.all sent.contains && sent.all fun e => !due.isEmpty && (own.all list).contains e && assistDirectionRight x.sent own e && (!x.sent.has (resumeEntryOf "victimSystemType" e) || assistVictimsRight x.sent own e) && (members e).all fun r => assistSaysOf x.sent own r ["centerFreq", "affectedBandwidth"]
/-- A message for enhanced FDM information on IDC has affectedCarrierFreqRangeList if the UE has problems that it cannot solve by itself on a frequency range that overlaps one of candidateServingFreqRangeListNR and whose centre frequency is inside it, with an entry for each such range; and affectedCarrierFreqRangeCombList if it has such problems on a supported UL CA or NR-DC combination each of whose affected ranges is so placed, with an entry for each such combination. Without such a range, or such a combination, the list is absent.
    Each frequency range, alone or in a combination, has its centerFreq and its affectedBandwidth; each entry has its interferenceDirection, as the UE finds it. victimSystemType is optional; if it is there it names the systems that NR disturbs. An affected range that the candidates do not cover may be in the list beside one that they do. -/
abbrev assistRangesTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "idc-FDM-Assistance"
  demands x := assistRangesRight x "affectedCarrierFreqRangeList" (fun e => [e]) ∧ assistRangesRight x "affectedCarrierFreqRangeCombList" fun e => (assistHeld x "idc-FDM-Assistance").all (resumeEntryOf "range" e)
  respected := assistMsg [assistProvides "idc-FDM-Assistance"] [assistCandidate "r1", assistOwn "idc-FDM-Assistance" "MCG" [("affectedCarrierFreqRangeList", "r1"), ("centerFreq of r1", "632000"), ("affectedBandwidth of r1", "mhz20"), ("interferenceDirection of r1", "nr"), ("victimSystemType of r1", "wlan")]]
    [("idc-FDM-Assistance", present), ("affectedCarrierFreqRangeList", "r1"), ("centerFreq of r1", "632000"), ("affectedBandwidth of r1", "mhz20"), ("interferenceDirection of r1", "nr")]
  broken := assistMsg [assistProvides "idc-FDM-Assistance"] [assistCandidate "c1", assistOwn "idc-FDM-Assistance" "MCG" [("affectedCarrierFreqRangeCombList", "c1"), ("range of c1", "r1"), ("range of c1", "r2"), ("centerFreq of r1", "632000"), ("affectedBandwidth of r1", "mhz20"), ("centerFreq of r2", "640000"), ("affectedBandwidth of r2", "mhz20"), ("interferenceDirection of c1", "nr")]]
    [("idc-FDM-Assistance", present), ("affectedCarrierFreqRangeCombList", "c1"), ("centerFreq of r1", "632000"), ("affectedBandwidth of r1", "mhz20"), ("interferenceDirection of c1", "nr")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistRangesTold.watch : Watch assistRangesTold where read := rrcDeeds [submission ueAssistanceInformation]
/-- A UE that tells of a frequency range with IDC problems, configured without candidateBandwidth, may give it any bandwidth that affectedBandwidth can express, within the limits that 38.101-1, 38.101-2, 38.101-3 and 38.101-5 set to the band; no candidate bandwidth is there to restrict it. -/
abbrev assistAnyBandwidth : Rule assistDeed where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.submits ueAssistanceInformation ∧ assistTells x "idc-FDM-Assistance" ∧ x.isNot (configuredWith "candidateBandwidth") ∧ assistAffected x "idc-FDM-Assistance" "affectedCarrierFreqRangeList" ≠ []
  demands x := x.done = true ∧ (assistAffected x "idc-FDM-Assistance" "affectedCarrierFreqRangeList").all fun r => assistSaysOf x.sent (assistHeld x "idc-FDM-Assistance") r ["affectedBandwidth"]
  respected := assistRangesTold.respected
  broken := assistMsg [assistProvides "idc-FDM-Assistance"] [assistCandidate "r1", assistOwn "idc-FDM-Assistance" "MCG" [("affectedCarrierFreqRangeList", "r1"), ("centerFreq of r1", "632000"), ("affectedBandwidth of r1", "mhz20"), ("interferenceDirection of r1", "nr")]]
    [("idc-FDM-Assistance", present), ("affectedCarrierFreqRangeList", "r1"), ("centerFreq of r1", "632000"), ("affectedBandwidth of r1", "mhz5"), ("interferenceDirection of r1", "nr")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistAnyBandwidth.watch : Watch assistAnyBandwidth where read := rrcDeeds [submission ueAssistanceInformation]

def assistAffectedLists : List String := ["affectedCarrierFreqList", "affectedCarrierFreqCombList", "affectedCarrierFreqRangeList", "affectedCarrierFreqRangeCombList"]
def assistTdmParts : List String := ["cycleLength", "startOffset", "slotOffset", "activeDuration"]
/-- A message for TDM information on IDC has idc-TDM-Assistance if all of this holds, and not otherwise: the UE has problems that it cannot solve by itself on a candidate frequency or frequency range, or on a supported UL CA or NR-DC combination made of them; the message has one of the lists of affected frequencies, frequency ranges or combinations of either; idc-TDM-AssistanceConfig is set to setup. The field then has the pattern that the UE prefers so as to resolve the problem: cycleLength, startOffset, slotOffset and activeDuration. -/
abbrev assistTdmTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "idc-TDM-Assistance"
  demands x := (let g := assistGroup x "idc-TDM-Assistance"
  let due := assistIdcProblem [assistFreqs, assistRanges] g (x.retag []) && assistAffectedLists.any x.sent.has && x.is (assistSet "idc-TDM-AssistanceConfig of idc-AssistanceConfig" g)
  x.sent.has "idc-TDM-Assistance" == due && assistTdmParts.all fun p => if due then x.sent.has (resumeEntryOf p "idc-TDM-Assistance") && assistSame x.sent (assistHeld x "idc-TDM-Assistance") (resumeEntryOf p "idc-TDM-Assistance") p else !x.sent.has (resumeEntryOf p "idc-TDM-Assistance")) = true
  respected := assistMsg [assistProvides "idc-Assistance", assistProvides "idc-TDM-Assistance"]
    [assistIdcOn assistFreqs, assistSet "idc-TDM-AssistanceConfig of idc-AssistanceConfig" "MCG", assistCandidate "632000", assistOwn "idc-Assistance" "MCG" [("affectedCarrierFreqList", "632000"), ("interferenceDirection of 632000", "nr")],
     assistOwn "idc-TDM-Assistance" "MCG" [("cycleLength", "ms20"), ("activeDuration", "ms10")] [("startOffset", 3), ("slotOffset", 0)]]
    [("idc-Assistance", present), ("affectedCarrierFreqList", "632000"), ("interferenceDirection of 632000", "nr"), ("idc-TDM-Assistance", present), ("cycleLength of idc-TDM-Assistance", "ms20"), ("activeDuration of idc-TDM-Assistance", "ms10")] [("startOffset of idc-TDM-Assistance", 3), ("slotOffset of idc-TDM-Assistance", 0)]
  broken := assistMsg [assistProvides "idc-TDM-Assistance"] [assistIdcOn assistFreqs, assistSet "idc-TDM-AssistanceConfig of idc-AssistanceConfig" "MCG"] [("idc-TDM-Assistance", present)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistTdmTold.watch : Watch assistTdmTold where read := rrcDeeds [submission ueAssistanceInformation]

/-! ## MUSIM -/

/-- What the UE has to tell on its gaps and on leaving is one fact, for both kinds. -/
def assistMusim := "musim-Assistance"
def assistForMusim {l : List Act} (x : RrcDeed l) : Bool := assistTells x assistGapList || assistTells x "musim-PreferredRRC-State"
def assistPeriodic (own : RrcMessage) : List String := (own.all assistGapList).filter fun g => own.has (resumeEntryOf "musim-GapRepetitionAndOffset" g)
/-- A message for MUSIM gaps, or to leave RRC_CONNECTED for MUSIM, has in musim-GapPreferenceList one entry for each gap that the UE prefers, four at most, and no other. Each has musim-GapLength, and a periodic gap also musim-GapRepetitionAndOffset, as the UE prefers them; at most one is aperiodic, without musim-GapRepetitionAndOffset, and it may have musim-Starting-SFN-AndSubframe, the frame and subframe where the UE prefers it to start. A UE that prefers no gap any more leaves the list out. -/
abbrev assistGapsTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistForMusim x
  demands x := (let own := assistHeld x assistMusim; let sent := x.sent.all assistGapList; let periodic := assistPeriodic own
  sent == own.all assistGapList && decide (sent.length ≤ 4) && decide ((sent.filter fun g => !periodic.contains g).length ≤ 1) && sent.all fun g =>
    assistSaysOf x.sent own g ["musim-GapLength"] && assistSame x.sent own (resumeEntryOf "musim-GapRepetitionAndOffset" g) (resumeEntryOf "musim-GapRepetitionAndOffset" g) &&
    (!x.sent.has (resumeEntryOf "musim-Starting-SFN-AndSubframe" g) || (!periodic.contains g && assistSame x.sent own (resumeEntryOf "musim-Starting-SFN-AndSubframe" g) (resumeEntryOf "musim-Starting-SFN-AndSubframe" g)))) = true
  respected := assistMsg [assistProvides assistGapList] [assistOwn assistMusim "" [(assistGapList, "gap 1"), ("musim-GapLength of gap 1", "ms6"), ("musim-GapRepetitionAndOffset of gap 1", "ms1280 5")]] [(assistGapList, "gap 1"), ("musim-GapLength of gap 1", "ms6"), ("musim-GapRepetitionAndOffset of gap 1", "ms1280 5")]
  broken := assistMsg [assistProvides assistGapList] [assistOwn assistMusim "" [(assistGapList, "gap 1"), ("musim-GapLength of gap 1", "ms6"), ("musim-GapRepetitionAndOffset of gap 1", "ms1280 5")]] [(assistGapList, "gap 1"), ("musim-GapLength of gap 1", "ms3"), ("musim-GapRepetitionAndOffset of gap 1", "ms1280 5")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistGapsTold.watch : Watch assistGapsTold where read := rrcDeeds [submission ueAssistanceInformation]

def assistPriorities := "musim-GapPriorityPreferenceList"
/-- In the same message, a UE configured to provide the priority of MUSIM gaps, and that has a preference on it, has musim-GapPriorityPreferenceList, with the priority that it prefers for each periodic gap of musim-GapPreferenceList: as many entries as there are periodic gaps, in the same order. So configured, and with a preference to keep all MUSIM gaps that collide, it has musim-GapKeepPreference. Without the preference, the configuration, or any preference on gaps, the field is absent. -/
abbrev assistPrioritiesTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "5.7.4.2"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistForMusim x
  demands x := (let own := assistHeld x assistMusim; let may := x.is (assistSet "musim-GapPriorityAssistanceConfig") && own.has assistGapList
  x.sent.all assistPriorities == (if may && own.has assistPriorities then (assistPeriodic own).map fun g => (own.get (resumeEntryOf "priority" g)).getD "" else []) && x.sent.has "musim-GapKeepPreference" == (may && own.has "musim-GapKeepPreference")) = true
  respected := assistMsg [assistProvides assistGapList, assistProvides "musim-PreferredRRC-State"] [assistSet "musim-GapPriorityAssistanceConfig", assistPrefers "musim-PreferredRRC-State", assistOwn assistMusim "" [("musim-PreferredRRC-State", "idle"), (assistGapList, "gap 1"), ("musim-GapLength of gap 1", "ms6"), ("musim-GapRepetitionAndOffset of gap 1", "ms1280 5"), (assistPriorities, present), ("priority of gap 1", "3"), ("musim-GapKeepPreference", "true")]]
    [("musim-PreferredRRC-State", "idle"), (assistGapList, "gap 1"), ("musim-GapLength of gap 1", "ms6"), ("musim-GapRepetitionAndOffset of gap 1", "ms1280 5"), (assistPriorities, "3"), ("musim-GapKeepPreference", "true")]
  broken := assistMsg [assistProvides assistGapList] [assistOwn assistMusim "" []] [("musim-GapKeepPreference", "true")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistPrioritiesTold.watch : Watch assistPrioritiesTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- In a message for MUSIM gaps or to leave RRC_CONNECTED for MUSIM, a UE that prefers to leave RRC_CONNECTED has musim-PreferredRRC-State, set to the state that it prefers when it leaves, idle, inactive or outOfConnected, and another UE does not have it. -/
abbrev assistLeaveTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistForMusim x
  demands x := x.sent.get "musim-PreferredRRC-State" = (if x.is (assistPrefers "musim-PreferredRRC-State") then (assistHeld x assistMusim).get "musim-PreferredRRC-State" else none) ∧ (x.is (assistPrefers "musim-PreferredRRC-State") → (x.sent.get "musim-PreferredRRC-State").any ["idle", "inactive", "outOfConnected"].contains)
  respected := assistMsg [assistProvides "musim-PreferredRRC-State"] [assistPrefers "musim-PreferredRRC-State", assistOwn assistMusim "" [("musim-PreferredRRC-State", "idle")]] [("musim-PreferredRRC-State", "idle")]
  broken := assistMsg [assistProvides "musim-PreferredRRC-State"] [assistPrefers "musim-PreferredRRC-State", assistOwn assistMusim "" [("musim-PreferredRRC-State", "idle")]] []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistLeaveTold.watch : Watch assistLeaveTold where read := rrcDeeds [submission ueAssistanceInformation]

def assistForLimits {l : List Act} (x : RrcDeed l) : Bool := [assistOnCells, assistOnBands, assistNoRestriction].any (assistTells x)
def assistLimits {l : List Act} (x : RrcDeed l) : RrcMessage := if assistTells x assistNoRestriction then {} else assistHeld x "musim-CapRestriction"
def assistCellLimits : List String := ["musim-MIMO-Layers-DL", "musim-MIMO-Layers-UL", "musim-SupportedBandwidth-DL", "musim-SupportedBandwidth-UL"]
def assistCcLimits : List String := ["musim-MaxCC-TotalDL", "musim-MaxCC-TotalUL", "musim-MaxCC-FR1-DL", "musim-MaxCC-FR1-UL", "musim-MaxCC-FR2-1-DL", "musim-MaxCC-FR2-1-UL", "musim-MaxCC-FR2-2-DL", "musim-MaxCC-FR2-2-UL"]
/-- A message for the temporary capability restriction of MUSIM has musim-CapRestriction, with what the UE prefers on serving cells, and with no part on which it has no preference any more:
    in musim-Cell-SCG-ToRelease, musim-CellToRelease with the serving cells that it prefers released, never the PCell, which is the serving cell 0, and scg-ReleasePreference if it prefers the SCG released;
    in musim-CellToAffectList, one entry for each serving cell whose capabilities it prefers restricted, with its index and, of the numbers of MIMO layers and the supported bandwidths in downlink and in uplink, those that it restricts;
    in musim-MaxCC, the numbers of component carriers at most, of those that it restricts: in downlink and in uplink, in total, on FR1, on FR2-1 and on FR2-2.
    To tell that there is no restriction, none of these is there. -/
abbrev assistCellLimitsTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistForLimits x
  demands x := (let own := assistLimits x; let same (f : String) := assistSame x.sent own f f
  x.sent.has "musim-CapRestriction" && same "musim-CellToRelease" && !x.sent.says "musim-CellToRelease" "0" && x.sent.has "scg-ReleasePreference" == own.has "scg-ReleasePreference" && same "musim-CellToAffectList" &&
  (own.all "musim-CellToAffectList").all (fun c => assistCellLimits.any (fun p => own.has (resumeEntryOf p c)) && assistCellLimits.all fun p => same (resumeEntryOf p c)) && assistCcLimits.all fun p => same (resumeEntryOf p "musim-MaxCC")) = true
  respected := assistMsg [assistProvides assistOnCells] [assistOwn "musim-CapRestriction" "" [("musim-CellToRelease", "2"), ("scg-ReleasePreference", "true"), ("musim-CellToAffectList", "1")] [("musim-MIMO-Layers-DL of 1", 2)]]
    [("musim-CapRestriction", present), ("musim-CellToRelease", "2"), ("scg-ReleasePreference", "true"), ("musim-CellToAffectList", "1")] [("musim-MIMO-Layers-DL of 1", 2)]
  broken := assistMsg [assistProvides assistOnBands] [assistOwn "musim-CapRestriction" "" [] [("musim-MaxCC-TotalDL of musim-MaxCC", 2)]] [("musim-CapRestriction", present)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistCellLimitsTold.watch : Watch assistCellLimitsTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- The stored value: the number of bands in musim-CandidateBandList. -/
def assistBandCount := "number of bands of musim-CandidateBandList"
def assistIndexRight {l : List Act} (x : RrcDeed l) (i : String) : Bool := decide (1 ≤ assistNumber i) && (x.value assistBandCount).all fun n => decide (assistNumber i ≤ assistNumber n)
/-- In the same message, musim-AffectedBandsList has one entry for each band, and each combination of bands, whose capabilities the UE prefers restricted, and musim-AvoidedBandsList one for each that it prefers avoided, and neither has another; without any, the list is absent. In each entry every band of it has its musim-bandEntryIndex, its place in musim-CandidateBandList counted from 1; in the first list each band has also musim-CapabilityRestricted, with those of the numbers of MIMO layers and the supported bandwidths that the UE restricts. To tell that there is no restriction, neither list is there. -/
abbrev assistBandLimitsTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistForLimits x
  demands x := (let own := assistLimits x; let same (f : String) := assistSame x.sent own f f
  ["musim-AffectedBandsList", "musim-AvoidedBandsList"].all fun list => same list && (own.all list).all fun e =>
    let bands := x.sent.all (resumeEntryOf "musim-bandEntryIndex" e)
    !bands.isEmpty && same (resumeEntryOf "musim-bandEntryIndex" e) && bands.all (assistIndexRight x) &&
    (list == "musim-AvoidedBandsList" || bands.all fun b => x.sent.has (resumeEntryOf "musim-CapabilityRestricted" (e ++ " " ++ b)) && assistCellLimits.all fun p => same (resumeEntryOf p (e ++ " " ++ b)))) = true
  respected := assistMsg [assistProvides assistOnCells, assistProvides assistOnBands] [assistOwn "musim-CapRestriction" "" [("musim-CellToRelease", "2"), ("musim-AffectedBandsList", "entry 1"), ("musim-bandEntryIndex of entry 1", "1"), ("musim-AvoidedBandsList", "entry 2"), ("musim-bandEntryIndex of entry 2", "1"), ("musim-bandEntryIndex of entry 2", "2")] [("musim-MIMO-Layers-DL of entry 1 1", 2)]]
    [("musim-CapRestriction", present), ("musim-CellToRelease", "2"), ("musim-AffectedBandsList", "entry 1"), ("musim-bandEntryIndex of entry 1", "1"), ("musim-CapabilityRestricted of entry 1 1", present), ("musim-AvoidedBandsList", "entry 2"), ("musim-bandEntryIndex of entry 2", "1"), ("musim-bandEntryIndex of entry 2", "2")]
    [("musim-MIMO-Layers-DL of entry 1 1", 2)] [(assistBandCount, "2")]
  broken := assistMsg [assistProvides assistOnBands] [assistOwn "musim-CapRestriction" "" [("musim-AvoidedBandsList", "entry 2"), ("musim-bandEntryIndex of entry 2", "1"), ("musim-bandEntryIndex of entry 2", "2")]] [("musim-CapRestriction", present), ("musim-AvoidedBandsList", "entry 2"), ("musim-bandEntryIndex of entry 2", "1")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistBandLimitsTold.watch : Watch assistBandLimitsTold where read := rrcDeeds [submission ueAssistanceInformation]

/-- Facts: the UE capability does not have the band or the combination of bands of this entry; what it allows at most on the bands of the entries, under the names of the fields that restrict it. -/
def assistUnsupported (entry : String) : Act := { verb := "has no support in its UE capability for the bands of", name := entry }
def assistCapability (numbers : List (String × Nat)) : Act := { verb := "allows at most in its UE capability", about := pack ({ numbers := numbers } : RrcMessage) }
def assistCapabilityOf {l : List Act} (x : RrcDeed l) : RrcMessage := ((x.known.find? fun a => a.verb == (assistCapability []).verb).map fun a => unpack a.about).getD {}
/-- The bands and the combinations of bands of musim-AffectedBandsList and musim-AvoidedBandsList are ones that the UE capability has; and in the first list the numbers of MIMO layers and the bandwidths go at most up to what this capability allows for the band or the combination. A number for which the capability is not known is not judged. -/
abbrev assistWithinCapability : Rule assistDeed where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x
  demands x := (["musim-AffectedBandsList", "musim-AvoidedBandsList"].all fun list => (x.sent.all list).all fun e => x.isNot (assistUnsupported e)) ∧
    (x.sent.all "musim-AffectedBandsList").all fun e => (x.sent.all (resumeEntryOf "musim-bandEntryIndex" e)).all fun b => assistCellLimits.all fun p =>
      let place := resumeEntryOf p (e ++ " " ++ b)
      (x.sent.number place).all fun n => ((assistCapabilityOf x).number place).all fun m => decide (n ≤ m)
  respected := assistMsg [assistProvides assistOnBands] [assistCapability [("musim-MIMO-Layers-DL of entry 1 1", 4)], assistOwn "musim-CapRestriction" "" [("musim-AffectedBandsList", "entry 1"), ("musim-bandEntryIndex of entry 1", "1")] [("musim-MIMO-Layers-DL of entry 1 1", 2)]]
    [("musim-CapRestriction", present), ("musim-AffectedBandsList", "entry 1"), ("musim-bandEntryIndex of entry 1", "1"), ("musim-CapabilityRestricted of entry 1 1", present)] [("musim-MIMO-Layers-DL of entry 1 1", 2)]
  broken := assistMsg [assistProvides assistOnBands] [assistCapability [("musim-MIMO-Layers-DL of entry 1 1", 2)], assistOwn "musim-CapRestriction" "" [("musim-AffectedBandsList", "entry 1"), ("musim-bandEntryIndex of entry 1", "1")] [("musim-MIMO-Layers-DL of entry 1 1", 4)]]
    [("musim-CapRestriction", present), ("musim-AffectedBandsList", "entry 1"), ("musim-bandEntryIndex of entry 1", "1"), ("musim-CapabilityRestricted of entry 1 1", present)] [("musim-MIMO-Layers-DL of entry 1 1", 4)]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistWithinCapability.watch : Watch assistWithinCapability where read := rrcDeeds [submission ueAssistanceInformation]

/-- A message for the gap requirements that go with MUSIM has musim-NeedForGapsInfoNR, with one entry of intraFreq-needForGap for each NR serving cell and one of interFreq-needForGap for each supported NR band, only those of requestedTargetBandFilterNR when NeedForGapsConfigNR has it, each with the requirement that the UE has there. This is for a UE without NR-DC and NE-DC: with either configured, the field is absent. -/
abbrev assistGapNeedsTold : Rule assistDeed where
  sources := [⟨"38.331", "5.7.4.3"⟩, ⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := assistSends x ∧ assistTells x "musim-NeedForGapsInfoNR"
  demands x := if x.is generalNrScg ∨ x.is generalEutraScg then x.sent.has "musim-NeedForGapsInfoNR" = false else x.sent.has "musim-NeedForGapsInfoNR" ∧ resumeListRight x "intraFreq-needForGap" (resumeListed x.known (resumeServes "")) ∧ resumeListRight x "interFreq-needForGap" (resumeBandsDue x.known "NR" "requestedTargetBandFilterNR")
  respected := assistMsg [assistProvides "musim-NeedForGapsInfoNR"] [resumeServes "0", resumeSupportsBand "NR" "78", resumeSupportsBand "NR" "1", configuredWith "requestedTargetBandFilterNR", resumeFilterBand "requestedTargetBandFilterNR" "78"]
    [("musim-NeedForGapsInfoNR", present), ("intraFreq-needForGap", "0"), ("intraFreq-needForGap of 0", "no-gap"), ("interFreq-needForGap", "78"), ("interFreq-needForGap of 78", "gap")] [] [("intraFreq-needForGap of 0", "no-gap"), ("interFreq-needForGap of 78", "gap")]
  broken := assistMsg [assistProvides "musim-NeedForGapsInfoNR"] [resumeServes "0", resumeSupportsBand "NR" "78"] [("musim-NeedForGapsInfoNR", present), ("intraFreq-needForGap", "0"), ("intraFreq-needForGap of 0", "no-gap")] [] [("intraFreq-needForGap of 0", "no-gap"), ("interFreq-needForGap of 78", "gap")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistGapNeedsTold.watch : Watch assistGapNeedsTold where read := rrcDeeds [submission ueAssistanceInformation]

/-! ## What becomes of the restrictions -/

/-- Deed of the network: it configures the UE with these bands, each named by its place in musim-CandidateBandList, with for each the numbers of MIMO layers and the bandwidths in MHz per carrier. Cause: a configuration to make. -/
def assistGivesBands (bands : List String) (numbers : List (String × Nat) := []) : Act := { verb := "configures the UE with the bands", about := pack ({ fields := bands.map fun b => ("band", b), numbers := numbers } : RrcMessage) }
def assistToConfigure := meetsInRrc "bands to configure"
/-- Facts of the network: the UE has told it that it prefers this combination of bands avoided; that it prefers this one restricted to these numbers. -/
def assistToldAvoided (bands : List String) : Act := { verb := "was told by the UE to avoid, for MUSIM, the combination of bands", about := pack ({ fields := bands.map fun b => ("band", b) } : RrcMessage) }
def assistToldRestricted (bands : List String) (numbers : List (String × Nat)) : Act := { verb := "was told by the UE to restrict, for MUSIM, the combination of bands", about := pack ({ fields := bands.map fun b => ("band", b), numbers := numbers } : RrcMessage) }
/-- What the UE told of these combinations that the configuration contains. -/
def assistToldOf {l : List Act} (x : RrcDeed l) (verb : String) : List RrcMessage := ((x.known.filter (·.verb == verb)).map fun a => (unpack a.about : RrcMessage)).filter fun t => (t.all "band").all ((generalContent x).all "band").contains
/-- The network should respect the MUSIM restrictions that the UE told: it does not configure the UE with bands that contain a band or a combination of bands of musim-AvoidedBandsList, and, with bands that contain one of musim-AffectedBandsList, it goes on none of them above the numbers of MIMO layers and the bandwidths that the UE told for it. -/
abbrev assistNetworkRespects : Rule (RrcDeed [FiveG.NrIdle.kind (assistGivesBands [])]) where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .should
  actors := ["network"]
  applies x := x.done ∧ (assistToldOf x (assistToldAvoided []).verb ≠ [] ∨ assistToldOf x (assistToldRestricted [] []).verb ≠ [])
  demands x := assistToldOf x (assistToldAvoided []).verb = [] ∧ (assistToldOf x (assistToldRestricted [] []).verb).all fun t => t.numbers.all fun (p, most) => ((generalContent x).number p).all fun n => decide (n ≤ most)
  respected := upon assistToConfigure (assistGivesBands ["1", "2"] [("musim-MIMO-Layers-DL of 1", 2)]) [assistToldRestricted ["1"] [("musim-MIMO-Layers-DL of 1", 2)], assistToldAvoided ["1", "3"]]
  broken := upon assistToConfigure (assistGivesBands ["1", "3"]) [assistToldAvoided ["1", "3"]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistNetworkRespects.watch : Watch assistNetworkRespects where read := rrcDeeds [FiveG.NrIdle.kind (assistGivesBands [])]

/-- Cause: MUSIM gaps collide. Fact: the UE asked for MUSIM gaps with musim-GapKeepPreference. Deed: those with the lower priority are dropped, as 38.133 says. -/
def assistGapsCollide := meetsInRrc "collision of MUSIM gaps"
def assistAskedToKeep := fact "having asked for its MUSIM gaps with musim-GapKeepPreference"
def assistDropsGaps := discarding "colliding MUSIM gaps of lower priority, as 38.133 says"
/-- When MUSIM gaps collide and the UE had asked for them without musim-GapKeepPreference, those with the lower priority are dropped, as 38.133 says. -/
abbrev assistColliding : Rule (RrcDeed [assistDropsGaps]) where
  sources := [⟨"38.331", "UEAssistanceInformation"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after assistGapsCollide ∧ x.isNot assistAskedToKeep
  demands x := x.done = true
  respected := upon assistGapsCollide assistDropsGaps
  broken := upon assistGapsCollide assistDropsGaps (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assistColliding.watch : Watch assistColliding where read := rrcDeeds [assistDropsGaps]

end FiveG.NrRrc
