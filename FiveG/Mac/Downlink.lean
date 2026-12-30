import FiveG.Mac.Transfer

/-! The transfer of data on the downlink (38.321 5.3): downlink assignments (5.3.1), the HARQ entity (5.3.2.1) and the HARQ process (5.3.2.2), disassembly and demultiplexing (5.3.3); and the reception of PCH (5.5) and BCH (5.6). -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Causes -/

/-- The flags of a downlink assignment: what the PDCCH contents indicate. -/
def spsActivation := "SPS activation"
def spsDeactivation := "SPS deactivation"
def dlFlags : List String := [spsActivation, spsDeactivation]
/-- A downlink assignment received on the PDCCH for this RNTI, for this Serving Cell and HARQ process, with its NDI (−1 when it has none). -/
def dlAssignment (rnti c p : String) (ndiValue : Int) (fl : List String := []) : Act :=
  { verb := "receives a downlink assignment", name := rnti, value := c, about := p, numbers := ndiValue :: flags dlFlags fl }
/-- A PDSCH duration of an activated configured downlink assignment of this configuration on this cell starts, in this SFN and slot; `overlapping`: it overlaps the PDSCH duration of a downlink assignment received on the PDCCH for the cell. -/
def configuredDl (c config : String) (sfn slot : Int) (overlapping : Bool) : Act :=
  { verb := "reaches a PDSCH duration of a configured downlink assignment", name := config, value := c, numbers := [sfn, slot, if overlapping then 1 else 0] }

/-- The flags of a transport block received by a HARQ process:
`ndiToggled` the NDI was provided and is toggled, as 5.3.1 makes the entity consider it or as it differs from `lastNdi`; `firstOfTb` the very first transmission of the TB, with no previous NDI;
`firstBySchedule` the first transmission of the TB that the system information schedule, the MCCH schedule, or the MTCH schedule or the DCI gives; `decoded` the data that the entity attempted to decode was decoded; `decodedBefore` the data of this TB was decoded before;
`firstAfterActivation` the first transmission on a configured downlink assignment after its activation; `firstAfterInit` the first PDSCH transmission after the configured downlink assignment was initialised or re-initialised; `inBundle` a transmission of the bundle under way (`bundleOn`). -/
def ndiToggled := "NDI toggled"
def firstOfTb := "very first transmission of the TB"
def firstBySchedule := "first transmission by the schedule"
def decoded := "decoded"
def decodedBefore := "decoded before"
def firstAfterActivation := "first transmission after activation"
def firstAfterInit := "first transmission after initialisation"
def inBundle := "in the bundle under way"
def tbFlags : List String := [ndiToggled, firstOfTb, firstBySchedule, decoded, decodedBefore, firstAfterActivation, firstAfterInit, inBundle]
/-- A transport block on the DL-SCH with its HARQ information, for the HARQ process `p` that the HARQ information indicates (`broadcastProcess` for BCCH), received for this RNTI or configured downlink assignment (`via`). -/
def receivesTb (c p via : String) (fl : List String := []) : Act := { verb := "receives a transport block", name := via, value := c, about := p, numbers := flags tbFlags fl }
/-- A bundle of a downlink assignment is under way on this HARQ process. -/
def bundleOn (p : String) : Act := fact "bundle under way on the HARQ process" "" p
def rrcInactive := fact "in RRC_INACTIVE"

/-- A MAC PDU reaches the disassembly and demultiplexing entity, received for this RNTI or configured downlink assignment, with the LCIDs or eLCIDs of its subPDUs. -/
def demuxPdu (via : String) (lcids : List Int) : Act := { verb := "receives a MAC PDU to demultiplex", name := via, numbers := lcids }
/-- RRC configured this LCID or eLCID. -/
def lcidConfigured (n : Int) : Act := configured "LCID" [] (toString n)
def discardsSubPdu (n : Int) : Act := { verb := "discards", name := "subPDU", numbers := [n] }
def macSdu := "MAC SDU"

/-- A PCH assignment received on the PDCCH for the P-RNTI; `ok`: the TB on the PCH was decoded. A TB received on the BCH; `ok` likewise. -/
def pchAssignment (ok : Bool) : Act := { verb := "receives a PCH assignment", name := pRnti, numbers := [if ok then 1 else 0] }
def bchReceived (ok : Bool) : Act := { verb := "receives the BCH", numbers := [if ok then 1 else 0] }

/-! ## Downlink assignments (5.3.1) -/

def readDl := look (reacting .dlAssignment (causeIs "receives a downlink assignment"))
def readDlConfigured := look (reacting .dlConfigured (causeIs "reaches a PDSCH duration of a configured downlink assignment"))

/-- The kind of the previous downlink assignment of a HARQ process, if the course says it. -/
def prevDl (m : Memory) (p : String) : String := ((m.get "is" "previous downlink assignment of the HARQ process" p).map (·.value)).getD ""
/-- The HARQ processes named by a fact. -/
def aboutsOf (m : Memory) (name : String) : List String := (m.facts.filter fun f => f.verb == "is" && f.name == name).map (·.about)
/-- An RNTI of the first branch of 5.3.1: the C-RNTI, the TEMPORARY_C-RNTI, a G-RNTI for multicast MTCH. -/
def dynamicDl (m : Memory) (r : String) : Bool := r == cRnti || r == tcRnti || (isGRnti r && m.is (multicastMtch r))
def csDl (r : String) : Bool := r == csRnti || isGCsRnti r

namespace Reaction
def rnti {k : On} (x : Reaction k) : String := x.act.name
def cellOf {k : On} (x : Reaction k) : String := x.act.value
def process {k : On} (x : Reaction k) : String := x.act.about
def ndiOf {k : On} (x : Reaction k) : Int := (x.act.at 0).getD (-1)
end Reaction

/-- 5.3.1 makes the NDI be considered toggled: the first downlink assignment for the TEMPORARY_C-RNTI; for the C-RNTI, a previous assignment of the process for the CS-RNTI, a G-CS-RNTI or a configured one;
for a G-RNTI for multicast MTCH, a previous assignment for the CS-RNTI, a G-CS-RNTI, another G-RNTI, the C-RNTI or a configured one. -/
def forcedToggle (x : Reaction .dlAssignment) : Bool :=
  let r := x.rnti; let prev := prevDl x.m x.process
  let configuredOrCs := prev == csRnti || isGCsRnti prev || prev == configuredUnicast || prev == configuredMulticast
  (r == tcRnti && x.m.is firstForTcRnti) || (r == cRnti && configuredOrCs) || (isGRnti r && x.m.is (multicastMtch r) && (configuredOrCs || (isGRnti prev && prev != r) || prev == cRnti))

/-- In a downlink assignment for the C-RNTI, the TEMPORARY_C-RNTI or a G-RNTI for multicast MTCH, the NDI of the HARQ process is considered toggled, whatever its value, when it is the first one for the TEMPORARY_C-RNTI,
or when the previous assignment of that process was for the CS-RNTI or a G-CS-RNTI or a configured one (and, for the G-RNTI, also for another G-RNTI or for the C-RNTI). -/
abbrev dlForcedToggle : Rule (Reaction .dlAssignment) where
  sources := [⟨"38.321", "5.3.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := dynamicDl x.m x.rnti = true ∧ forcedToggle x = true
  demands x := x.fulfils (considers ndi toggled x.process) = true ∧ x.does (considers ndi notToggled x.process) = false
  respected := { m := { facts := [previousDl "PCell HARQ 0" csRnti] }, act := dlAssignment cRnti "PCell" "PCell HARQ 0" 0, cause := dlAssignment cRnti "PCell" "PCell HARQ 0" 0,
                 did := [considers ndi toggled "PCell HARQ 0", delivers dlInfo "PCell" "PCell HARQ 0"] }
  broken := { m := { facts := [previousDl "PCell HARQ 0" csRnti] }, act := dlAssignment cRnti "PCell" "PCell HARQ 0" 0, cause := dlAssignment cRnti "PCell" "PCell HARQ 0" 0,
              did := [considers ndi notToggled "PCell HARQ 0", delivers dlInfo "PCell" "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlForcedToggle.watch : Watch dlForcedToggle where read := readDl

/-- Out of the cases of `dlForcedToggle`, a downlink assignment for the C-RNTI or a G-RNTI for multicast MTCH has its NDI considered toggled exactly when it differs from the NDI of the previous transmission of the process,
where the assignments for the TEMPORARY_C-RNTI are left out. -/
abbrev dlNdiComparison : Rule (Reaction .dlAssignment) where
  sources := [⟨"38.321", "5.3.1"⟩, ⟨"38.321", "5.3.2.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.rnti = cRnti ∨ (isGRnti x.rnti = true ∧ x.m.is (multicastMtch x.rnti) = true)) ∧ forcedToggle x = false ∧ (x.m.knows "NDI of the previous transmission" x.process).isSome
  demands x := ∀ v ∈ x.m.knows "NDI of the previous transmission" x.process,
    x.exactly (considers ndi toggled x.process) (x.ndiOf != v) = true ∧ x.exactly (considers ndi notToggled x.process) (x.ndiOf == v) = true
  respected := { m := { facts := [lastNdi "PCell HARQ 0" 0] }, act := dlAssignment cRnti "PCell" "PCell HARQ 0" 1, cause := dlAssignment cRnti "PCell" "PCell HARQ 0" 1,
                 did := [considers ndi toggled "PCell HARQ 0", delivers dlInfo "PCell" "PCell HARQ 0"] }
  broken := { m := { facts := [lastNdi "PCell HARQ 0" 0] }, act := dlAssignment cRnti "PCell" "PCell HARQ 0" 1, cause := dlAssignment cRnti "PCell" "PCell HARQ 0" 1,
              did := [considers ndi notToggled "PCell HARQ 0", delivers dlInfo "PCell" "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlNdiComparison.watch : Watch dlNdiComparison where read := readDl

/-- The timers that a downlink assignment of the first branch stops when they run: cg-SDT-RetransmissionTimer and configuredGrantTimer of the HARQ process of the initial CG-SDT transmission with CCCH message,
cg-RRC-RetransmissionTimer of the HARQ process of the first PUSCH transmission of a RACH-less handover or LTM cell switch. -/
def dlStopsNeeded (m : Memory) : List Act :=
  ((aboutsOf m "HARQ process of the initial CG-SDT transmission").flatMap fun p => [cgSdtRetxTimer, configuredGrantTimer].filterMap fun t => if m.runs t p then some (stops t p) else none)
  ++ ((aboutsOf m "HARQ process of the first PUSCH transmission").filterMap fun p => if m.runs cgRrcRetxTimer p then some (stops cgRrcRetxTimer p) else none)

/-- A downlink assignment for the C-RNTI, the TEMPORARY_C-RNTI or a G-RNTI for multicast MTCH stops, if it runs, the cg-SDT-RetransmissionTimer and the configuredGrantTimer of the HARQ process of the initial CG-SDT transmission with CCCH message,
and the cg-RRC-RetransmissionTimer of the HARQ process of the first PUSCH transmission of a RACH-less handover or RACH-less LTM cell switch. -/
abbrev dlStopsTimers : Rule (Reaction .dlAssignment) where
  sources := [⟨"38.321", "5.3.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := dynamicDl x.m x.rnti = true ∧ dlStopsNeeded x.m ≠ []
  demands x := x.meets (dlStopsNeeded x.m) = true
  respected := { m := { facts := [sdtProcess "PCell HARQ 1"], timers := [(cgSdtRetxTimer, "PCell HARQ 1")] }, act := dlAssignment cRnti "PCell" "PCell HARQ 0" 1, cause := dlAssignment cRnti "PCell" "PCell HARQ 0" 1,
                 did := [stops cgSdtRetxTimer "PCell HARQ 1", delivers dlInfo "PCell" "PCell HARQ 0"] }
  broken := { m := { facts := [sdtProcess "PCell HARQ 1"], timers := [(cgSdtRetxTimer, "PCell HARQ 1")] }, act := dlAssignment cRnti "PCell" "PCell HARQ 0" 1, cause := dlAssignment cRnti "PCell" "PCell HARQ 0" 1,
              did := [delivers dlInfo "PCell" "PCell HARQ 0"], omitted := [stops cgSdtRetxTimer "PCell HARQ 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlStopsTimers.watch : Watch dlStopsTimers where read := readDl

/-- What a grant or an assignment for the C-RNTI completes once the first PUSCH transmission to the cell is made: the RACH-less handover when one is ongoing, else the RACH-less LTM cell switch when one is ongoing. -/
def rachLessCompletion (m : Memory) (yes : Bool) : List (Act × Bool) :=
  let ho := yes && m.is rachLessHoOngoing; let ltm := yes && !m.is rachLessHoOngoing && m.is rachLessLtmOngoing
  [(considers rachLessHoName successfully, ho), (indicates upper (completedNote rachLessHoName), ho), (considers ltmCellSwitch successfully, ltm), (indicates upper (completedNote ltmCellSwitch), ltm)]

/-- A downlink assignment for the C-RNTI after the first PUSCH transmission to the Serving Cell completes an ongoing RACH-less handover, which is told to upper layers; else an ongoing RACH-less LTM cell switch, likewise.
No other downlink assignment says either completion, and none says both. -/
abbrev dlRachLessDone : Rule (Reaction .dlAssignment) where
  sources := [⟨"38.321", "5.3.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.rnti ≠ ""
  demands x := (rachLessCompletion x.m (x.rnti == cRnti && x.m.is (afterFirstPusch x.cellOf))).all (fun (a, c) => x.exactly a c) = true
  respected := { m := { facts := [afterFirstPusch "PCell", rachLessHoOngoing] }, act := dlAssignment cRnti "PCell" "PCell HARQ 0" 1, cause := dlAssignment cRnti "PCell" "PCell HARQ 0" 1,
                 did := [considers rachLessHoName successfully, indicates upper (completedNote rachLessHoName), delivers dlInfo "PCell" "PCell HARQ 0"] }
  broken := { m := { facts := [afterFirstPusch "PCell", rachLessHoOngoing] }, act := dlAssignment cRnti "PCell" "PCell HARQ 0" 1, cause := dlAssignment cRnti "PCell" "PCell HARQ 0" 1,
              did := [considers rachLessHoName successfully, delivers dlInfo "PCell" "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlRachLessDone.watch : Watch dlRachLessDone where read := readDl

/-- A downlink assignment for the C-RNTI, the TEMPORARY_C-RNTI or a G-RNTI for multicast MTCH, and one for the CS-RNTI or a G-CS-RNTI with NDI 1, is indicated to the HARQ entity with its HARQ information; one for the CS-RNTI or a G-CS-RNTI with NDI 0 is not. -/
abbrev dlDelivery : Rule (Reaction .dlAssignment) where
  sources := [⟨"38.321", "5.3.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := dynamicDl x.m x.rnti = true ∨ csDl x.rnti = true
  demands x := x.exactly (delivers dlInfo x.cellOf x.process) (dynamicDl x.m x.rnti || x.ndiOf == 1) = true
  respected := { m := {}, act := dlAssignment cRnti "PCell" "PCell HARQ 0" 1, cause := dlAssignment cRnti "PCell" "PCell HARQ 0" 1, did := [delivers dlInfo "PCell" "PCell HARQ 0"] }
  broken := { m := {}, act := dlAssignment cRnti "PCell" "PCell HARQ 0" 1, cause := dlAssignment cRnti "PCell" "PCell HARQ 0" 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlDelivery.watch : Watch dlDelivery where read := readDl

/-- In a downlink assignment for the CS-RNTI or a G-CS-RNTI with NDI 1, the NDI of the HARQ process is considered not toggled. -/
abbrev dlCsNotToggled : Rule (Reaction .dlAssignment) where
  sources := [⟨"38.321", "5.3.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := csDl x.rnti = true ∧ x.ndiOf = 1
  demands x := x.fulfils (considers ndi notToggled x.process) = true ∧ x.does (considers ndi toggled x.process) = false
  respected := { m := {}, act := dlAssignment csRnti "PCell" "PCell HARQ 0" 1, cause := dlAssignment csRnti "PCell" "PCell HARQ 0" 1,
                 did := [considers ndi notToggled "PCell HARQ 0", delivers dlInfo "PCell" "PCell HARQ 0"] }
  broken := { m := {}, act := dlAssignment csRnti "PCell" "PCell HARQ 0" 1, cause := dlAssignment csRnti "PCell" "PCell HARQ 0" 1,
              did := [considers ndi toggled "PCell HARQ 0", delivers dlInfo "PCell" "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dlCsNotToggled.watch : Watch dlCsNotToggled where read := readDl

/-- The timeAlignmentTimer that matters for the HARQ feedback: that of the TAG of the cell of the feedback, or, when that cell has two TAGs, that of the TAG of the TCI states used for the feedback. Whether it runs. -/
def feedbackTimerRuns (m : Memory) : Bool :=
  let c := ((m.get "is" "cell of the HARQ feedback").map (·.value)).getD ""; let tags := m.tagsOf c
  if tags.length == 2 then m.runs timeAlignmentTimer (((m.get "is" "TAG of the TCI states of the HARQ feedback").map (·.value)).getD "") else m.runs timeAlignmentTimer (tags.headD "")

/-- A downlink assignment for the CS-RNTI or a G-CS-RNTI with NDI 0 whose PDCCH contents indicate SPS deactivation clears the configured downlink assignment of the cell; a positive acknowledgement for the deactivation is indicated to the physical layer
exactly when the timeAlignmentTimer that matters for the HARQ feedback runs: that of the TAG of the cell of the feedback when this cell has one TAG, that of the TAG of the TCI states of the feedback when it has two. -/
abbrev spsDeactivated : Rule (Reaction .dlAssignment) where
  sources := [⟨"38.321", "5.3.1"⟩, ⟨"38.321", "5.8.1"⟩, ⟨"38.321", "5.8.1a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := csDl x.rnti = true ∧ x.ndiOf = 0 ∧ x.act.flagged 1 dlFlags spsDeactivation = true
  demands x := x.fulfils (clears configuredAssignment x.cellOf) = true ∧ x.exactly (instructs spsAck x.cellOf) (feedbackTimerRuns x.m) = true
  respected := { m := { facts := [feedbackCell "PCell", inTag "PCell" "TAG0"], timers := [(timeAlignmentTimer, "TAG0")] }, act := dlAssignment csRnti "PCell" "PCell HARQ 0" 0 [spsDeactivation],
                 cause := dlAssignment csRnti "PCell" "PCell HARQ 0" 0 [spsDeactivation], did := [clears configuredAssignment "PCell", instructs spsAck "PCell"] }
  broken := { m := { facts := [feedbackCell "PCell", inTag "PCell" "TAG0"] }, act := dlAssignment csRnti "PCell" "PCell HARQ 0" 0 [spsDeactivation],
              cause := dlAssignment csRnti "PCell" "PCell HARQ 0" 0 [spsDeactivation], did := [clears configuredAssignment "PCell", instructs spsAck "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spsDeactivated.watch : Watch spsDeactivated where read := readDl

/-- A downlink assignment for the CS-RNTI or a G-CS-RNTI with NDI 0 whose PDCCH contents indicate SPS activation, and not deactivation, is stored with its HARQ information as the configured downlink assignment of the cell,
which is initialised or re-initialised to start in its PDSCH duration and to recur as clause 5.8.1 or 5.8.1a says. -/
abbrev spsActivated : Rule (Reaction .dlAssignment) where
  sources := [⟨"38.321", "5.3.1"⟩, ⟨"38.321", "5.8.1"⟩, ⟨"38.321", "5.8.1a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := csDl x.rnti = true ∧ x.ndiOf = 0 ∧ x.act.flagged 1 dlFlags spsActivation = true ∧ x.act.flagged 1 dlFlags spsDeactivation = false
  demands x := x.meets [keepsConfigured "downlink assignment" x.cellOf, initialisesConfigured configuredAssignment x.cellOf] = true
  respected := { m := {}, act := dlAssignment csRnti "PCell" "PCell HARQ 0" 0 [spsActivation], cause := dlAssignment csRnti "PCell" "PCell HARQ 0" 0 [spsActivation],
                 did := [keepsConfigured "downlink assignment" "PCell", initialisesConfigured configuredAssignment "PCell"] }
  broken := { m := {}, act := dlAssignment csRnti "PCell" "PCell HARQ 0" 0 [spsActivation], cause := dlAssignment csRnti "PCell" "PCell HARQ 0" 0 [spsActivation],
              did := [initialisesConfigured configuredAssignment "PCell"], omitted := [keepsConfigured "downlink assignment" "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spsActivated.watch : Watch spsActivated where read := readDl

/-- The entity reads what it needs with assignments for other RNTIs: BCCH with the SI-RNTI, MCCH with the MCCH-RNTI or the Multicast MCCH-RNTI, broadcast MTCH with a G-RNTI for broadcast MTCH. -/
def broadcastRead (x : Reaction .dlAssignment) : Bool :=
  (x.m.is (needs "BCCH") && x.rnti == siRnti) || (x.m.is (needs "MCCH") && (x.rnti == mcchRnti || x.rnti == multicastMcchRnti))
  || (x.m.is (needs "broadcast MTCH") && isGRnti x.rnti && !x.m.is (multicastMtch x.rnti))

/-- When the entity needs to read BCCH, it may, on a downlink assignment for the SI-RNTI, indicate an assignment and a redundancy version for the dedicated broadcast HARQ process to the HARQ entity; when it needs MCCH, on one for the MCCH-RNTI
or the Multicast MCCH-RNTI, an assignment and a redundancy version for the HARQ process it selects; when it needs broadcast MTCH, on one for a G-RNTI for broadcast MTCH, the assignment and its HARQ information for the HARQ process it selects. -/
abbrev broadcastReads : Rule (Reaction .dlAssignment) where
  sources := [⟨"38.321", "5.3.1"⟩]
  strength := .may
  actors := ["MAC entity"]
  applies x := broadcastRead x = true
  demands x := (if x.rnti == siRnti then x.does (delivers broadcastInfo x.cellOf broadcastProcess)
    else x.did.any fun a => a.verb == "delivers to the HARQ entity" && a.name == (if isGRnti x.rnti then dlInfo else broadcastInfo)) = true
  respected := { m := { facts := [needs "BCCH"] }, act := dlAssignment siRnti "PCell" "" (-1), cause := dlAssignment siRnti "PCell" "" (-1), did := [delivers broadcastInfo "PCell" broadcastProcess] }
  broken := { m := { facts := [needs "BCCH"] }, act := dlAssignment siRnti "PCell" "" (-1), cause := dlAssignment siRnti "PCell" "" (-1) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastReads.watch : Watch broadcastReads where read := readDl

/-! ### Configured downlink assignments -/

/-- The HARQ Process ID of a configured downlink assignment for a slot: ⌊CURRENT_slot × 10 / (numberOfSlotsPerFrame × periodicity)⌋ modulo nrofHARQ-Processes, plus harq-ProcID-Offset when it is configured, with CURRENT_slot = SFN × numberOfSlotsPerFrame + slot.
The periodicity, in ms, is configured as a fraction `[numerator, denominator]` (one number for a whole one). -/
def spsHarqId (m : Memory) (c config : String) (sfn slot : Int) : Option Int :=
  match m.knows "numberOfSlotsPerFrame" c, (m.config "periodicity" config).map (·.numbers), m.param "nrofHARQ-Processes" config with
  | some n, some (num :: rest), some h =>
    let den := rest.headD 1
    if n * num == 0 || h == 0 then none else some (((sfn * n + slot) * 10 * den / (n * num)) % h + (m.param "harq-ProcID-Offset" config).getD 0)
  | _, _, _ => none

namespace Reaction
/-- The HARQ process of a PDSCH duration of a configured downlink assignment: the identifier the entity set, else the one of the formula. -/
def spsProcess (x : Reaction .dlConfigured) : Option String :=
  let said := (x.did.find? fun a => a.verb == "sets" && a.name == harqProcessId).bind (·.num)
  (said <|> spsHarqId x.m x.act.value x.act.name ((x.act.at 0).getD 0) ((x.act.at 1).getD 0)).map (harqProcess x.act.value)
end Reaction

/-- For a PDSCH duration of an activated configured downlink assignment that does not overlap the PDSCH duration of an assignment received on the PDCCH for the cell, the physical layer is told to receive the TB as configured and to deliver it to the HARQ entity,
the NDI of the HARQ process of the duration is considered toggled, and the configured assignment is indicated with its stored HARQ information to the HARQ entity. When it overlaps, neither instruction nor indication is given. -/
abbrev configuredReception : Rule (Reaction .dlConfigured) where
  sources := [⟨"38.321", "5.3.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.spsProcess.isSome
  demands x := ∀ p ∈ x.spsProcess, x.exactly (instructs receiveConfigured x.act.value) (x.act.at 2 != some 1) = true ∧ x.exactly (delivers configuredDlInfo x.act.value p) (x.act.at 2 != some 1) = true
    ∧ (x.act.at 2 = some 1 ∨ x.fulfils (considers ndi toggled p) = true)
  respected := { m := {}, act := configuredDl "PCell" "SPS0" 10 3 false, cause := configuredDl "PCell" "SPS0" 10 3 false,
                 did := [sets harqProcessId 1 "PCell", instructs receiveConfigured "PCell", considers ndi toggled "PCell HARQ 1", delivers configuredDlInfo "PCell" "PCell HARQ 1"] }
  broken := { m := {}, act := configuredDl "PCell" "SPS0" 10 3 true, cause := configuredDl "PCell" "SPS0" 10 3 true,
              did := [sets harqProcessId 1 "PCell", instructs receiveConfigured "PCell", considers ndi toggled "PCell HARQ 1", delivers configuredDlInfo "PCell" "PCell HARQ 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def configuredReception.watch : Watch configuredReception where read := readDlConfigured

/-- The HARQ Process ID set for a PDSCH duration of a configured downlink assignment is ⌊CURRENT_slot × 10 / (numberOfSlotsPerFrame × periodicity)⌋ modulo nrofHARQ-Processes, plus harq-ProcID-Offset when configured, where CURRENT_slot = SFN × numberOfSlotsPerFrame + slot number in the frame. -/
abbrev spsProcessId : Rule (Reaction .dlConfigured) where
  sources := [⟨"38.321", "5.3.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (spsHarqId x.m x.act.value x.act.name ((x.act.at 0).getD 0) ((x.act.at 1).getD 0)).isSome ∧ (x.did.any fun a => a.verb == "sets" && a.name == harqProcessId) = true
  demands x := ∀ a ∈ x.did, a.verb = "sets" → a.name = harqProcessId → a.num = spsHarqId x.m x.act.value x.act.name ((x.act.at 0).getD 0) ((x.act.at 1).getD 0)
  respected := { m := { facts := [known "numberOfSlotsPerFrame" 20 "PCell", configured "periodicity" [10] "SPS0", configured "nrofHARQ-Processes" [4] "SPS0"] }, act := configuredDl "PCell" "SPS0" 10 3 false,
                 cause := configuredDl "PCell" "SPS0" 10 3 false, did := [sets harqProcessId 2 "PCell", instructs receiveConfigured "PCell", considers ndi toggled "PCell HARQ 2", delivers configuredDlInfo "PCell" "PCell HARQ 2"] }
  broken := { m := { facts := [known "numberOfSlotsPerFrame" 20 "PCell", configured "periodicity" [10] "SPS0", configured "nrofHARQ-Processes" [4] "SPS0"] }, act := configuredDl "PCell" "SPS0" 10 3 false,
              cause := configuredDl "PCell" "SPS0" 10 3 false, did := [sets harqProcessId 3 "PCell", instructs receiveConfigured "PCell", considers ndi toggled "PCell HARQ 3", delivers configuredDlInfo "PCell" "PCell HARQ 3"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def spsProcessId.watch : Watch spsProcessId where read := readDlConfigured

/-! ## The HARQ entity and the HARQ process (5.3.2) -/

def readTb := look (reacting .dlTb (causeIs "receives a transport block"))

namespace Reaction
def tbFlag (x : Reaction .dlTb) (f : String) : Bool := x.act.flagged 0 tbFlags f
/-- The HARQ process that receives the TB: that of the bundle under way for a transmission of the bundle, else the one the HARQ information indicates. -/
def tbTarget (x : Reaction .dlTb) : String :=
  if x.tbFlag inBundle then ((aboutsOf x.m "bundle under way on the HARQ process").head?).getD x.process else x.process
end Reaction

/-- A transport block received with its HARQ information is allocated to the HARQ process that the HARQ information indicates, the broadcast HARQ process for a broadcast assignment,
and, for a transmission of a bundle, to the HARQ process that the bundle uses. -/
abbrev tbAllocation : Rule (Reaction .dlTb) where
  sources := [⟨"38.321", "5.3.2.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.did.any fun a => a.verb == "allocates to the HARQ process") = true
  demands x := ∀ a ∈ x.did, a.verb = "allocates to the HARQ process" → a.about = x.tbTarget
  respected := { m := {}, act := receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded], cause := receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded],
                 did := [allocates "PCell HARQ 0", considers transmission newTx "PCell HARQ 0", attemptsDecode "PCell HARQ 0", indicates demuxEntity decodedPdu "PCell HARQ 0"] }
  broken := { m := {}, act := receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded], cause := receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded],
              did := [allocates "PCell HARQ 1", considers transmission newTx "PCell HARQ 0", attemptsDecode "PCell HARQ 0", indicates demuxEntity decodedPdu "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tbAllocation.watch : Watch tbAllocation where read := readTb

/-- A transmission is new when its NDI is toggled, when it is the first of the TB by the schedule for the broadcast process, for the MCCH-RNTI of MBS broadcast, for the Multicast MCCH-RNTI in RRC_INACTIVE or for a G-RNTI of MBS broadcast,
or when it is the very first one of the TB. -/
def Reaction.tbNew (x : Reaction .dlTb) : Bool :=
  let sched := x.tbFlag firstBySchedule; let v := x.rnti
  x.tbFlag ndiToggled || (sched && (x.process == broadcastProcess || v == mcchRnti || (v == multicastMcchRnti && x.m.is rrcInactive) || (isGRnti v && !x.m.is (multicastMtch v)))) || x.tbFlag firstOfTb

/-- The HARQ process considers a transmission new when its NDI is toggled compared to the previous one of the TB, when it is the first of the TB by the system information schedule for the broadcast process, by the broadcast MCCH schedule for the MCCH-RNTI,
by the multicast MCCH schedule for the Multicast MCCH-RNTI in RRC_INACTIVE, or by the MTCH schedule or the DCI for a G-RNTI of MBS broadcast, or when it is the very first transmission of the TB; otherwise it considers it a retransmission. -/
abbrev tbNewOrRetx : Rule (Reaction .dlTb) where
  sources := [⟨"38.321", "5.3.2.2"⟩]
  strength := .must
  actors := ["HARQ process", "MAC entity"]
  applies x := x.says [considers transmission newTx x.process, considers transmission retx x.process] = true
  demands x := x.exactly (considers transmission newTx x.process) x.tbNew = true ∧ x.exactly (considers transmission retx x.process) (!x.tbNew) = true
  respected := { m := {}, act := receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded], cause := receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded],
                 did := [allocates "PCell HARQ 0", considers transmission newTx "PCell HARQ 0", attemptsDecode "PCell HARQ 0", indicates demuxEntity decodedPdu "PCell HARQ 0"] }
  broken := { m := {}, act := receivesTb "PCell" "PCell HARQ 0" cRnti [decoded], cause := receivesTb "PCell" "PCell HARQ 0" cRnti [decoded],
              did := [allocates "PCell HARQ 0", considers transmission newTx "PCell HARQ 0", attemptsDecode "PCell HARQ 0", indicates demuxEntity decodedPdu "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tbNewOrRetx.watch : Watch tbNewOrRetx where read := readTb

/-- For a new transmission the entity attempts to decode the data; for a retransmission of a TB not yet decoded, it tells the physical layer to combine the data with the soft buffer of the TB and to decode the combination, and it gives this instruction in no other case. -/
abbrev tbDecoding : Rule (Reaction .dlTb) where
  sources := [⟨"38.321", "5.3.2.2"⟩]
  strength := .must
  actors := ["HARQ process", "MAC entity"]
  applies x := x.process ≠ ""
  demands x := (!x.tbNew || x.fulfils (attemptsDecode x.process)) = true ∧ x.exactly (instructs combine x.process) (!x.tbNew && !x.tbFlag decodedBefore) = true
  respected := { m := {}, act := receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded], cause := receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded],
                 did := [allocates "PCell HARQ 0", considers transmission newTx "PCell HARQ 0", attemptsDecode "PCell HARQ 0", indicates demuxEntity decodedPdu "PCell HARQ 0"] }
  broken := { m := {}, act := receivesTb "PCell" "PCell HARQ 0" cRnti [decoded], cause := receivesTb "PCell" "PCell HARQ 0" cRnti [decoded],
              did := [allocates "PCell HARQ 0", considers transmission retx "PCell HARQ 0", indicates demuxEntity decodedPdu "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tbDecoding.watch : Watch tbDecoding where read := readTb

/-- When the data of the TB is decoded, now or before: the broadcast process delivers the MAC PDU to upper layers, another process delivers it to the disassembly and demultiplexing entity at the first successful decoding only.
When it is not decoded, the physical layer is told to replace the soft buffer of the TB with the data the entity attempted to decode. -/
abbrev tbDelivery : Rule (Reaction .dlTb) where
  sources := [⟨"38.321", "5.3.2.2"⟩]
  strength := .must
  actors := ["HARQ process", "MAC entity"]
  applies x := x.process ≠ ""
  demands x :=
    let ok := x.tbFlag decoded || x.tbFlag decodedBefore; let bc := x.process == broadcastProcess
    x.exactly (indicates upper decodedPdu x.process) (ok && bc) = true ∧ x.exactly (indicates demuxEntity decodedPdu x.process) (ok && !bc && x.tbFlag decoded && !x.tbFlag decodedBefore) = true
    ∧ x.exactly (instructs replaceSoft x.process) (!ok) = true
  respected := { m := {}, act := receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded], cause := receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded],
                 did := [allocates "PCell HARQ 0", considers transmission newTx "PCell HARQ 0", attemptsDecode "PCell HARQ 0", indicates demuxEntity decodedPdu "PCell HARQ 0"] }
  broken := { m := {}, act := receivesTb "PCell" "PCell HARQ 0" cRnti [decoded, decodedBefore], cause := receivesTb "PCell" "PCell HARQ 0" cRnti [decoded, decodedBefore],
              did := [allocates "PCell HARQ 0", considers transmission retx "PCell HARQ 0", indicates demuxEntity decodedPdu "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tbDelivery.watch : Watch tbDelivery where read := readTb

/-- Whether the physical layer is told to generate acknowledgements of the TB. -/
def Reaction.tbAck (x : Reaction .dlTb) : Bool :=
  let v := x.rnti; let m := x.m
  let multicast := (isGRnti v && m.is (multicastMtch v)) || isGCsRnti v || v == configuredMulticast
  let fc := ((m.get "is" "cell of the HARQ feedback").map (·.value)).getD ""; let tags := m.tagsOf fc
  let noTiming := (tags.length != 2 && !m.runs timeAlignmentTimer (tags.headD "") && (!m.has cgSdtTimer || !m.runs cgSdtTimer (tags.headD "")))
    || (tags.length == 2 && !m.runs timeAlignmentTimer (((m.get "is" "TAG of the TCI states of the HARQ feedback").map (·.value)).getD ""))
  let never := (v == tcRnti && m.considered contentionResolution != some successful) || (v == msgbRnti && m.considered raProcedure != some successfully) || x.process == broadcastProcess
    || v == mcchRnti || (isGRnti v && !m.is (multicastMtch v)) || v == multicastMcchRnti || (multicast && m.is (feedbackDisabledFor v))
    || (multicast && m.is (nackOnlyFor v) && (x.tbFlag decoded || x.tbFlag decodedBefore) && !x.tbFlag firstAfterInit) || noTiming
  if never then false
  else if m.is (processFeedbackDisabled x.process) && !multicast then m.param "harq-FeedbackEnablingforSPSactive" == some 1 && x.tbFlag firstAfterActivation
  else true

/-- The physical layer is told to generate acknowledgements of the data of the TB, except: for the TEMPORARY_C-RNTI before contention resolution succeeds; for the MSGB-RNTI before the Random Access procedure is successfully completed; for the broadcast process;
for the MCCH-RNTI, a G-RNTI of MBS broadcast, the Multicast MCCH-RNTI; for a G-RNTI, G-CS-RNTI or configured assignment of MBS multicast whose HARQ feedback is disabled, or that uses NACK only feedback when the TB is decoded and it is not the first PDSCH after the assignment was (re-)initialised;
when the timeAlignmentTimer of the TAG of the cell of the feedback is stopped or expired, that cell has one TAG and cg-SDT-TimeAlignmentTimer, if configured, does not run; when that cell has two TAGs and the timer of the TAG of the TCI states of the feedback is stopped or expired.
Otherwise, for a process configured with disabled HARQ feedback outside MBS multicast, only with harq-FeedbackEnablingforSPSactive true for the first transmission on a configured assignment after its activation. -/
abbrev tbAcknowledgement : Rule (Reaction .dlTb) where
  sources := [⟨"38.321", "5.3.2.2"⟩]
  strength := .must
  actors := ["HARQ process", "MAC entity"]
  applies x := x.process ≠ ""
  demands x := x.exactly (instructs acknowledgement x.process) x.tbAck = true
  respected := { m := { facts := [feedbackCell "PCell", inTag "PCell" "TAG0"], timers := [(timeAlignmentTimer, "TAG0")] }, act := receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded],
                 cause := receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded],
                 did := [allocates "PCell HARQ 0", considers transmission newTx "PCell HARQ 0", attemptsDecode "PCell HARQ 0", indicates demuxEntity decodedPdu "PCell HARQ 0", instructs acknowledgement "PCell HARQ 0"] }
  broken := { m := { facts := [feedbackCell "PCell", inTag "PCell" "TAG0"] }, act := receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded], cause := receivesTb "PCell" "PCell HARQ 0" cRnti [ndiToggled, decoded],
              did := [allocates "PCell HARQ 0", considers transmission newTx "PCell HARQ 0", attemptsDecode "PCell HARQ 0", indicates demuxEntity decodedPdu "PCell HARQ 0", instructs acknowledgement "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tbAcknowledgement.watch : Watch tbAcknowledgement where read := readTb

/-! ## Disassembly and demultiplexing (5.3.3) -/

def readDemux := look (reacting .demux (causeIs "receives a MAC PDU to demultiplex"))

/-- A MAC PDU is disassembled and demultiplexed as clauses 6.1.2 and 6.1.5a define it. -/
abbrev demultiplexing : Rule (Reaction .demux) where
  sources := [⟨"38.321", "5.3.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.verb = "receives a MAC PDU to demultiplex"
  demands x := x.meets [performs "6.1.2", performs "6.1.5a"] = true
  respected := { m := {}, act := demuxPdu cRnti [4], cause := demuxPdu cRnti [4], did := [performs "6.1.2", performs "6.1.5a"] }
  broken := { m := {}, act := demuxPdu cRnti [4], cause := demuxPdu cRnti [4], omitted := [performs "6.1.2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def demultiplexing.watch : Watch demultiplexing where read := readDemux

/-- In a MAC PDU received for a G-RNTI or a G-CS-RNTI, or on a configured downlink assignment of MBS multicast, a subPDU whose LCID or eLCID is not configured is discarded, and its MAC SDU is not given to upper layers. -/
abbrev unconfiguredLcid : Rule (Reaction .demux) where
  sources := [⟨"38.321", "5.3.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (isGRnti x.act.name || isGCsRnti x.act.name || x.act.name == configuredMulticast) = true ∧ (x.act.numbers.any fun n => !x.m.has "LCID" (toString n)) = true
  demands x := ∀ n ∈ x.act.numbers, x.m.has "LCID" (toString n) = false → x.fulfils (discardsSubPdu n) = true ∧ x.does (indicates upper macSdu "" [n]) = false
  respected := { m := { facts := [lcidConfigured 4] }, act := demuxPdu (gRnti "1") [4, 9], cause := demuxPdu (gRnti "1") [4, 9], did := [performs "6.1.2", performs "6.1.5a", discardsSubPdu 9, indicates upper macSdu "" [4]] }
  broken := { m := { facts := [lcidConfigured 4] }, act := demuxPdu (gRnti "1") [4, 9], cause := demuxPdu (gRnti "1") [4, 9], did := [performs "6.1.2", performs "6.1.5a", indicates upper macSdu "" [4], indicates upper macSdu "" [9]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unconfiguredLcid.watch : Watch unconfiguredLcid where read := readDemux

/-! ## PCH and BCH (5.5, 5.6) -/

def readPch := look (reacting .pch (causeIs "receives a PCH assignment"))
def readBch := look (reacting .bch (causeIs "receives the BCH"))

/-- When the entity needs to receive PCH and a PCH assignment comes on the PDCCH for the P-RNTI, it attempts to decode the TB on the PCH as the PDCCH indicates, and gives the decoded MAC PDU to upper layers exactly when the TB was decoded. -/
abbrev pchReception : Rule (Reaction .pch) where
  sources := [⟨"38.321", "5.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (needs "PCH") = true
  demands x := x.fulfils (attemptsDecode "PCH") = true ∧ x.exactly (indicates upper decodedPdu "PCH") (x.act.at 0 == some 1) = true
  respected := { m := { facts := [needs "PCH"] }, act := pchAssignment true, cause := pchAssignment true, did := [attemptsDecode "PCH", indicates upper decodedPdu "PCH"] }
  broken := { m := { facts := [needs "PCH"] }, act := pchAssignment false, cause := pchAssignment false, did := [attemptsDecode "PCH", indicates upper decodedPdu "PCH"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pchReception.watch : Watch pchReception where read := readPch

/-- When the entity needs to receive BCH, it receives the BCH and attempts to decode it, and gives the decoded MAC PDU to upper layers exactly when a TB on the BCH was decoded. -/
abbrev bchReception : Rule (Reaction .bch) where
  sources := [⟨"38.321", "5.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (needs "BCH") = true
  demands x := x.fulfils (attemptsDecode "BCH") = true ∧ x.exactly (indicates upper decodedPdu "BCH") (x.act.at 0 == some 1) = true
  respected := { m := { facts := [needs "BCH"] }, act := bchReceived true, cause := bchReceived true, did := [attemptsDecode "BCH", indicates upper decodedPdu "BCH"] }
  broken := { m := { facts := [needs "BCH"] }, act := bchReceived true, cause := bchReceived true, did := [attemptsDecode "BCH"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bchReception.watch : Watch bchReception where read := readBch

end FiveG.Mac
