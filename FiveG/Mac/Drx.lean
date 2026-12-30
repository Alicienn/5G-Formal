import FiveG.Mac.Control

/-! Discontinuous reception of a MAC entity (38.321 5.7): the Active Time, the timers of the DRX groups and of the HARQ processes, the DRX cycles, and what is not transmitted outside Active Time.

## How a course says it

* **Configuration.** `configured drxLongParam [cycle, offset]` in ms, or `configured drxNonIntegerLongParam [numerator, denominator, offset]` for a cycle that is not a whole number of ms; one of them says that DRX is configured. `configured drxShortParam [cycle]`, `configured drxNonIntegerShortParam [numerator, denominator]`.
  drx-HARQ-RTT-TimerDL, drx-HARQ-RTT-TimerUL and the UE-gNB RTT are in one same unit, whichever it is. `configured lpwusTimer [] group` for a DRX group.
* **DRX groups.** `inDrxGroup cell group`. Without any, all the Serving Cells are in `drxOnlyGroup`.
* **Timers** of a DRX group are about the group, those of a HARQ process about the process (`harqProcess "PCell" 0`, `drxSlProcess "PCell" 0`). `starts timer about when` says from when the timer runs: `drxAfterFeedback`, `drxAfterExpiry`... A start without `when` leaves the moment unknown.
* **What the text evaluates ahead of time**, 4 ms before a symbol, is a fact: `drxDueActive`, `drxDueOnDuration`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Names -/

def drxOnDurationTimer := "drx-onDurationTimer"
def drxInactivityTimer := "drx-InactivityTimer"
def lpwusTimer := "lpwus-PDCCH-MonitoringTimer"
def drxShortCycleTimer := "drx-ShortCycleTimer"
def drxRetxDl := "drx-RetransmissionTimerDL"
def drxRetxUl := "drx-RetransmissionTimerUL"
def drxRetxSl := "drx-RetransmissionTimerSL"
def drxRetxPtm := "drx-RetransmissionTimerDL-PTM"
def drxRttDl := "drx-HARQ-RTT-TimerDL"
def drxRttUl := "drx-HARQ-RTT-TimerUL"
def drxRttSl := "drx-HARQ-RTT-TimerSL"
def drxRttPtm := "drx-HARQ-RTT-TimerDL-PTM"
/-- The timers for a non-terrestrial network, longer by the round trip between UE and gNB. `sets drxRttDlNtn length process` gives one its length. -/
def drxRttDlNtn := "HARQ-RTT-TimerDL-NTN"
def drxRttUlNtn := "HARQ-RTT-TimerUL-NTN"
def drxRttPtmNtn := "HARQ-RTT-TimerDL-PTM-NTN"

def drxLongParam := "drx-LongCycleStartOffset"
def drxNonIntegerLongParam := "drx-NonIntegerLongCycleStartOffset"
def drxShortParam := "drx-ShortCycle"
def drxNonIntegerShortParam := "drx-NonIntegerShortCycle"
def drxLastTransmission := "drx-LastTransmissionUL"
def drxFeedbackParam := "downlinkHARQ-FeedbackDisabled"
def drxHarqModeParam := "uplinkHARQ-Mode"
def drxNoCgMonitoring := "disableCG-RetransmissionMonitoring"
def drxPsWakeup := "ps-Wakeup"
def drxPsL1 := "ps-TransmitPeriodicL1-RSRP"
def drxPsOther := "ps-TransmitOtherPeriodicCSI"
def drxLpwusL1 := "lpwus-TransmitPeriodicL1-RSRP"
def drxLpwusOther := "lpwus-TransmitOtherPeriodicCSI"
def drxCsiMask := "csi-Mask"
def drxAllowMulticast := "allowCSI-SRS-Tx-MulticastDRX-Active"
def drxCfrMulticast := "cfr-ConfigMulticast"
/-- The latest available round trip time between UE and gNB: `known drxRtt n`. -/
def drxRtt := "UE-gNB RTT"
def drxSfnCounter := "DRX_SFN_COUNTER"

/-- From when a timer runs: the first symbol after the end of what is named, or another moment. -/
def drxAfterFeedback := "after the transmission carrying the DL HARQ feedback"
def drxAfterPdsch := "after the last PDSCH of the bundle"
/-- After the last transmission occasion of the bundle, whether it is used for a transmission or not. -/
def drxAfterLast := "after the last PUSCH occasion of the bundle"
def drxAfterFirst := "after the first PUSCH transmission of the bundle"
def drxAfterPucch := "after the PUCCH transmission carrying the SL HARQ feedback"
def drxAfterPucchResource := "after the PUCCH resource left without transmission"
def drxAfterPssch := "after the PSSCH transmission"
def drxAfterPdcch := "after the PDCCH reception"
def drxAfterExpiry := "after the expiry"
def drxAfterCommand := "after the reception of the DRX Command"
def drxAfterSlotOffset := "after the slot offset from the beginning of the subframe"
def drxAtLpwusSlot := "at the beginning of the slot given for the LP-WUS indication"

/-! ## Facts -/

def inDrxGroup (c g : String) : Act := fact "in the DRX group" g c
def drxOnlyGroup := "the DRX group"
def drxSlProcess (c : String) (id : Int) : String := c ++ " SL HARQ " ++ toString id
/-- An SR was sent on PUCCH and is pending. `drxSrRtt`: the UE-gNB RTT has passed since the SR transmission made with SR_COUNTER at 0 for every SR configuration with pending SRs; it counts on a non-terrestrial network only. -/
def drxSrSent := fact "waiting after a Scheduling Request sent on PUCCH"
def drxSrRtt := fact "past the UE-gNB RTT after the Scheduling Request"
/-- A Random Access Response came for a preamble that the entity did not select among the contention-based ones, and no PDCCH for its C-RNTI indicated a new transmission since. -/
def drxAfterRar := fact "waiting for the first new transmission after a contention-free Random Access Response"
/-- The indication of a mode-A UE-initiated CSI report was sent on PUCCH; its PDCCH did not come yet, nor the next PUCCH occasion for the same report. -/
def drxModeAWaiting := fact "waiting for the PDCCH of a mode-A CSI report"
/-- The HARQ process is configured as HARQModeA. -/
def drxModeA (p : String) : Act := fact "configured as HARQModeA" "" p
/-- The data of the HARQ process was successfully decoded. -/
def drxDecoded (p : String) : Act := fact "holding successfully decoded data in the HARQ process" "" p
/-- The PDCCH received last makes the UE report the HARQ feedback of this process, besides the one that it names: in a one-shot feedback, in a retransmission of feedback, or for several transport blocks. -/
def drxReported (p : String) : Act := fact "reporting the HARQ feedback of the process" "" p
/-- A HARQ NACK of the sidelink process was generated, transmitted on PUCCH or not; a PUCCH resource is configured for its sidelink grant. -/
def drxSlNack (p : String) : Act := fact "with a HARQ NACK for the sidelink process" "" p
def drxSlPucch (p : String) : Act := fact "with a PUCCH resource for the sidelink grant" "" p
/-- DCP monitoring is configured for the active DL BWP; LP-WUS monitoring is configured. -/
def drxDcp := fact "monitoring DCP on the active DL BWP"
def drxLpwus := fact "configured with LP-WUS monitoring"
/-- What lower layers said of the DCP indication of the current DRX cycle: to start drx-onDurationTimer, or not to. Without it, no indication came. -/
def drxDcpSays (start : Bool) : Act := fact "informed by DCP for the current DRX cycle" (if start then "start" else "do not start")
/-- All DCP occasions of the current DRX cycle fell within Active Time as evaluated until 4 ms before the last one starts, a measurement gap, a MUSIM gap, or the monitoring of recoverySearchSpaceId for the C-RNTI while ra-ResponseWindow runs. -/
def drxDcpMissed := fact "kept from all DCP occasions of the current DRX cycle"
/-- LP-WUS for the current DRX cycle: its indication came; other activities (Active Time of a DRX group, gaps, the monitoring of recoverySearchSpaceId, a BWP switch...) kept the UE from all its monitoring occasions. -/
def drxLpwusCame := fact "woken by LP-WUS for the current DRX cycle"
def drxLpwusMissed := fact "kept from all LP-WUS occasions of the current DRX cycle"

/-- For the symbol that comes, the group would be in Active Time, on what was received and sent until 4 ms before it (for LP-WUS, until the configured offset). -/
def drxDueActive (g : String) : Act := fact "due to be in Active Time" "" g
/-- The same for drx-onDurationTimer of the group: it would be running. -/
def drxDueOnDuration (g : String) : Act := fact "due to have drx-onDurationTimer running" "" g
/-- The symbol falls where drx-onDurationTimer of the group would last, but the timer was not started for the current DRX cycle. -/
def drxOnDurationSkipped (g : String) : Act := fact "in an on-duration whose timer was not started" "" g
/-- A multicast DRX corresponding to the group would be in Active Time (4 ms before); its drx-onDurationTimerPTM would be running; a multicast session of the group has no multicast DRX. -/
def drxMulticastDue (g : String) : Act := fact "due to be in Active Time of a multicast DRX" "" g
def drxMulticastOnDue (g : String) : Act := fact "due to have drx-onDurationTimerPTM running" "" g
def drxMulticastFree (g : String) : Act := fact "with a multicast session without multicast DRX" "" g
/-- The CSI to report on PUCCH on this cell is multiplexed with other UCI that overlaps it. -/
def drxCsiMultiplexed (c : String) : Act := fact "multiplexing the CSI of PUCCH with other UCI" "" c

/-! ## Causes and deeds -/

/-- A PDCCH occasion comes on the cell where 38.213 has the UE monitor the PDCCH for this RNTI, and where nothing else, such as a measurement gap, keeps it from doing so. `complete`: the occasion does not begin before the Active Time or end after it.
`elsewhere`: another clause than those of DRX asks to monitor it. -/
def drxPdcchOccasion (rnti c : String) (complete : Bool := true) (elsewhere : Bool := false) : Act :=
  { verb := "reaches a PDCCH occasion", name := rnti, about := c, numbers := [if complete then 1 else 0, if elsewhere then 1 else 0] }
/-- It monitors the PDCCH for this RNTI: `monitors (drxPdcchFor rnti) cell`. -/
def drxPdcchFor (rnti : String) : String := "PDCCH for " ++ rnti

/-- What a PDCCH indicates. `newTx`: a new transmission; the activation of an SPS, of a configured grant Type 2 or of such a sidelink grant is one. `drxOneShot`, `drxFeedbackRetx`: HARQ feedback asked by one-shot or by retransmission (38.213 9.1.4, 9.1.5). `drxBadK1`: a PDSCH-to-HARQ_feedback timing with an inapplicable k1.
`drxPucchUnused`: the PUCCH for the sidelink feedback is not transmitted. -/
def drxDl := "DL transmission"
def drxUl := "UL transmission"
def drxSl := "SL transmission"
def drxOneShot := "one-shot HARQ feedback"
def drxFeedbackRetx := "retransmission of HARQ feedback"
def drxBadK1 := "inapplicable k1"
def drxPucchUnused := "PUCCH not transmitted"
def drxFlags : List String := [drxDl, drxUl, drxSl, newTx, drxOneShot, drxFeedbackRetx, drxBadK1, drxPucchUnused]
/-- A PDCCH is received for this RNTI, for a transmission on this Serving Cell and this HARQ process. -/
def drxPdcch (rnti c p : String) (fl : List String) : Act := { verb := "receives a PDCCH that indicates", name := rnti, value := c, about := p, numbers := flags drxFlags fl }
/-- A MAC PDU is transmitted in a configured sidelink grant. -/
def drxSlSent (p : String) (fl : List String := []) : Act := { verb := "transmits in a configured sidelink grant", about := p, numbers := flags drxFlags fl }
/-- A subframe begins, with this SFN and subframe number of the SpCell. -/
def drxSubframe (sfn sub : Int) : Act := reaches "subframe" "" [sfn, sub]
/-- The SFN changes to 0: the first symbol of the slot. -/
def drxSfnWrap : Act := reaches "SFN 0"
/-- RRC configures or reconfigures DRX: with drx-TimeReferenceSFN or not, received at this SFN. -/
def drxReconfigured (timeReference : Bool) (sfn : Int) : Act := { verb := "is configured or reconfigured with DRX", numbers := [if timeReference then 1 else 0, sfn] }
/-- A DRX Command or Long DRX Command MAC CE, `receivesCe drxCommandCe [] via`: `via` is the RNTI of the PDCCH that indicated it, or `configuredUnicast`; for a configured downlink multicast assignment, its G-CS-RNTI. -/
def drxCommandCe := "DRX Command"
def longDrxCommandCe := "Long DRX Command"
def drxLpwusIndication := "LP-WUS indication"
/-- It uses this DRX cycle, `drxShort` or `drxLong`, for the DRX group. -/
def drxCycle := "DRX cycle"
def drxShort := "Short DRX cycle"
def drxLong := "Long DRX cycle"
def usesDrxCycle (g cycle : String) : Act := { verb := "sets", name := drxCycle, value := cycle, about := g }

/-- What the entity may transmit in a symbol, as `transmits kind cell`. The reports of `drxModeBIndication` and `drxModeBReport` belong to a mode-B UE-initiated CSI report. -/
def drxPeriodicSrs := "periodic SRS"
def drxSpSrs := "semi-persistent SRS"
def drxSpCsiPusch := "semi-persistent CSI on PUSCH"
def drxSpCsiPucch := "semi-persistent CSI on PUCCH"
def drxL1Csi := "periodic CSI that is L1-RSRP on PUCCH"
def drxOtherCsi := "periodic CSI that is not L1-RSRP on PUCCH"
def drxModeBIndication := "UE Initiated Report Indication for mode-B on PUCCH"
def drxModeBReport := "mode-B UE-initiated CSI report on PUSCH"
def drxFeedbackTx := "HARQ feedback"
def drxAperiodicCsi := "aperiodic CSI on PUSCH"
def drxModeAIndication := "mode-A UE-initiated CSI reporting on PUCCH"
def drxModeAReport := "mode-A UE-initiated CSI reporting on PUSCH"
def drxAperiodicSrs := "aperiodic SRS"
def drxHeldBack : List String := [drxPeriodicSrs, drxSpSrs, drxSpCsiPusch, drxSpCsiPucch, drxL1Csi, drxOtherCsi, drxModeBIndication, drxModeBReport]
def drxNeverHeld : List String := [drxFeedbackTx, drxAperiodicCsi, drxModeAIndication, drxModeAReport, drxAperiodicSrs]
/-- A transmission of this kind is expected on the cell now. -/
def drxExpected (what c : String) : Act := { verb := "reaches", name := "an expected uplink transmission", value := what, about := c }

/-! ## What is known -/

def drxOn (m : Memory) : Bool := m.has drxLongParam || m.has drxNonIntegerLongParam
def drxHasShort (m : Memory) : Bool := m.has drxShortParam || m.has drxNonIntegerShortParam
def drxGroupsOf (m : Memory) : List String := match ((m.facts.filter fun f => f.verb == "is" && f.name == "in the DRX group").map (·.value)).eraseDups with
  | [] => [drxOnlyGroup]
  | l => l
def drxGroupOf (m : Memory) (c : String) : String := ((m.get "is" "in the DRX group" c).map (·.value)).getD drxOnlyGroup
def drxCells (m : Memory) : List String := (m.facts.filter fun f => f.verb == "is" && f.name == "a cell").map (·.about)
/-- The process, for the uplink or downlink or for the sidelink, belongs to this cell. -/
def drxProcessOn (c p : String) : Bool := p.startsWith (c ++ " HARQ ") || p.startsWith (c ++ " SL HARQ ")
def drxCellOf (m : Memory) (p : String) : String := ((drxCells m).find? fun c => drxProcessOn c p).getD ""
/-- The Active Time of the DRX group of this cell, for this cell. -/
def drxActive (m : Memory) (c : String) : Bool :=
  let g := drxGroupOf m c
  [drxOnDurationTimer, drxInactivityTimer, lpwusTimer].any (m.runs · g)
    || (m.timers.any fun (t, p) => (t == drxRetxDl || t == drxRetxUl || t == drxRetxSl) && drxGroupOf m (drxCellOf m p) == g)
    || (m.timers.any fun (t, _) => t == contentionResolutionTimer || t == msgBResponseWindow)
    || (m.is drxSrSent && (!m.is (nonTerrestrial c) || m.is drxSrRtt))
    || m.is drxAfterRar || m.is rachLessLtmOngoing || (m.is rachLessHoOngoing && !m.is (nonTerrestrial c)) || m.is drxModeAWaiting

/-- `a`, as it was said, may be the deed `p`: what `a` leaves unsaid is unknown. -/
def drxFits (p a : Act) : Bool := p.verb == a.verb && p.name == a.name && p.about == a.about && (a.value == "" || p.value == "" || a.value == p.value) && (a.numbers == [] || p.numbers == [] || a.numbers == p.numbers)
/-- Of the deeds that `ruled` names by verb and name, the entity did all of `need`, as far as the course says, and none but those and `free`. -/
def Answer.keepsTo {k : String} (x : Answer k) (ruled : List (String × String)) (need : List Act) (free : List Act := []) : Bool :=
  (need.all fun p => !x.omitted.any fun a => a.verb == p.verb && a.name == p.name && a.about == p.about)
    && x.did.all fun a => !ruled.contains (a.verb, a.name) || (need ++ free).any fun p => drxFits p a
/-- The course says something of these deeds. -/
def Answer.touches {k : String} (x : Answer k) (ruled : List (String × String)) : Bool := (x.did ++ x.omitted).any fun a => ruled.contains (a.verb, a.name)
/-- Stops of a timer that runs. -/
def drxStop (m : Memory) (t about : String) : List Act := if m.runs t about then [stops t about] else []

def drxSum (a b : Option Int) : List Int := match a, b with
  | some x, some y => [x + y]
  | _, _ => []
/-- The round trip timer of a process: on a non-terrestrial network the longer one, given its length first; else the usual one. -/
def drxRoundTrip (m : Memory) (ntn : Bool) (long usual : String) (length : Option Int) (p how : String) : List Act :=
  if ntn then [{ verb := "sets", name := long, about := p, numbers := drxSum length (m.knows drxRtt) }, starts long p how] else [starts usual p how]
def drxDlTimers : List (String × String) := [("sets", drxRttDlNtn), ("starts", drxRttDlNtn), ("starts", drxRttDl), ("starts", drxRetxDl), ("stops", drxRetxDl), ("stops", drxRetxPtm)]
def drxUlTimers : List (String × String) := [("sets", drxRttUlNtn), ("starts", drxRttUlNtn), ("starts", drxRttUl), ("starts", drxRetxUl), ("stops", drxRetxUl)]
def drxSlTimers : List (String × String) := [("starts", drxRttSl), ("starts", drxRetxSl), ("stops", drxRetxSl)]

/-! ## Monitoring the PDCCH -/

def drxOccFlag {k : String} (x : Answer k) (i : Nat) : Bool := x.act.at i == some 1
def isGroupRnti (r : String) : Bool := isGRnti r || isGCsRnti r
/-- The RNTIs whose monitoring DRX controls. -/
def drxRntis : List String := [cRnti, "CI-RNTI", csRnti, "INT-RNTI", "SFI-RNTI", "SP-CSI-RNTI", "TPC-PUCCH-RNTI", "TPC-PUSCH-RNTI", "TPC-SRS-RNTI", "AI-RNTI", "SL-RNTI", "SL-CS-RNTI", "SL-PRS-RNTI", "SL-PRS-CS-RNTI",
  "SL Semi-Persistent Scheduling V-RNTI", "cellDTRX-RNTI", "adapt-SSB-PeriodicityIndication-RNTI"]
/-- The entity is held to monitor: DRX is not configured or the UE is not in RRC_CONNECTED, or the group of the cell is in Active Time, or another clause asks it. -/
def drxMustMonitor {k : String} (x : Answer k) : Bool := !drxOn x.m || x.m.is rrcInactive || drxActive x.m x.act.about || drxOccFlag x 1

/-- For the RNTIs under its control, the entity monitors the PDCCH when DRX is not configured or the UE is not in RRC_CONNECTED; with DRX, when the DRX group of the Serving Cell is in Active Time, and whenever another clause asks for it. A PDCCH occasion that is not complete is left out.
Active Time: drx-onDurationTimer, drx-InactivityTimer or lpwus-PDCCH-MonitoringTimer of the group runs, a retransmission timer (DL, UL, SL) runs on a cell of the group, ra-ContentionResolutionTimer or msgB-ResponseWindow runs, an SR sent on PUCCH is pending (on a non-terrestrial network, once the UE-gNB RTT has passed),
the first new transmission after a Random Access Response for a contention-free preamble is awaited, a RACH-less LTM cell switch is ongoing, or a RACH-less handover in a terrestrial network, or the PDCCH of a mode-A UE-initiated CSI report is awaited. -/
abbrev drxMonitoring : Rule (Answer "drxMonitoring") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxRntis.contains x.act.name = true ∧ drxOccFlag x 0 = true ∧ drxMustMonitor x = true
  demands x := x.does (monitors (drxPdcchFor x.act.name) x.act.about) = true
  respected := answer _ (drxPdcchOccasion cRnti "PCell") [monitors (drxPdcchFor cRnti) "PCell"] { facts := [configured drxLongParam [40, 0]], timers := [(drxOnDurationTimer, drxOnlyGroup)] }
  broken := answer _ (drxPdcchOccasion cRnti "PCell") [] { facts := [configured drxLongParam [40, 0]], timers := [(drxOnDurationTimer, drxOnlyGroup)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxMonitoring.watch : Watch drxMonitoring where read := look (answering _ (causeIs "reaches a PDCCH occasion"))

/-- With DRX configured in RRC_CONNECTED, the entity may leave the PDCCH unmonitored for the RNTIs under the control of DRX, when the DRX group of the Serving Cell is not in Active Time, or when the PDCCH occasion is not complete, unless another clause asks to monitor it. -/
abbrev drxSleep : Rule (Answer "drxSleep") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .may
  actors := ["MAC entity"]
  applies x := drxRntis.contains x.act.name = true ∧ drxOn x.m = true ∧ x.m.is rrcInactive = false ∧ drxOccFlag x 1 = false ∧ (drxActive x.m x.act.about = false ∨ drxOccFlag x 0 = false)
  demands x := x.does (monitors (drxPdcchFor x.act.name) x.act.about) = false
  respected := answer _ (drxPdcchOccasion cRnti "PCell") [] { facts := [configured drxLongParam [40, 0]] }
  broken := answer _ (drxPdcchOccasion cRnti "PCell") [monitors (drxPdcchFor cRnti) "PCell"] { facts := [configured drxLongParam [40, 0]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxSleep.watch : Watch drxSleep where read := look (answering _ (causeIs "reaches a PDCCH occasion"))

/-! ## Timers of the HARQ processes -/

/-- With multicast DRX configured for a G-RNTI or G-CS-RNTI but no DRX, a MAC PDU received in a configured downlink assignment for unicast, or a PDCCH that indicates a DL unicast transmission, stops drx-RetransmissionTimerDL-PTM of the HARQ process. Another PDCCH does not. -/
abbrev drxUnicastWithoutDrx : Rule (Answer "drxUnicastWithoutDrx") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = false ∧ (x.act.verb = "receives a PDCCH that indicates" ∧ isGroupRnti x.act.name = false ∨ x.act.verb = "receives a transport block" ∧ x.act.name = configuredUnicast) ∧ x.touches [("stops", drxRetxPtm)] = true
  demands x := x.keepsTo [("stops", drxRetxPtm)] (if x.act.verb == "receives a transport block" || x.act.flagged 0 drxFlags drxDl then drxStop x.m drxRetxPtm x.act.about else []) = true
  respected := answer _ (receivesTb "PCell" "PCell HARQ 1" configuredUnicast) [stops drxRetxPtm "PCell HARQ 1"] { timers := [(drxRetxPtm, "PCell HARQ 1")] }
  broken := answer _ (receivesTb "PCell" "PCell HARQ 1" configuredUnicast) [] { timers := [(drxRetxPtm, "PCell HARQ 1")] } [stops drxRetxPtm "PCell HARQ 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxUnicastWithoutDrx.watch : Watch drxUnicastWithoutDrx where read := look (answering _ fun s => causeIs "receives a PDCCH that indicates" s || causeIs "receives a transport block" s)

def drxSpsNeed (m : Memory) (c p : String) : List Act :=
  let ntn := m.has drxFeedbackParam c
  (if ntn && m.is (processFeedbackDisabled p) then [] else drxRoundTrip m ntn drxRttDlNtn drxRttDl (m.param drxRttDl) p drxAfterFeedback) ++ drxStop m drxRetxDl p ++ drxStop m drxRetxPtm p

/-- With DRX, a MAC PDU received in a configured downlink assignment for unicast: from the first symbol after the transmission carrying its HARQ feedback, drx-HARQ-RTT-TimerDL of the process runs; on a Serving Cell with downlinkHARQ-FeedbackDisabled, it is HARQ-RTT-TimerDL-NTN instead, set to drx-HARQ-RTT-TimerDL plus the latest UE-gNB RTT, and only when the process has HARQ feedback enabled.
drx-RetransmissionTimerDL and drx-RetransmissionTimerDL-PTM of the process stop in all cases. -/
abbrev drxSpsReceived : Rule (Answer "drxSpsReceived") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = true ∧ x.act.name = configuredUnicast ∧ x.touches drxDlTimers = true
  demands x := x.keepsTo drxDlTimers (drxSpsNeed x.m x.act.value x.act.about) = true
  respected := answer _ (receivesTb "PCell" "PCell HARQ 1" configuredUnicast) [starts drxRttDl "PCell HARQ 1" drxAfterFeedback] { facts := [configured drxLongParam [40, 0]] }
  broken := answer _ (receivesTb "PCell" "PCell HARQ 1" configuredUnicast) [starts drxRttDlNtn "PCell HARQ 1" drxAfterFeedback]
    { facts := [configured drxLongParam [40, 0], configured drxFeedbackParam [] "PCell", processFeedbackDisabled "PCell HARQ 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxSpsReceived.watch : Watch drxSpsReceived where read := look (answering _ (causeIs "receives a transport block"))

/-- The round trip timer after a PUSCH transmission for this process of the cell. -/
def drxUlRoundTrip (m : Memory) (c p : String) : List Act :=
  let ntn := m.has drxHarqModeParam c
  if ntn && !m.is (drxModeA p) then [] else drxRoundTrip m ntn drxRttUlNtn drxRttUl (m.param drxRttUl) p (if m.has drxLastTransmission then drxAfterLast else drxAfterFirst)
def drxCgNeed (m : Memory) (p config : String) : List Act :=
  let c := drxCellOf m p
  (if !m.has drxHarqModeParam c && m.has drxNoCgMonitoring config then [] else drxUlRoundTrip m c p) ++ drxStop m drxRetxUl p

/-- With DRX, a MAC PDU transmitted in a configured uplink grant, when no LBT failure is indicated for it: from the end of the last transmission occasion of the bundle with drx-LastTransmissionUL (used or not), of the first transmission otherwise, drx-HARQ-RTT-TimerUL of the process runs, unless disableCG-RetransmissionMonitoring is configured for the grant;
on a Serving Cell with uplinkHARQ-Mode, it is HARQ-RTT-TimerUL-NTN instead, set to drx-HARQ-RTT-TimerUL plus the latest UE-gNB RTT, and only for a process in HARQModeA. drx-RetransmissionTimerUL of the process stops at the first transmission of the bundle. After an LBT failure, nothing of this. -/
abbrev drxCgTransmitted : Rule (Answer "drxCgTransmitted") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = true ∧ x.act.name = configuredGrant ∧ x.touches drxUlTimers = true
  demands x := x.keepsTo drxUlTimers (if x.act.flagged 0 performedFlags lbtFailed then [] else drxCgNeed x.m x.act.about x.act.value) = true
  respected := answer _ (performed "PCell HARQ 1" configuredGrant "CG0" [newTx]) [starts drxRttUl "PCell HARQ 1" drxAfterLast] { facts := [configured drxLongParam [40, 0], configured drxLastTransmission, cell spCell "PCell"] }
  broken := answer _ (performed "PCell HARQ 1" configuredGrant "CG0" [newTx, lbtFailed]) [starts drxRttUl "PCell HARQ 1" drxAfterFirst] { facts := [configured drxLongParam [40, 0], cell spCell "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxCgTransmitted.watch : Watch drxCgTransmitted where read := look (answering _ (causeIs "performs a PUSCH transmission"))

/-- The timers after a sidelink grant: `other` is when the round trip timer runs from without a PUCCH resource. -/
def drxSlNeed (m : Memory) (a : Act) (other : String) : List Act :=
  starts drxRttSl a.about (if !m.is (drxSlPucch a.about) then other else if a.flagged 0 drxFlags drxPucchUnused then drxAfterPucchResource else drxAfterPucch) :: drxStop m drxRetxSl a.about

/-- With DRX, a MAC PDU transmitted in a configured sidelink grant, or a PDCCH in Active Time that indicates an SL transmission: drx-HARQ-RTT-TimerSL of the process runs from the first symbol after the PUCCH transmission carrying the sidelink feedback, or after the PUCCH resource when the PUCCH is not transmitted;
without PUCCH resource, after the PSSCH transmission for the configured grant and after the PDCCH occasion for the PDCCH. drx-RetransmissionTimerSL of the process stops. A PDCCH without SL transmission touches neither. -/
abbrev drxSidelinkGrant : Rule (Answer "drxSidelinkGrant") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = true ∧ (x.act.verb = "transmits in a configured sidelink grant" ∨ drxActive x.m x.act.value = true) ∧ x.touches drxSlTimers = true
  demands x := x.keepsTo drxSlTimers (if x.act.verb == "transmits in a configured sidelink grant" then drxSlNeed x.m x.act drxAfterPssch else if x.act.flagged 0 drxFlags drxSl then drxSlNeed x.m x.act drxAfterPdcch else []) = true
  respected := answer _ (drxSlSent "PCell SL HARQ 0") [starts drxRttSl "PCell SL HARQ 0" drxAfterPssch] { facts := [configured drxLongParam [40, 0]] }
  broken := answer _ (drxSlSent "PCell SL HARQ 0") [starts drxRttSl "PCell SL HARQ 0" drxAfterPssch] { facts := [configured drxLongParam [40, 0], drxSlPucch "PCell SL HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxSidelinkGrant.watch : Watch drxSidelinkGrant where read := look (answering _ fun s => causeIs "transmits in a configured sidelink grant" s || causeIs "receives a PDCCH that indicates" s)

/-- Each round trip timer, with the retransmission timer that follows it. -/
def drxFollows : List (String × String) := [(drxRttDl, drxRetxDl), (drxRttDlNtn, drxRetxDl), (drxRttUl, drxRetxUl), (drxRttUlNtn, drxRetxUl), (drxRttSl, drxRetxSl), (drxRttPtm, drxRetxPtm), (drxRttPtmNtn, drxRetxPtm)]
def drxRetxStarts : List (String × String) := [("starts", drxRetxDl), ("starts", drxRetxUl), ("starts", drxRetxSl), ("starts", drxRetxPtm)]
def drxExpiryNeed (m : Memory) (t p : String) : List Act := match drxFollows.lookup t with
  | none => []
  | some next =>
    let wanted := if next == drxRetxUl then true else if next == drxRetxSl then m.is (drxSlNack p) || !m.is (drxSlPucch p) else !m.is (drxDecoded p)
    if wanted then [starts next p drxAfterExpiry] else []

/-- When a round trip timer of a HARQ process expires, the retransmission timer of the process runs from the first symbol after it: after drx-HARQ-RTT-TimerDL or HARQ-RTT-TimerDL-NTN, drx-RetransmissionTimerDL, and after drx-HARQ-RTT-TimerDL-PTM or HARQ-RTT-TimerDL-PTM-NTN, drx-RetransmissionTimerDL-PTM, only when the data of the process was not decoded;
after drx-HARQ-RTT-TimerUL or HARQ-RTT-TimerUL-NTN, drx-RetransmissionTimerUL; after drx-HARQ-RTT-TimerSL, drx-RetransmissionTimerSL, only when a NACK was transmitted on PUCCH, or generated without being transmitted, or the grant has no PUCCH resource. -/
abbrev drxRoundTripExpiry : Rule (Answer "drxRoundTripExpiry") where
  sources := [⟨"38.321", "5.7"⟩, ⟨"38.321", "5.7b"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (drxFollows.lookup x.act.name).isSome = true ∧ x.touches drxRetxStarts = true
  demands x := x.keepsTo drxRetxStarts (drxExpiryNeed x.m x.act.name x.act.about) = true
  respected := answer _ (expires drxRttDl "PCell HARQ 1") [starts drxRetxDl "PCell HARQ 1" drxAfterExpiry]
  broken := answer _ (expires drxRttDl "PCell HARQ 1") [starts drxRetxDl "PCell HARQ 1" drxAfterExpiry] { facts := [drxDecoded "PCell HARQ 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxRoundTripExpiry.watch : Watch drxRoundTripExpiry where read := look (answering _ (causeIs "expires"))

/-! ## The PDCCH in Active Time -/

/-- What a PDCCH that touches the downlink asks of the timers, and what it leaves open. -/
def drxPdcchDlNeed (m : Memory) (a : Act) : List Act × List Act :=
  let f := a.flagged 0 drxFlags; let c := a.value; let p := a.about
  if !(f drxDl || f drxOneShot || f drxFeedbackRetx) then ([], []) else
  let ntn := m.has drxFeedbackParam c; let k1 := f drxDl && f drxBadK1
  let enabled := fun q => !ntn || !m.is (processFeedbackDisabled q)
  let more := (m.facts.filter fun x => x.verb == "is" && x.name == (drxReported "").name).map (·.about)
  let reported := fun q => more.contains q || (f drxDl && q == p && !k1 && enabled q)
  let all := ((if f drxDl then [p] else []) ++ more).eraseDups
  let trip := fun q => drxRoundTrip m ntn drxRttDlNtn drxRttDl (m.param drxRttDl) q drxAfterFeedback
  ((all.filter fun q => reported q && enabled q).flatMap trip ++ (all.filter reported).flatMap (drxStop m drxRetxDl) ++ all.flatMap (drxStop m drxRetxPtm) ++ (if k1 then [starts drxRetxDl p drxAfterPdsch] else []),
    if k1 then (if enabled p then trip p else []) ++ [stops drxRetxDl p] else [])

/-- In Active Time, a PDCCH for a unicast DL transmission, for one-shot HARQ feedback or for a retransmission of HARQ feedback: for each HARQ process whose feedback is reported, drx-HARQ-RTT-TimerDL runs from the first symbol after the transmission carrying the feedback; on a Serving Cell with downlinkHARQ-FeedbackDisabled,
HARQ-RTT-TimerDL-NTN instead, set to drx-HARQ-RTT-TimerDL plus the latest UE-gNB RTT, and only for the processes with HARQ feedback enabled. drx-RetransmissionTimerDL of the processes whose feedback is reported and drx-RetransmissionTimerDL-PTM of the processes concerned stop.
With an inapplicable k1, drx-RetransmissionTimerDL of the process runs from the first symbol after the last PDSCH of the bundle, and only then does the PDCCH start it. Another PDCCH touches none of these timers. -/
abbrev drxPdcchDownlink : Rule (Answer "drxPdcchDownlink") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = true ∧ isGroupRnti x.act.name = false ∧ drxActive x.m x.act.value = true ∧ x.touches drxDlTimers = true
  demands x := x.keepsTo drxDlTimers (drxPdcchDlNeed x.m x.act).1 (drxPdcchDlNeed x.m x.act).2 = true
  respected := answer _ (drxPdcch cRnti "PCell" "PCell HARQ 0" [drxDl]) [starts drxRttDl "PCell HARQ 0" drxAfterFeedback] { facts := [configured drxLongParam [40, 0]], timers := [(drxOnDurationTimer, drxOnlyGroup)] }
  broken := answer _ (drxPdcch cRnti "PCell" "PCell HARQ 0" [drxDl]) [starts drxRetxDl "PCell HARQ 0" drxAfterPdsch] { facts := [configured drxLongParam [40, 0]], timers := [(drxOnDurationTimer, drxOnlyGroup)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxPdcchDownlink.watch : Watch drxPdcchDownlink where read := look (answering _ (causeIs "receives a PDCCH that indicates"))

/-- In Active Time, a PDCCH that indicates a UL transmission: drx-HARQ-RTT-TimerUL of the process runs from the end of the last transmission occasion of the bundle with drx-LastTransmissionUL (used or not), of the first transmission otherwise;
on a Serving Cell with uplinkHARQ-Mode, HARQ-RTT-TimerUL-NTN instead, set to drx-HARQ-RTT-TimerUL plus the latest UE-gNB RTT, and only for a process in HARQModeA. drx-RetransmissionTimerUL of the process stops. A PDCCH without UL transmission touches none of these timers. -/
abbrev drxPdcchUplink : Rule (Answer "drxPdcchUplink") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = true ∧ drxActive x.m x.act.value = true ∧ x.touches drxUlTimers = true
  demands x := x.keepsTo drxUlTimers (if x.act.flagged 0 drxFlags drxUl then drxUlRoundTrip x.m x.act.value x.act.about ++ drxStop x.m drxRetxUl x.act.about else []) = true
  respected := answer _ (drxPdcch cRnti "PCell" "PCell HARQ 0" [drxUl]) [starts drxRttUl "PCell HARQ 0" drxAfterFirst] { facts := [configured drxLongParam [40, 0]], timers := [(drxOnDurationTimer, drxOnlyGroup)] }
  broken := answer _ (drxPdcch cRnti "PCell" "PCell HARQ 0" [drxUl]) [starts drxRttUl "PCell HARQ 0" drxAfterLast] { facts := [configured drxLongParam [40, 0]], timers := [(drxOnDurationTimer, drxOnlyGroup)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxPdcchUplink.watch : Watch drxPdcchUplink where read := look (answering _ (causeIs "receives a PDCCH that indicates"))

/-- In Active Time, a PDCCH that indicates a new transmission (DL, UL or SL) on a Serving Cell of the DRX group starts or restarts drx-InactivityTimer of this group, and of no other, from the first symbol after the end of the PDCCH reception. A PDCCH that indicates no new transmission does not. -/
abbrev drxNewTransmission : Rule (Answer "drxNewTransmission") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = true ∧ isGroupRnti x.act.name = false ∧ drxActive x.m x.act.value = true ∧ x.touches [("starts", drxInactivityTimer)] = true
  demands x := x.keepsTo [("starts", drxInactivityTimer)] (if x.act.flagged 0 drxFlags newTx then [starts drxInactivityTimer (drxGroupOf x.m x.act.value) drxAfterPdcch] else []) = true
  respected := answer _ (drxPdcch cRnti "PCell" "PCell HARQ 0" [drxUl, newTx]) [starts drxInactivityTimer drxOnlyGroup drxAfterPdcch] { facts := [configured drxLongParam [40, 0]], timers := [(drxOnDurationTimer, drxOnlyGroup)] }
  broken := answer _ (drxPdcch cRnti "PCell" "PCell HARQ 0" [drxUl]) [starts drxInactivityTimer drxOnlyGroup drxAfterPdcch] { facts := [configured drxLongParam [40, 0]], timers := [(drxOnDurationTimer, drxOnlyGroup)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxNewTransmission.watch : Watch drxNewTransmission where read := look (answering _ (causeIs "receives a PDCCH that indicates"))

/-- In Active Time, when a HARQ process receives downlink feedback information, its drx-RetransmissionTimerUL stops when an acknowledgement is indicated, and only then. -/
abbrev drxDownlinkFeedback : Rule (Answer "drxDownlinkFeedback") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = true ∧ drxActive x.m (drxCellOf x.m x.act.about) = true ∧ x.touches [("stops", drxRetxUl)] = true
  demands x := x.keepsTo [("stops", drxRetxUl)] (if x.act.at 0 == some 1 then drxStop x.m drxRetxUl x.act.about else []) = true
  respected := answer _ (harqFeedback "PCell HARQ 1" true) [stops drxRetxUl "PCell HARQ 1"] { facts := [configured drxLongParam [40, 0], cell spCell "PCell"], timers := [(drxRetxUl, "PCell HARQ 1")] }
  broken := answer _ (harqFeedback "PCell HARQ 1" false) [stops drxRetxUl "PCell HARQ 1"] { facts := [configured drxLongParam [40, 0], cell spCell "PCell"], timers := [(drxRetxUl, "PCell HARQ 1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxDownlinkFeedback.watch : Watch drxDownlinkFeedback where read := look (answering _ (causeIs "receives downlink feedback information"))

/-! ## DRX commands and cycles -/

def drxUnicastVia : List String := [cRnti, csRnti, configuredUnicast]
/-- A DRX Command for unicast; `long`: a Long DRX Command. -/
def drxUnicastCommand (a : Act) : Bool := a.verb == "receives the MAC CE" && a.name == drxCommandCe && drxUnicastVia.contains a.about
def drxLongCommand (a : Act) : Bool := a.verb == "receives the MAC CE" && a.name == longDrxCommandCe
def isDrxCommand (s : Step) : Bool := s.saying == .cause && s.act.verb == "receives the MAC CE" && (s.act.name == drxCommandCe || s.act.name == longDrxCommandCe)
def drxGroupStops : List (String × String) := [("stops", drxOnDurationTimer), ("stops", drxInactivityTimer), ("stops", lpwusTimer)]

/-- A DRX Command MAC CE that a PDCCH for the C-RNTI or CS-RNTI or a configured downlink assignment for unicast brought, or a Long DRX Command MAC CE, stops drx-onDurationTimer, drx-InactivityTimer and lpwus-PDCCH-MonitoringTimer of each DRX group. A DRX Command for multicast stops none of them. -/
abbrev drxCommandStops : Rule (Answer "drxCommandStops") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = true ∧ x.touches drxGroupStops = true
  demands x := x.keepsTo drxGroupStops (if drxUnicastCommand x.act || drxLongCommand x.act then (drxGroupsOf x.m).flatMap fun g => [drxOnDurationTimer, drxInactivityTimer, lpwusTimer].flatMap (drxStop x.m · g) else []) = true
  respected := answer _ (receivesCe drxCommandCe [] cRnti) [stops drxOnDurationTimer drxOnlyGroup] { facts := [configured drxLongParam [40, 0]], timers := [(drxOnDurationTimer, drxOnlyGroup)] }
  broken := answer _ (receivesCe drxCommandCe [] "G-RNTI 1") [stops drxOnDurationTimer drxOnlyGroup] { facts := [configured drxLongParam [40, 0]], timers := [(drxOnDurationTimer, drxOnlyGroup)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxCommandStops.watch : Watch drxCommandStops where read := look (answering _ isDrxCommand)

def drxCycleDeeds : List (String × String) := [("sets", drxCycle), ("starts", drxShortCycleTimer), ("stops", drxShortCycleTimer)]
/-- The cycle that the group takes up after its inactivity: the short one, with its timer, when it is configured. -/
def drxAfterInactivity (m : Memory) (how g : String) : List Act := if drxHasShort m then [starts drxShortCycleTimer g how, usesDrxCycle g drxShort] else [usesDrxCycle g drxLong]
def drxCycleNeed (m : Memory) (a : Act) : List Act :=
  if a.verb == "expires" then (if a.name == drxInactivityTimer then drxAfterInactivity m drxAfterExpiry a.about else [usesDrxCycle a.about drxLong])
  else if drxUnicastCommand a then (drxGroupsOf m).flatMap (drxAfterInactivity m drxAfterCommand)
  else if drxLongCommand a then (drxGroupsOf m).flatMap fun g => drxStop m drxShortCycleTimer g ++ [usesDrxCycle g drxLong]
  else []

/-- The DRX cycle in use changes: when drx-InactivityTimer of a DRX group expires, for this group, and with a DRX Command MAC CE for unicast, for each group, drx-ShortCycleTimer starts or restarts from the first symbol after the expiry or the reception and the Short DRX cycle is used if it is configured, the Long DRX cycle otherwise;
when drx-ShortCycleTimer of a group expires, the group uses the Long DRX cycle; with a Long DRX Command MAC CE, drx-ShortCycleTimer of each group stops and each uses the Long DRX cycle. A DRX Command for multicast changes nothing here. -/
abbrev drxCycleChange : Rule (Answer "drxCycleChange") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = true ∧ x.touches drxCycleDeeds = true
  demands x := x.keepsTo drxCycleDeeds (drxCycleNeed x.m x.act) = true
  respected := answer _ (expires drxInactivityTimer drxOnlyGroup) [starts drxShortCycleTimer drxOnlyGroup drxAfterExpiry, usesDrxCycle drxOnlyGroup drxShort] { facts := [configured drxLongParam [40, 0], configured drxShortParam [10]] }
  broken := answer _ (expires drxInactivityTimer drxOnlyGroup) [usesDrxCycle drxOnlyGroup drxLong] { facts := [configured drxLongParam [40, 0], configured drxShortParam [10]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxCycleChange.watch : Watch drxCycleChange where read := look (answering _ fun s => isDrxCommand s || (causeIs "expires" s && (s.act.name == drxInactivityTimer || s.act.name == drxShortCycleTimer)))

/-- What DRX_SFN_COUNTER becomes, if the course lets us know; a counter past 65535 may have reached its maximum. -/
def drxCounterNext (m : Memory) (a : Act) : Option Int :=
  if a.verb == "reaches" then (m.number drxSfnCounter).bind fun n => if n < 65535 then some (n + 1) else none
  else some (if a.at 0 == some 1 && (a.at 1).any (fun s => decide (0 ≤ s ∧ s ≤ 511)) then 1 else 0)

/-- With drx-NonIntegerLongCycleStartOffset configured, DRX_SFN_COUNTER grows by 1 each time the SFN changes to 0, up to a maximum that is not below 65535; when RRC configures or reconfigures DRX, it is set to 1 if drx-TimeReferenceSFN is included and the configuration came at an SFN between 0 and 511, and to 0 otherwise. -/
abbrev drxSfnCounting : Rule (Answer "drxSfnCounting") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.has drxNonIntegerLongParam = true ∧ (drxCounterNext x.m x.act).isSome = true ∧ x.touches [("sets", drxSfnCounter)] = true
  demands x := x.keepsTo [("sets", drxSfnCounter)] ((drxCounterNext x.m x.act).toList.map fun n => sets drxSfnCounter n) = true
  respected := answer _ drxSfnWrap [sets drxSfnCounter 8] { facts := [configured drxNonIntegerLongParam [100, 3, 0]], values := [sets drxSfnCounter 7] }
  broken := answer _ (drxReconfigured true 700) [sets drxSfnCounter 1] { facts := [configured drxNonIntegerLongParam [100, 3, 0]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxSfnCounting.watch : Watch drxSfnCounting where read := look (answering _ fun s => causeIs "is configured or reconfigured with DRX" s || (causeIs "reaches" s && s.act.name == drxSfnWrap.name))

/-! ## The on-duration -/

def drxOffset (m : Memory) : Option Int := match m.config drxNonIntegerLongParam with
  | some a => a.at 2
  | none => (m.config drxLongParam).bind (·.at 1)
/-- The part before the decimal point of `ms` modulo the cycle `n / d`, without rounding. -/
def drxFloorMod (ms n d : Int) : Int := (ms * d % n) / d
def drxCycleOf (m : Memory) (g : String) : Option String := if drxHasShort m then (m.value drxCycle g).map (·.value) else some drxLong
/-- A cycle of this kind begins with the subframe. `none`: a value that decides it is unknown. -/
def drxCycleBegins (m : Memory) (cycle : String) (sfn sub : Int) : Option Bool := do
  let off ← drxOffset m
  let t := sfn * 10 + sub
  if cycle == drxShort then
    match m.config drxNonIntegerShortParam with
    | some a => do let k ← m.number drxSfnCounter; return drxFloorMod (k * 10240 + t - off) (← a.at 0) (← a.at 1) == 0
    | none => do let s ← m.param drxShortParam; return t % s == off % s
  else match m.config drxNonIntegerLongParam with
    | some a => do let k ← m.number drxSfnCounter; return drxFloorMod (k * 10240 + t) (← a.at 0) (← a.at 1) == off
    | none => do let l ← m.param drxLongParam; return t % l == off
/-- Whether drx-onDurationTimer starts for a cycle of this kind that begins. -/
def drxWakes (m : Memory) (g cycle : String) : Bool :=
  if cycle == drxShort then !m.has lpwusTimer g
  else if m.is drxDcp then m.is (drxDcpSays true) || m.is drxDcpMissed || (m.param drxPsWakeup == some 1 && !m.is (drxDcpSays false))
  else if m.is drxLpwus then !m.has lpwusTimer g && (m.is drxLpwusCame || m.is drxLpwusMissed || m.timers.any fun (t, _) => t == drxShortCycleTimer)
  else true
def drxOnDurationNeed (m : Memory) (a : Act) : List Act × List Act :=
  let each := (drxGroupsOf m).map fun g => (g, (drxCycleOf m g).bind fun c => (drxCycleBegins m c ((a.at 0).getD 0) ((a.at 1).getD 0)).map fun b => b && drxWakes m g c)
  let start := fun (g : String) => starts drxOnDurationTimer g drxAfterSlotOffset
  ((each.filter (·.2 == some true)).map (start ·.1), (each.filter (·.2 == none)).map (start ·.1))

/-- drx-onDurationTimer of a DRX group starts, drx-SlotOffset after the beginning of the subframe, with each cycle that begins, and with no other subframe.
A Short DRX cycle, when it is used, begins where SFN × 10 + subframe number and drx-StartOffset are equal modulo drx-ShortCycle, or, with drx-NonIntegerShortCycle, where DRX_SFN_COUNTER × 10240 + SFN × 10 + subframe number − drx-StartOffset has 0 as whole part modulo this cycle; the timer then starts unless lpwus-PDCCH-MonitoringTimer is configured.
A Long DRX cycle, when it is used, begins where SFN × 10 + subframe number modulo the cycle is drx-StartOffset, or, with drx-NonIntegerLongCycleStartOffset, where the whole part of the same with DRX_SFN_COUNTER × 10240 added is drx-StartOffset; no rounding enters the modulus. The timer then starts:
with DCP monitoring for the active DL BWP, only when the DCP indication of the cycle says to start it, or all its DCP occasions fell in Active Time, in a gap or in the monitoring of recoverySearchSpaceId, or ps-Wakeup is true and no DCP indication came;
else with LP-WUS monitoring, only when lpwus-PDCCH-MonitoringTimer is not configured and the LP-WUS indication of the cycle came, or the UE could not monitor any of its occasions, or drx-ShortCycleTimer of a DRX group runs; else always. -/
abbrev drxOnDuration : Rule (Answer "drxOnDuration") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = true ∧ x.touches [("starts", drxOnDurationTimer)] = true
  demands x := x.keepsTo [("starts", drxOnDurationTimer)] (drxOnDurationNeed x.m x.act).1 (drxOnDurationNeed x.m x.act).2 = true
  respected := answer _ (drxSubframe 4 3) [starts drxOnDurationTimer drxOnlyGroup drxAfterSlotOffset] { facts := [configured drxLongParam [40, 3]] }
  broken := answer _ (drxSubframe 4 3) [starts drxOnDurationTimer drxOnlyGroup drxAfterSlotOffset] { facts := [configured drxLongParam [40, 3], drxDcp, drxDcpSays false] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxOnDuration.watch : Watch drxOnDuration where read := look (answering _ fun s => causeIs "reaches" s && s.act.name == "subframe")

example : drxCycleBegins { facts := [configured drxNonIntegerLongParam [100, 3, 0]], values := [sets drxSfnCounter 0] } drxLong 10 0 = some true := by decide +kernel
example : drxCycleBegins { facts := [configured drxNonIntegerLongParam [100, 3, 0]], values := [sets drxSfnCounter 0] } drxLong 3 3 = some false := by decide +kernel
example : drxCycleBegins { facts := [configured drxNonIntegerLongParam [100, 3, 0]], values := [sets drxSfnCounter 0] } drxLong 3 4 = some true := by decide +kernel

/-- With LP-WUS monitoring configured, an LP-WUS indication from lower layers starts lpwus-PDCCH-MonitoringTimer of each DRX group for which it is configured, from the beginning of the slot that 38.213 gives. -/
abbrev drxLpwusStarts : Rule (Answer "drxLpwusStarts") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = true ∧ x.touches [("starts", lpwusTimer)] = true
  demands x := x.keepsTo [("starts", lpwusTimer)] (if x.m.is drxLpwus then ((drxGroupsOf x.m).filter (x.m.has lpwusTimer ·)).map (starts lpwusTimer · drxAtLpwusSlot) else []) = true
  respected := answer _ (fromLower drxLpwusIndication) [starts lpwusTimer drxOnlyGroup drxAtLpwusSlot] { facts := [configured drxLongParam [40, 0], drxLpwus, configured lpwusTimer [] drxOnlyGroup] }
  broken := answer _ (fromLower drxLpwusIndication) [] { facts := [configured drxLongParam [40, 0], drxLpwus, configured lpwusTimer [] drxOnlyGroup] } [starts lpwusTimer drxOnlyGroup]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxLpwusStarts.watch : Watch drxLpwusStarts where read := look (answering _ fun s => causeIs "is told by lower layers" s && s.act.name == drxLpwusIndication)

/-! ## What is not transmitted outside Active Time -/

/-- Some multicast reception lets the UE transmit CSI and SRS: allowCSI-SRS-Tx-MulticastDRX-Active is configured, cfr-ConfigMulticast is configured for an active BWP, and one of `busy` holds. -/
def drxMulticastAllows (m : Memory) (busy : Bool) : Bool := m.has drxAllowMulticast && (m.facts.any fun f => f.verb == "is configured with" && f.name == drxCfrMulticast) && busy
def drxAny (m : Memory) (f : String → Act) : Bool := m.facts.any fun a => a.verb == "is" && a.name == (f "").name
/-- DCP or LP-WUS is monitored, and the symbol is in an on-duration whose timer was not started. -/
def drxUnstarted (m : Memory) (g : String) : Bool := (m.is drxDcp || m.is drxLpwus) && m.is (drxOnDurationSkipped g)
/-- What is held back in the current symbol, for the DRX group. -/
def drxQuiet (m : Memory) (g : String) : List String :=
  if m.is (drxDueActive g) then [] else
  if drxUnstarted m g then
    if drxMulticastAllows m (drxAny m drxMulticastDue || drxAny m drxMulticastFree) then [] else
    [drxPeriodicSrs, drxSpSrs, drxSpCsiPusch, drxSpCsiPucch, drxModeBIndication, drxModeBReport]
      ++ (if m.param drxPsL1 == some 1 || m.param drxLpwusL1 == some 1 then [] else [drxL1Csi]) ++ (if m.param drxPsOther == some 1 || m.param drxLpwusOther == some 1 then [] else [drxOtherCsi])
  else if drxMulticastAllows m (m.is (drxMulticastDue g) || m.is (drxMulticastFree g)) then [] else drxHeldBack
def drxPucchCsi : List String := [drxSpCsiPucch, drxL1Csi, drxOtherCsi]
/-- Periodic and semi-persistent CSI and SRS on a non-terrestrial network, and a CSI of PUCCH multiplexed with other UCI, are left to the UE. -/
def drxLeftToUe (m : Memory) (what c : String) : Bool :=
  (m.is (nonTerrestrial c) && what != drxModeBIndication && what != drxModeBReport) || (m.is (drxCsiMultiplexed c) && drxPucchCsi.contains what)

/-- With DRX, in a symbol where the DRX group would not be in Active Time, on what was received and sent until 4 ms before (for LP-WUS, until its configured offset), the entity transmits on the Serving Cells of the group no periodic or semi-persistent SRS, no CSI on PUCCH, no semi-persistent CSI on PUSCH, no UE Initiated Report Indication of a mode-B report and no such report.
Where DCP or LP-WUS is monitored and the symbol is in an on-duration whose drx-onDurationTimer was not started, periodic CSI on PUCCH is however not held back when a parameter for DCP or for LP-WUS allows it with the value true: ps-TransmitPeriodicL1-RSRP or lpwus-TransmitPeriodicL1-RSRP for L1-RSRP, ps-TransmitOtherPeriodicCSI or lpwus-TransmitOtherPeriodicCSI for the other.
Nothing of this holds when allowCSI-SRS-Tx-MulticastDRX-Active is configured, with cfr-ConfigMulticast for an active BWP, and a multicast DRX (of the group, outside such an on-duration) would be in Active Time or a multicast session has no multicast DRX. -/
abbrev drxQuietOutside : Rule (Answer "drxQuietOutside") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = true ∧ drxHeldBack.contains x.act.name = true ∧ drxLeftToUe x.m x.act.name x.act.about = false
  demands x := (drxQuiet x.m (drxGroupOf x.m x.act.about)).contains x.act.name = false
  respected := answer _ (transmits drxPeriodicSrs "PCell") [] { facts := [configured drxLongParam [40, 0], drxDueActive drxOnlyGroup] }
  broken := answer _ (transmits drxPeriodicSrs "PCell") [] { facts := [configured drxLongParam [40, 0]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxQuietOutside.watch : Watch drxQuietOutside where read := look (answering _ (deedIs "transmits"))

/-- With csi-Mask set up, outside an on-duration whose drx-onDurationTimer was not started under DCP or LP-WUS monitoring, no CSI is reported on PUCCH in the DRX group in a symbol where its drx-onDurationTimer would not be running, on what was received until 4 ms before,
unless allowCSI-SRS-Tx-MulticastDRX-Active is configured, with cfr-ConfigMulticast for an active BWP, and drx-onDurationTimerPTM of a multicast DRX of the group would be running or a multicast session of the group has no multicast DRX. -/
abbrev drxCsiMasking : Rule (Answer "drxCsiMasking") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = true ∧ x.m.has drxCsiMask = true ∧ drxPucchCsi.contains x.act.name = true ∧ drxLeftToUe x.m x.act.name x.act.about = false ∧ drxUnstarted x.m (drxGroupOf x.m x.act.about) = false
  demands x := x.m.is (drxDueOnDuration (drxGroupOf x.m x.act.about)) = true ∨ drxMulticastAllows x.m (x.m.is (drxMulticastOnDue (drxGroupOf x.m x.act.about)) || x.m.is (drxMulticastFree (drxGroupOf x.m x.act.about))) = true
  respected := answer _ (transmits drxL1Csi "PCell") [] { facts := [configured drxLongParam [40, 0], configured drxCsiMask, drxDueActive drxOnlyGroup, drxDueOnDuration drxOnlyGroup] }
  broken := answer _ (transmits drxL1Csi "PCell") [] { facts := [configured drxLongParam [40, 0], configured drxCsiMask, drxDueActive drxOnlyGroup] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxCsiMasking.watch : Watch drxCsiMasking where read := look (answering _ (deedIs "transmits"))

/-- Whether the PDCCH is monitored or not on the Serving Cells of the DRX group, the entity transmits, when they are expected, HARQ feedback, aperiodic CSI on PUSCH, the mode-A UE-initiated CSI reporting on PUCCH and on PUSCH, and aperiodic SRS. -/
abbrev drxNeverSilent : Rule (Answer "drxNeverSilent") where
  sources := [⟨"38.321", "5.7"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxOn x.m = true ∧ drxNeverHeld.contains x.act.value = true
  demands x := x.does (transmits x.act.value x.act.about) = true
  respected := answer _ (drxExpected drxAperiodicSrs "PCell") [transmits drxAperiodicSrs "PCell"] { facts := [configured drxLongParam [40, 0]] }
  broken := answer _ (drxExpected drxAperiodicSrs "PCell") [] { facts := [configured drxLongParam [40, 0]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxNeverSilent.watch : Watch drxNeverSilent where read := look (answering _ fun s => causeIs "reaches" s && s.act.name == "an expected uplink transmission")

end FiveG.Mac
