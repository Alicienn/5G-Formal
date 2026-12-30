import FiveG.Mac.Drx

/-! Discontinuous reception for MBS broadcast (38.321 5.7a) and for MBS multicast (5.7b). They continue the words of `Drx.lean`.

Each G-RNTI or G-CS-RNTI has a DRX of its own: `configured drxPtmParam [cycle, offset] rnti` says that DRX is configured for it, with the cycle and the start offset in ms, and drx-onDurationTimerPTM and drx-InactivityTimerPTM are about the RNTI.
A G-RNTI is for multicast with the fact `multicastMtch`, a G-CS-RNTI always; another G-RNTI is for broadcast. drx-RetransmissionTimerDL-PTM and the round trip timers are about the HARQ process; `drxPtmProcess process rnti` says for which RNTI the process runs them.
`feedbackDisabledFor` and `nackOnlyFor` say that HARQ feedback for multicast is disabled, and that the second HARQ-ACK reporting mode is used rather than the first. `configured csRnti` says that CS-RNTI is configured. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Names -/

def drxPtmParam := "drx-LongCycleStartOffsetPTM"
def drxOnDurationPtm := "drx-onDurationTimerPTM"
def drxInactivityPtm := "drx-InactivityTimerPTM"
/-- The HARQ process serves this G-RNTI or G-CS-RNTI: also the G-CS-RNTI of the configured downlink multicast assignment for which a MAC PDU comes. -/
def drxPtmProcess (p r : String) : Act := fact "serving the G-RNTI or G-CS-RNTI in the HARQ process" r p
/-- RRC configured the UE to receive multicast in RRC_INACTIVE. -/
def drxInactiveMulticast := fact "configured to receive multicast in RRC_INACTIVE"
/-- What the UE supports. -/
def drxSupports (capability : String) : Act := fact ("supporting " ++ capability)
def drxNtnMulticast := "harq-RTT-TimerDL-ForNTN-MulticastMBS-r17"
def drxPtmRetxInactive := "ptm-RetransmissionInactive"
/-- The UE told the network neither ptp-Retx-Multicast nor ptp-Retx-SPS-Multicast among its capabilities. -/
def drxNoPtpRetx := fact "without ptp-Retx-Multicast and ptp-Retx-SPS-Multicast in its capabilities"
def drxAfterWouldBe := "after the transmission that would carry the DL HARQ feedback if it were enabled"
def drxAfterMulticast := "after the multicast transmission"

/-! ## What is known -/

def drxMulticastRnti (m : Memory) (r : String) : Bool := isGCsRnti r || m.is (multicastMtch r)
def drxCfr (m : Memory) : Bool := m.facts.any fun f => f.verb == "is configured with" && f.name == drxCfrMulticast
def drxPtmOn (m : Memory) (r : String) : Bool := m.has drxPtmParam r
/-- The steps of multicast DRX apply to this RNTI: its DRX is configured, and cfr-ConfigMulticast for an active BWP, or, for a G-RNTI, multicast in RRC_INACTIVE. -/
def drxMulticastSteps (m : Memory) (r : String) : Bool := drxMulticastRnti m r && drxPtmOn m r && (drxCfr m || (m.is rrcInactive && m.is drxInactiveMulticast && isGRnti r))
/-- The Active Time of the DRX of this RNTI. -/
def drxPtmActive (m : Memory) (r : String) : Bool :=
  m.runs drxOnDurationPtm r || m.runs drxInactivityPtm r || (drxMulticastRnti m r && m.timers.any fun (t, p) => t == drxRetxPtm && m.is (drxPtmProcess p r))
/-- DRX may be used for this RNTI in the RRC state of the UE. -/
def drxPtmUsable (m : Memory) (r : String) : Bool := drxPtmOn m r && (!drxMulticastRnti m r || !m.is rrcInactive || (m.is drxInactiveMulticast && isGRnti r))

/-! ## Monitoring -/

/-- For a G-RNTI of broadcast or multicast, or a G-CS-RNTI, the entity monitors the PDCCH when no DRX is configured for this RNTI, and with one, when this RNTI is in Active Time. Without DRX for the RNTI, the DRX of the entity or of another RNTI changes nothing.
In RRC_INACTIVE, a multicast DRX counts only for a G-RNTI and when the UE is configured to receive multicast there. Active Time: drx-onDurationTimerPTM or drx-InactivityTimerPTM of the RNTI runs, or for multicast its drx-RetransmissionTimerDL-PTM. An occasion that is not complete is left out. -/
abbrev drxPtmMonitoring : Rule (Answer "drxPtmMonitoring") where
  sources := [⟨"38.321", "5.7a"⟩, ⟨"38.321", "5.7b"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := isGroupRnti x.act.name = true ∧ drxOccFlag x 0 = true ∧ (drxPtmUsable x.m x.act.name = false ∨ drxPtmActive x.m x.act.name = true)
  demands x := x.does (monitors (drxPdcchFor x.act.name) x.act.about) = true
  respected := answer _ (drxPdcchOccasion "G-RNTI 1" "PCell") [monitors (drxPdcchFor "G-RNTI 1") "PCell"] { facts := [configured drxPtmParam [40, 0] "G-RNTI 1"], timers := [(drxOnDurationPtm, "G-RNTI 1")] }
  broken := answer _ (drxPdcchOccasion "G-RNTI 1" "PCell") [] { facts := [configured drxPtmParam [40, 0] "G-RNTI 1"], timers := [(drxOnDurationPtm, "G-RNTI 1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxPtmMonitoring.watch : Watch drxPtmMonitoring where read := look (answering _ (causeIs "reaches a PDCCH occasion"))

/-- With a DRX configured for a G-RNTI or G-CS-RNTI, the entity may leave the PDCCH unmonitored for this RNTI outside its Active Time, and for multicast also when the PDCCH occasion is not complete. In RRC_INACTIVE, for multicast, only for a G-RNTI and when the UE is configured to receive multicast there. -/
abbrev drxPtmSleep : Rule (Answer "drxPtmSleep") where
  sources := [⟨"38.321", "5.7a"⟩, ⟨"38.321", "5.7b"⟩]
  strength := .may
  actors := ["MAC entity"]
  applies x := isGroupRnti x.act.name = true ∧ drxPtmUsable x.m x.act.name = true ∧ (drxPtmActive x.m x.act.name = false ∨ drxMulticastRnti x.m x.act.name = true ∧ drxOccFlag x 0 = false)
  demands x := x.does (monitors (drxPdcchFor x.act.name) x.act.about) = false
  respected := answer _ (drxPdcchOccasion "G-RNTI 1" "PCell") [] { facts := [configured drxPtmParam [40, 0] "G-RNTI 1"] }
  broken := answer _ (drxPdcchOccasion "G-RNTI 1" "PCell") [monitors (drxPdcchFor "G-RNTI 1") "PCell"] { facts := [configured drxPtmParam [40, 0] "G-RNTI 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxPtmSleep.watch : Watch drxPtmSleep where read := look (answering _ (causeIs "reaches a PDCCH occasion"))

/-! ## Timers of a G-RNTI or G-CS-RNTI -/

/-- The RNTIs with a DRX of their own whose steps apply, with the cycle and the offset. -/
def drxPtmConfigs (m : Memory) : List Act := m.facts.filter fun f => f.verb == "is configured with" && f.name == drxPtmParam && (!drxMulticastRnti m f.about || drxMulticastSteps m f.about)
def drxPtmBegins (a config : Act) : Bool := match config.numbers with
  | [cycle, offset] => ((a.at 0).getD 0 * 10 + (a.at 1).getD 0) % cycle == offset
  | _ => false

/-- For each G-RNTI or G-CS-RNTI with a DRX, drx-onDurationTimerPTM starts, drx-SlotOffsetPTM after the beginning of the subframe, where SFN × 10 + subframe number modulo drx-LongCycle-PTM is drx-StartOffset-PTM, and in no other subframe. For multicast, cfr-ConfigMulticast is configured for an active BWP, or the G-RNTI is received in RRC_INACTIVE. -/
abbrev drxPtmOnDuration : Rule (Answer "drxPtmOnDuration") where
  sources := [⟨"38.321", "5.7a"⟩, ⟨"38.321", "5.7b"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxPtmConfigs x.m ≠ [] ∧ x.touches [("starts", drxOnDurationPtm)] = true
  demands x := x.keepsTo [("starts", drxOnDurationPtm)] (((drxPtmConfigs x.m).filter (drxPtmBegins x.act)).map fun f => starts drxOnDurationPtm f.about drxAfterSlotOffset) = true
  respected := answer _ (drxSubframe 4 3) [starts drxOnDurationPtm "G-RNTI 1" drxAfterSlotOffset] { facts := [configured drxPtmParam [40, 3] "G-RNTI 1"] }
  broken := answer _ (drxSubframe 4 4) [starts drxOnDurationPtm "G-RNTI 1" drxAfterSlotOffset] { facts := [configured drxPtmParam [40, 3] "G-RNTI 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxPtmOnDuration.watch : Watch drxPtmOnDuration where read := look (answering _ fun s => causeIs "reaches" s && s.act.name == "subframe")

/-- In the Active Time of a G-RNTI or G-CS-RNTI with a DRX, a PDCCH for it starts or restarts drx-InactivityTimerPTM of this RNTI, and of no other, from the first symbol after the end of the PDCCH reception: for broadcast, when it indicates a DL transmission; for multicast, when it indicates a new transmission, and not otherwise. -/
abbrev drxPtmNewTransmission : Rule (Answer "drxPtmNewTransmission") where
  sources := [⟨"38.321", "5.7a"⟩, ⟨"38.321", "5.7b"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := isGroupRnti x.act.name = true ∧ drxPtmOn x.m x.act.name = true ∧ (drxMulticastRnti x.m x.act.name = false ∨ drxMulticastSteps x.m x.act.name = true) ∧ drxPtmActive x.m x.act.name = true ∧ x.touches [("starts", drxInactivityPtm)] = true
  demands x := x.keepsTo [("starts", drxInactivityPtm)] (if x.act.flagged 0 drxFlags (if drxMulticastRnti x.m x.act.name then newTx else drxDl) then [starts drxInactivityPtm x.act.name drxAfterPdcch] else []) = true
  respected := answer _ (drxPdcch "G-RNTI 1" "PCell" "" [drxDl]) [starts drxInactivityPtm "G-RNTI 1" drxAfterPdcch] { facts := [configured drxPtmParam [40, 0] "G-RNTI 1"], timers := [(drxOnDurationPtm, "G-RNTI 1")] }
  broken := answer _ (drxPdcch "G-RNTI 1" "PCell" "" [drxDl]) [starts drxInactivityPtm "G-RNTI 1" drxAfterPdcch]
    { facts := [configured drxPtmParam [40, 0] "G-RNTI 1", multicastMtch "G-RNTI 1", configured drxCfrMulticast [] "PCell"], timers := [(drxOnDurationPtm, "G-RNTI 1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxPtmNewTransmission.watch : Watch drxPtmNewTransmission where read := look (answering _ (causeIs "receives a PDCCH that indicates"))

def drxPtmStops : List (String × String) := [("stops", drxOnDurationPtm), ("stops", drxInactivityPtm)]
/-- A DRX Command MAC CE that a PDCCH for a G-RNTI or G-CS-RNTI, or a configured downlink multicast assignment, brought stops drx-onDurationTimerPTM and drx-InactivityTimerPTM of the multicast DRX of this RNTI (of the corresponding G-CS-RNTI for the assignment), and of no other. A DRX Command for unicast and a Long DRX Command stop neither. -/
abbrev drxPtmCommandStops : Rule (Answer "drxPtmCommandStops") where
  sources := [⟨"38.321", "5.7b"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (isGroupRnti x.act.about = false ∨ drxMulticastSteps x.m x.act.about = true) ∧ x.touches drxPtmStops = true
  demands x := x.keepsTo drxPtmStops (if x.act.name == drxCommandCe && isGroupRnti x.act.about then [drxOnDurationPtm, drxInactivityPtm].flatMap (drxStop x.m · x.act.about) else []) = true
  respected := answer _ (receivesCe drxCommandCe [] "G-CS-RNTI 1") [stops drxOnDurationPtm "G-CS-RNTI 1"] { facts := [configured drxPtmParam [40, 0] "G-CS-RNTI 1", configured drxCfrMulticast [] "PCell"], timers := [(drxOnDurationPtm, "G-CS-RNTI 1")] }
  broken := answer _ (receivesCe drxCommandCe [] cRnti) [stops drxOnDurationPtm "G-CS-RNTI 1"] { facts := [configured drxPtmParam [40, 0] "G-CS-RNTI 1", configured drxCfrMulticast [] "PCell"], timers := [(drxOnDurationPtm, "G-CS-RNTI 1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxPtmCommandStops.watch : Watch drxPtmCommandStops where read := look (answering _ isDrxCommand)

/-! ## Timers of the HARQ processes -/

def drxPtmTimers : List (String × String) := [("sets", drxRttPtmNtn), ("starts", drxRttPtmNtn), ("starts", drxRttPtm)] ++ drxDlTimers
/-- A multicast transmission reached the entity: a PDCCH that indicates one, or a MAC PDU in a configured downlink multicast assignment; and the RNTI it is for. -/
def isMulticastReception (s : Step) : Bool := causeIs "receives a PDCCH that indicates" s || (causeIs "receives a transport block" s && s.act.name == configuredMulticast)
def drxBySps (a : Act) : Bool := a.verb == "receives a transport block"
def drxPtmRnti (m : Memory) (a : Act) : String := if drxBySps a then ((m.get "is" (drxPtmProcess "" "").name a.about).map (·.value)).getD "" else a.name
def drxIsDl (a : Act) : Bool := drxBySps a || a.flagged 0 drxFlags drxDl
/-- The unicast round trip timer of the process also runs: the first HARQ-ACK reporting mode is used, and CS-RNTI is configured unless a PDCCH for a G-RNTI brought the transmission. -/
def drxAlsoUnicast (m : Memory) (a : Act) (r : String) : Bool := !m.is (nackOnlyFor r) && ((!drxBySps a && isGRnti r) || m.has csRnti)
def drxUnicastTrip (m : Memory) (a : Act) (r : String) : List Act :=
  if drxAlsoUnicast m a r then drxRoundTrip m (m.is (nonTerrestrial a.value) && m.is (drxSupports drxNtnMulticast)) drxRttDlNtn drxRttDl (m.param drxRttDl) a.about drxAfterFeedback else []
/-- What a multicast transmission asks of the timers of its HARQ process with multicast DRX. -/
def drxMulticastNeed (m : Memory) (a : Act) : List Act :=
  if !drxIsDl a then [] else
  let r := drxPtmRnti m a; let p := a.about; let c := a.value
  let ntn := m.is (nonTerrestrial c); let able := m.is (drxSupports drxNtnMulticast)
  let trip := fun ntn how => drxRoundTrip m ntn drxRttPtmNtn drxRttPtm (m.param drxRttPtm r) p how
  (if !m.is (feedbackDisabledFor r) then trip (ntn && able) drxAfterFeedback ++ drxUnicastTrip m a r
   else if !m.has drxRttPtm r then []
   else if !drxBySps a && m.is rrcInactive then (if m.is (drxSupports drxPtmRetxInactive) then trip ntn drxAfterMulticast else [])
   else trip (ntn && able) drxAfterWouldBe) ++ drxStop m drxRetxPtm p ++ drxStop m drxRetxDl p
/-- Left open: the unicast round trip timer of a UE that told the network of no PTP retransmission. -/
def drxOpenTrip (m : Memory) (need : List Act) : List Act × List Act := if m.is drxNoPtpRetx then need.partition fun a => !(a.name == drxRttDl || a.name == drxRttDlNtn) else (need, [])

/-- With multicast DRX for a G-RNTI or G-CS-RNTI, a MAC PDU in a configured downlink multicast assignment, or in Active Time a PDCCH that indicates a multicast transmission. With HARQ feedback for multicast enabled, drx-HARQ-RTT-TimerDL-PTM of the process runs from the first symbol after the transmission carrying the feedback;
and with the ack-nack reporting mode, drx-HARQ-RTT-TimerDL of the process as well, if CS-RNTI is configured or a PDCCH for a G-RNTI brought the transmission. With feedback disabled, drx-HARQ-RTT-TimerDL-PTM runs only if it is configured: from where the feedback would have ended;
in RRC_INACTIVE for a PDCCH, from the end of the multicast transmission and only if the UE supports ptm-RetransmissionInactive. On a non-terrestrial network, for a UE that supports harq-RTT-TimerDL-ForNTN-MulticastMBS-r17 (in the RRC_INACTIVE case just said, ptm-RetransmissionInactive),
HARQ-RTT-TimerDL-PTM-NTN and HARQ-RTT-TimerDL-NTN run instead, set to the usual timer plus the latest UE-gNB RTT. drx-RetransmissionTimerDL-PTM and drx-RetransmissionTimerDL of the process stop in all cases. No other timer of these starts or stops. -/
abbrev drxMulticastReceived : Rule (Answer "drxMulticastReceived") where
  sources := [⟨"38.321", "5.7b"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxMulticastSteps x.m (drxPtmRnti x.m x.act) = true ∧ (drxBySps x.act = true ∨ drxPtmActive x.m x.act.name = true) ∧ x.touches drxPtmTimers = true
  demands x := x.keepsTo drxPtmTimers (drxOpenTrip x.m (drxMulticastNeed x.m x.act)).1 (drxOpenTrip x.m (drxMulticastNeed x.m x.act)).2 = true
  respected := answer _ (drxPdcch "G-RNTI 1" "PCell" "PCell HARQ 3" [drxDl]) [starts drxRttPtm "PCell HARQ 3" drxAfterFeedback, starts drxRttDl "PCell HARQ 3" drxAfterFeedback]
    { facts := [configured drxPtmParam [40, 0] "G-RNTI 1", multicastMtch "G-RNTI 1", configured drxCfrMulticast [] "PCell"], timers := [(drxOnDurationPtm, "G-RNTI 1")] }
  broken := answer _ (drxPdcch "G-RNTI 1" "PCell" "PCell HARQ 3" [drxDl]) [starts drxRttPtm "PCell HARQ 3" drxAfterFeedback]
    { facts := [configured drxPtmParam [40, 0] "G-RNTI 1", multicastMtch "G-RNTI 1", configured drxCfrMulticast [] "PCell", feedbackDisabledFor "G-RNTI 1"], timers := [(drxOnDurationPtm, "G-RNTI 1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxMulticastReceived.watch : Watch drxMulticastReceived where read := look (answering _ isMulticastReception)

def drxWithoutNeed {k : String} (x : Answer k) : List Act :=
  if !drxIsDl x.act then [] else let r := drxPtmRnti x.m x.act
  drxStop x.m drxRetxDl x.act.about ++ (if x.m.is (feedbackDisabledFor r) then [] else drxUnicastTrip x.m x.act r)

/-- With DRX but no multicast DRX for a G-RNTI or G-CS-RNTI, and cfr-ConfigMulticast for an active BWP, a PDCCH that indicates a multicast transmission, or a MAC PDU in a configured downlink multicast assignment, stops drx-RetransmissionTimerDL of the HARQ process.
With HARQ feedback for multicast enabled in the ack-nack reporting mode, and CS-RNTI configured unless a PDCCH for a G-RNTI brought the transmission, drx-HARQ-RTT-TimerDL of the process runs from the first symbol after the transmission carrying the feedback;
on a non-terrestrial network, for a UE that supports harq-RTT-TimerDL-ForNTN-MulticastMBS-r17, HARQ-RTT-TimerDL-NTN runs instead, set to drx-HARQ-RTT-TimerDL plus the latest UE-gNB RTT. In the other cases neither starts. -/
abbrev drxMulticastWithoutDrx : Rule (Answer "drxMulticastWithoutDrx") where
  sources := [⟨"38.321", "5.7b"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := drxMulticastRnti x.m (drxPtmRnti x.m x.act) = true ∧ drxPtmOn x.m (drxPtmRnti x.m x.act) = false ∧ drxCfr x.m = true ∧ drxOn x.m = true ∧ x.touches (drxDlTimers.take 5) = true
  demands x := x.keepsTo (drxDlTimers.take 5) (drxOpenTrip x.m (drxWithoutNeed x)).1 (drxOpenTrip x.m (drxWithoutNeed x)).2 = true
  respected := answer _ (drxPdcch "G-RNTI 1" "PCell" "PCell HARQ 3" [drxDl]) [starts drxRttDl "PCell HARQ 3" drxAfterFeedback] { facts := [configured drxLongParam [40, 0], multicastMtch "G-RNTI 1", configured drxCfrMulticast [] "PCell"] }
  broken := answer _ (drxPdcch "G-CS-RNTI 1" "PCell" "PCell HARQ 3" [drxDl]) [starts drxRttDl "PCell HARQ 3" drxAfterFeedback] { facts := [configured drxLongParam [40, 0], configured drxCfrMulticast [] "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def drxMulticastWithoutDrx.watch : Watch drxMulticastWithoutDrx where read := look (answering _ isMulticastReception)

end FiveG.Mac
