import FiveG.Mac.Reset

/-! Unknown, unforeseen and erroneous data (38.321 5.13), measurement gaps (5.14) and data inactivity (5.19). The SL-SCH paragraphs of 5.13 come with the sidelink slice.

## How a course says it

* A MAC PDU to disassemble is the cause `demuxPdu via lcids`, its LCID or eLCID values in order. An LCID that is reserved or that the entity does not support is the fact `lcidUnknown n`; one of a suspended RB, `lcidSuspended n`; one that is configured, `lcidConfigured n`.
* A Serving Cell inside an activated measurement gap of its frequency range that lower layers did not cancel has the fact `inGap cell` for the time of the gap. What the entity sends on it is `transmits kind cell`; what it monitors, `monitors what cell`; what it receives on its DL-SCH, the cause `receivesTb cell process via`.
* The logical channel type of an LCID or of a logical channel is the fact `channelType key type`. A MAC SDU received is the deed `indicates upper macSdu "" [lcid]`; one transmitted, the deed `serves lc bytes round`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Erroneous data (5.13) -/

def lcidUnknown (n : Int) : Act := fact "an LCID or eLCID value reserved or not supported" "" (toString n)
def lcidSuspended (n : Int) : Act := fact "an LCID or eLCID value of a suspended RB" "" (toString n)
def unknownLcid (m : Memory) (n : Int) : Bool := m.is (lcidUnknown n)
def badLcid (m : Memory) (n : Int) : Bool := !m.has "LCID" (toString n) || m.is (lcidSuspended n)

def readDemuxAnswer (kind : String) := look (answering kind (causeIs "receives a MAC PDU to demultiplex"))

/-- The values from the first reserved or unsupported one to the end. -/
def fromUnknown (m : Memory) (l : List Int) : List Int := l.dropWhile fun n => !unknownLcid m n

/-- A MAC PDU for the C-RNTI, the CS-RNTI, a G-RNTI or a G-CS-RNTI, or by a configured downlink assignment, with a reserved LCID or eLCID value or one that the entity does not support: at least the subPDU with this value and all subPDUs after it are discarded, and none of their MAC SDUs reaches upper layers. -/
abbrev unknownLcidDiscard : Rule (Answer "erroneousUnknown") where
  sources := [⟨"38.321", "5.13"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.act.name == cRnti || x.act.name == csRnti || isGRnti x.act.name || isGCsRnti x.act.name || x.act.name == configuredUnicast || x.act.name == configuredMulticast) = true
  demands x := ∀ n ∈ fromUnknown x.m x.act.numbers, x.fulfils (discardsSubPdu n) = true ∧ x.does (indicates upper macSdu "" [n]) = false
  respected := answer _ (demuxPdu cRnti [4, 63, 5]) [discardsSubPdu 63, discardsSubPdu 5] { facts := [lcidConfigured 4, lcidConfigured 5, lcidUnknown 63] }
  broken := answer _ (demuxPdu cRnti [4, 63, 5]) [discardsSubPdu 63, indicates upper macSdu "" [5]] { facts := [lcidConfigured 4, lcidConfigured 5, lcidUnknown 63] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unknownLcidDiscard.watch : Watch unknownLcidDiscard where read := readDemuxAnswer "erroneousUnknown"

/-- A MAC PDU for the C-RNTI or the CS-RNTI, for a G-RNTI in RRC_INACTIVE (MBS multicast), or by a configured downlink assignment, with an LCID or eLCID value that is not configured or that belongs to a suspended RB: at least the subPDU with this value is discarded, and its MAC SDU does not reach upper layers. -/
abbrev unconfiguredLcidDiscard : Rule (Answer "erroneousUnconfigured") where
  sources := [⟨"38.321", "5.13"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.act.name == cRnti || x.act.name == csRnti || (isGRnti x.act.name && x.m.is rrcInactive) || x.act.name == configuredUnicast || x.act.name == configuredMulticast) = true
  demands x := ∀ n ∈ x.act.numbers, badLcid x.m n = true → x.fulfils (discardsSubPdu n) = true ∧ x.does (indicates upper macSdu "" [n]) = false
  respected := answer _ (demuxPdu cRnti [4, 9]) [discardsSubPdu 9, indicates upper macSdu "" [4]] { facts := [lcidConfigured 4, lcidConfigured 9, lcidSuspended 9] }
  broken := answer _ (demuxPdu cRnti [4, 9]) [indicates upper macSdu "" [4], indicates upper macSdu "" [9]] { facts := [lcidConfigured 4, lcidConfigured 9, lcidSuspended 9] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unconfiguredLcidDiscard.watch : Watch unconfiguredLcidDiscard where read := readDemuxAnswer "erroneousUnconfigured"

/-! ## Measurement gaps (5.14) -/

def inGap (c : String) : Act := fact "inside an activated measurement gap not cancelled by lower layers" "" c
def ulSch := "UL-SCH"
/-- The LP-WUS that the entity monitors, `monitors lpWus cell`.
Differs: FiveG.NrIdle.wakeUpChannel, the same signal named for the MAC entity, whose vocabulary does not import that of idle mode -/
def lpWus := "LP-WUS"
/-- CSI for LTM, or for a reconfiguration with sync, sent in the MSGA payload (38.214 5.2.4a). -/
def csiInMsgA := "CSI report for LTM or reconfiguration with sync in the MSGA payload"
/-- What is not sent on a cell in a gap: HARQ feedback, SR, CSI, SRS, UL-SCH. -/
def gapSilent : List String :=
  [drxFeedbackTx, srWord, "CSI", drxSpCsiPusch, drxSpCsiPucch, drxL1Csi, drxOtherCsi, drxAperiodicCsi, drxModeAIndication, drxModeAReport, drxModeBIndication, drxModeBReport, csiOnBwp,
   srs, drxPeriodicSrs, drxSpSrs, drxAperiodicSrs, ulSch, pusch]
/-- What may be sent all the same: Msg3, the MSGA payload, and the CSI of LTM or reconfiguration with sync in the MSGA payload. -/
def gapAllowed : List String := [msg3, msgAPayload, csiInMsgA]

/-- The downlink of the cell stays open in a gap: ra-ResponseWindow, ra-ContentionResolutionTimer or msgB-ResponseWindow runs, or a RACH-less LTM cell switch or a RACH-less handover is ongoing. -/
def gapListens (m : Memory) : Bool :=
  m.runs raResponseWindow || m.runs contentionResolutionTimer || m.runs msgBResponseWindow || m.is rachLessLtmOngoing || m.is rachLessHoOngoing

/-- An act on a cell in a gap, with whether 5.14 forbids it.
From: 38.321 5.14
Differs: FiveG.Mac.DeactivatedUse, an act on an SCell that 5.9 judges by whether the SCell is deactivated, where this one is judged by the measurement gap of the cell -/
structure GapUse where
  what : Act
  forbidden : Bool
deriving DecidableEq

def gapUses (s : Step) (_ : List Step) : List GapUse :=
  let m := s.before
  if s.saying == .deed && s.act.verb == "transmits" && m.is (inGap s.act.about) then [⟨s.act, gapSilent.contains s.act.name && !gapAllowed.contains s.act.name⟩]
  else if s.saying == .deed && s.act.verb == "reports" && m.is (inGap s.act.about) then [⟨s.act, s.act.name == srs || s.act.name == "CSI"⟩]
  else if s.saying == .deed && s.act.verb == "monitors" && m.is (inGap s.act.about) then [⟨s.act, s.act.name == lpWus || (s.act.name.startsWith "PDCCH" && !gapListens m)⟩]
  else if s.saying == .cause && s.act.verb == "receives a transport block" && m.is (inGap s.act.value) then [⟨s.act, !gapListens m⟩]
  else []

/-- On a Serving Cell inside an activated measurement gap of its frequency range that lower layers did not cancel, the entity sends no HARQ feedback and no SR, no CSI except the CSI of LTM or reconfiguration with sync in the MSGA payload, reports no SRS, sends nothing on UL-SCH but Msg3 or the MSGA payload, and does not monitor the LP-WUS;
unless ra-ResponseWindow, ra-ContentionResolutionTimer or msgB-ResponseWindow runs or a RACH-less LTM cell switch or RACH-less handover is ongoing, it neither monitors the PDCCH nor receives on the DL-SCH. -/
abbrev gapSilence : Rule GapUse where
  sources := [⟨"38.321", "5.14"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.forbidden = false
  respected := ⟨transmits msg3 "PCell", false⟩
  broken := ⟨transmits srs "PCell", true⟩
  respected_ok := by decide
  broken_ok := by decide
def gapSilence.watch : Watch gapSilence where read := look gapUses

/-- The RNTIs whose PDCCH the Random Access procedure, a RACH-less cell switch or handover, and DRX have the entity monitor while the downlink stays open: RA-RNTI and MSGB-RNTI in their windows, TEMPORARY_C-RNTI and C-RNTI during contention resolution, C-RNTI for a RACH-less LTM cell switch or handover. -/
def gapRntis (m : Memory) : List String :=
  (if m.runs raResponseWindow then [raRnti] else []) ++ (if m.runs msgBResponseWindow then [msgbRnti] else [])
  ++ (if m.runs contentionResolutionTimer then [tcRnti, cRnti] else []) ++ (if m.is rachLessLtmOngoing || m.is rachLessHoOngoing then [cRnti] else [])

/-- In a measurement gap, while ra-ResponseWindow, ra-ContentionResolutionTimer or msgB-ResponseWindow runs or a RACH-less LTM cell switch or handover is ongoing, the PDCCH is monitored as 5.1.4, 5.1.4a, 5.1.5 and 5.7 say: at a complete PDCCH occasion on the cell for an RNTI that these steps watch, the entity monitors it. -/
abbrev gapListening : Rule (Answer "gapListening") where
  sources := [⟨"38.321", "5.14"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (inGap x.act.about) = true ∧ x.act.numbers.head? = some 1 ∧ (gapRntis x.m).contains x.act.name = true
  demands x := x.does (monitors (drxPdcchFor x.act.name) x.act.about) = true
  respected := answer _ (drxPdcchOccasion raRnti "PCell") [monitors (drxPdcchFor raRnti) "PCell"] { facts := [inGap "PCell"], timers := [(raResponseWindow, "")] }
  broken := answer _ (drxPdcchOccasion raRnti "PCell") [] { facts := [inGap "PCell"], timers := [(raResponseWindow, "")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gapListening.watch : Watch gapListening where read := look (answering _ (causeIs "reaches a PDCCH occasion"))

/-! ## Data inactivity (5.19) -/

def channelType (key kind : String) : Act := fact "of the logical channel type" kind key
def dtch := "DTCH"
def dcch := "DCCH"
def ccch := "CCCH"
def multicastMtchType := "multicast MTCH"
def dataInactivityExpiryWord := "expiry of the dataInactivityTimer"

/-- The MAC SDU that a deed carries, with its key: received, of DTCH, DCCH, CCCH or multicast MTCH; transmitted, of DTCH or DCCH. -/
def activeSdu (m : Memory) (a : Act) : Bool :=
  let typed := fun (key : String) (kinds : List String) => kinds.any fun k => m.is (channelType key k)
  (a.verb == "indicates" && a.value == upper && a.name == macSdu && (a.numbers.any fun n => typed (toString n) [dtch, dcch, ccch, multicastMtchType]))
  || (a.verb == "includes in the MAC PDU" && a.name == macSdu && typed a.about [dtch, dcch])

/-- With dataInactivityTimer configured, the UE starts or restarts it when a MAC entity receives a MAC SDU of a DTCH, DCCH, CCCH or multicast MTCH logical channel, or transmits a MAC SDU of a DTCH or DCCH logical channel. -/
abbrev dataInactivityRestart : Rule (Answer "dataInactivityRestart") where
  sources := [⟨"38.321", "5.19"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.m.has dataInactivityTimer = true
  demands x := x.fulfils (starts dataInactivityTimer) = true
  respected := answer _ (serves "LCH1" 100 1) [starts dataInactivityTimer] { facts := [configured dataInactivityTimer [10], channelType "LCH1" dtch] }
  broken := answer _ (serves "LCH1" 100 1) [] { facts := [configured dataInactivityTimer [10], channelType "LCH1" dtch] } [starts dataInactivityTimer]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataInactivityRestart.watch : Watch dataInactivityRestart where read := look (answering _ fun s => s.saying == .deed && activeSdu s.before s.act)

/-- When dataInactivityTimer expires, the UE tells upper layers. -/
abbrev dataInactivityExpiry : Rule (Answer "dataInactivityExpiryWord") where
  sources := [⟨"38.321", "5.19"⟩]
  strength := .must
  actors := ["UE"]
  applies x := True
  demands x := x.does (indicates upper dataInactivityExpiryWord) = true
  respected := answer _ (expires dataInactivityTimer) [indicates upper dataInactivityExpiryWord]
  broken := answer _ (expires dataInactivityTimer) []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataInactivityExpiry.watch : Watch dataInactivityExpiry where read := look (answering _ fun s => s.saying == .cause && s.act == expires dataInactivityTimer)

end FiveG.Mac
