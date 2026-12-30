import FiveG.Mac.Response

/-! Contention resolution (38.321 5.1.5) and the completion of the Random Access procedure (5.1.6). -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-- Msg3 as the entity transmits it: `transmits msg3 cell`, for an initial transmission or a HARQ retransmission. -/
def msg3 := "Msg3"
/-- The Msg3 transmission is scheduled with PUSCH repetition Type A. -/
def repetitionTypeA := fact "Msg3 scheduled with PUSCH repetition Type A"
/-- Where ra-ContentionResolutionTimer (re)starts, as `starts contentionResolutionTimer "" reference`. -/
def afterRepetitionsRtt := "first symbol after the end of all repetitions plus the UE-gNB RTT"
def afterRepetitions := "first symbol after the end of all repetitions"
def afterMsg3Rtt := "first symbol after the end of the Msg3 transmission plus the UE-gNB RTT"
def afterMsg3 := "first symbol after the end of the Msg3 transmission"
def forPdcch := "PDCCH"
/-- What the entity discards at completion, and must keep. -/
def cfResources := "explicitly signalled contention-free Random Access Resources"
def cfBfrResources := "contention-free Random Access Resources of 4-step RA type for beam failure recovery request"
def dapsDone := "successful completion of the Random Access procedure"
def ltmDone := "successful completion of the LTM cell switch"

/-- A Msg3 transmission and the start of ra-ContentionResolutionTimer.
From: 38.321 5.1.5 -/
structure CrStart where
  typeA : Bool := false
  ntn : Bool := false
  started : Option String := none
  monitored : Option Bool := none
deriving DecidableEq

def CrStart.expected (x : CrStart) : String :=
  if x.typeA then (if x.ntn then afterRepetitionsRtt else afterRepetitions) else if x.ntn then afterMsg3Rtt else afterMsg3

def crStarts (s : Step) (r : List Step) : List CrStart :=
  if !s.isDeed "transmits" msg3 then [] else
  let m := s.before; let r := sameCause r
  [{ typeA := m.is repetitionTypeA, ntn := m.is (nonTerrestrial s.act.about), started := ((deedsAfter r).find? fun (a, d) => d && a.verb == "starts" && a.name == contentionResolutionTimer).map (·.1.value),
     monitored := saidAfter r "monitors" forPdcch }]

/-- Once Msg3 is transmitted, initially or again, ra-ContentionResolutionTimer starts or restarts in the first symbol after its end, after the end of all repetitions when it is scheduled with PUSCH repetition Type A, plus the UE-gNB RTT on a non-terrestrial network; the PDCCH is monitored while it runs. -/
abbrev contentionTimerStart : Rule CrStart where
  sources := [⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.started.isSome ∨ x.monitored.isSome
  demands x := x.started = some x.expected ∧ x.monitored ≠ some false
  respected := { started := some afterMsg3, monitored := some true }
  broken := { started := some afterMsg3Rtt, monitored := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contentionTimerStart.watch : Watch contentionTimerStart where read := look crStarts

/-- What came while ra-ContentionResolutionTimer ran, or its expiry.
From: 38.321 5.1.5 -/
inductive CrCause where
  | pdcchCRnti
  | pduTcRnti
  | largeBandwidth
  | expiry
deriving DecidableEq

/-- One event of contention resolution and what the entity did. `cRntiInMsg3`, `ccchInMsg3`, `ccchNumber`; `bfr`: for SpCell beam failure recovery of one or both BFD-RS sets; `order`: by a PDCCH order; `sdtBfr`; `selfOrRrc`: by the MAC entity itself or by RRC; `newUplink`;
`identity`: the UE Contention Resolution Identity of the MAC PDU, if it has one; `si`; `eRedCap`; `ntn`; `retx`: a PDCCH to TEMPORARY_C-RNTI with a grant for a Msg3 retransmission came since the timer started; `tcValue`: TEMPORARY_C-RNTI.
What it did: `success`, `stopped`, `tcDiscarded`, `completed`, `finished`, `ack`, `cRntiSet`, `pduDiscarded`.
From: 38.321 5.1.5 -/
structure CrEvent where
  cause : CrCause := .pdcchCRnti
  cRntiInMsg3 : Bool := false
  ccchInMsg3 : Bool := false
  ccchNumber : Option Int := none
  bfr : Bool := false
  order : Bool := false
  sdtBfr : Bool := false
  selfOrRrc : Bool := false
  newUplink : Bool := false
  identity : Option Int := none
  si : Bool := false
  eRedCap : Bool := false
  ntn : Bool := false
  retx : Bool := false
  tcValue : Option Int := none
  success : Option Bool := none
  stopped : Option Bool := none
  tcDiscarded : Option Bool := none
  completed : Option Bool := none
  finished : Option Bool := none
  ack : List String := []
  cRntiSet : Option Int := none
  pduDiscarded : Option Bool := none
deriving DecidableEq

def CrEvent.byCRnti (x : CrEvent) : Bool := x.bfr || x.order || x.sdtBfr || (x.selfOrRrc && x.newUplink)
def CrEvent.matches (x : CrEvent) : Bool := x.identity.isSome && x.identity == x.ccchNumber

def crEvents (s : Step) (r : List Step) : List CrEvent :=
  let m := s.before
  if !m.ongoing || s.saying != .cause || !m.runs contentionResolutionTimer && !(s.act.verb == "expires" && s.act.name == contentionResolutionTimer) then [] else
  let cRntiIn := m.procedure.any fun a => a.verb == "indicates" && a.value == mux && a.name == cRntiCe
  let ccchIn := m.isFor forCcch
  let cause : Option CrCause :=
    if s.act.verb == "expires" && s.act.name == contentionResolutionTimer then some .expiry
    else if s.act.verb == "receives a PDCCH" && s.act.name == cRnti && s.act.about == m.raCell && cRntiIn then some .pdcchCRnti
    else if s.act.verb == "receives a MAC PDU" && !cRntiIn && ccchIn && (m.lastPdcch.any fun p => p.name == tcRnti) then some .pduTcRnti
    else if s.act == notified largeBandwidth && !cRntiIn && ccchIn && (m.lastPdcch.any fun p => p.name == tcRnti) then some .largeBandwidth
    else none
  match cause with
  | none => []
  | some c =>
    let r := sameCause r
    let verdict := fun (thing v : String) => doneAfter r fun a => a.verb == "considers" && a.name == thing && a.value == v
    [{ cause := c, cRntiInMsg3 := cRntiIn, ccchInMsg3 := ccchIn, ccchNumber := m.knows "CCCH SDU", bfr := m.isFor forSpCellBfr || m.isFor forBothBfdSets, order := m.isFor byPdcchOrder, sdtBfr := m.isFor forSdtBfr,
       selfOrRrc := m.isFor bySelf || m.isFor byRrc, newUplink := s.act.verb == "receives a PDCCH" && s.act.numbers.head? == some 1,
       identity := ((subPdus (if s.act.verb == "receives a MAC PDU" then s.act.numbers else [])).find? (·.1 == 5)).map (·.2.1), si := m.isFor forSiRequest, eRedCap := m.is (applicable eRedCap),
       ntn := m.is (nonTerrestrial m.raCell), retx := m.retxSinceCr, tcValue := m.number temporaryCRnti,
       success := (verdict contentionResolution successful).or ((verdict contentionResolution notSuccessful).map (!·)), stopped := saidAfter r "stops" contentionResolutionTimer,
       tcDiscarded := saidAfter r "discards" temporaryCRnti, completed := verdict raProcedure successfully, finished := saidAfter r finishesDemultiplexing.verb finishesDemultiplexing.name,
       ack := ((deedsAfter r).filter fun (a, d) => d && a.verb == "indicates" && a.value == upper && a.name == siAck).map (·.1.name), cRntiSet := numberAfter r cRntiVariable,
       pduDiscarded := saidAfter r "discards" "MAC PDU" }]

def goodCr : CrEvent := { cRntiInMsg3 := true, selfOrRrc := true, newUplink := true, success := some true, stopped := some true, tcDiscarded := some true, completed := some true }

/-- After a Msg3 with a C-RNTI MAC CE, a PDCCH of the SpCell addressed to the C-RNTI resolves the contention for SpCell beam failure recovery (one or both BFD-RS sets), a PDCCH order, SDT beam failure recovery, and, for a procedure of the MAC entity itself or of RRC, when it has a UL grant for a new transmission:
then ra-ContentionResolutionTimer stops, TEMPORARY_C-RNTI is discarded and the procedure is successfully completed. Otherwise the contention is not resolved by it. -/
abbrev resolvedByCRnti : Rule CrEvent where
  sources := [⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.cause = .pdcchCRnti ∧ (x.byCRnti = true ∨ x.success.isSome ∨ x.completed.isSome)
  demands x := if x.byCRnti then x.success ≠ some false ∧ x.stopped ≠ some false ∧ x.tcDiscarded ≠ some false ∧ x.completed ≠ some false else x.success ≠ some true ∧ x.completed ≠ some true
  respected := goodCr
  broken := { goodCr with newUplink := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resolvedByCRnti.watch : Watch resolvedByCRnti where read := look crEvents

/-- After a Msg3 with a CCCH SDU, a MAC PDU decoded after a PDCCH addressed to TEMPORARY_C-RNTI stops ra-ContentionResolutionTimer. When its UE Contention Resolution Identity MAC CE matches the CCCH SDU, the contention is resolved, the disassembly and demultiplexing ends,
upper layers get the acknowledgement of an SI request or else C-RNTI takes the value of TEMPORARY_C-RNTI, TEMPORARY_C-RNTI is discarded and the procedure is successfully completed; otherwise TEMPORARY_C-RNTI is discarded, the contention is not resolved and the MAC PDU is discarded. -/
abbrev resolvedByIdentity : Rule CrEvent where
  sources := [⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.cause = .pduTcRnti
  demands x := x.stopped ≠ some false ∧ x.tcDiscarded ≠ some false ∧
    (if x.matches then x.success ≠ some false ∧ x.finished ≠ some false ∧ x.completed ≠ some false ∧ (if x.si then x.ack = [siAck] else x.ack = [] ∧ ∀ v ∈ x.cRntiSet, x.tcValue = some v)
     else x.success ≠ some true ∧ x.completed ≠ some true ∧ x.pduDiscarded ≠ some false ∧ x.ack = [])
  respected := { goodCr with cause := .pduTcRnti, cRntiInMsg3 := false, ccchInMsg3 := true, ccchNumber := some 7, identity := some 7, tcValue := some 4660, cRntiSet := some 4660, finished := some true }
  broken := { goodCr with cause := .pduTcRnti, cRntiInMsg3 := false, ccchInMsg3 := true, ccchNumber := some 7, identity := some 8, tcValue := some 4660, cRntiSet := some 4660, finished := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def resolvedByIdentity.watch : Watch resolvedByIdentity where read := look crEvents

/-- For an eRedCap UE, when lower layers find the PDSCH scheduled after a PDCCH to TEMPORARY_C-RNTI wider than it can receive or process per slot: ra-ContentionResolutionTimer stops, TEMPORARY_C-RNTI is discarded and the contention is not resolved. -/
abbrev tooWidePdsch : Rule CrEvent where
  sources := [⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.cause = .largeBandwidth ∧ x.eRedCap = true
  demands x := x.stopped ≠ some false ∧ x.tcDiscarded ≠ some false ∧ x.success ≠ some true ∧ x.completed ≠ some true
  respected := { goodCr with cause := .largeBandwidth, eRedCap := true, cRntiInMsg3 := false, ccchInMsg3 := true, success := some false, completed := none }
  broken := { goodCr with cause := .largeBandwidth, eRedCap := true, cRntiInMsg3 := false, ccchInMsg3 := true, success := some false, completed := none, stopped := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tooWidePdsch.watch : Watch tooWidePdsch where read := look crEvents

/-- When ra-ContentionResolutionTimer expires, TEMPORARY_C-RNTI is discarded and the contention is not resolved; on a non-terrestrial network, only when no PDCCH to TEMPORARY_C-RNTI with a grant for a Msg3 retransmission came since the timer started:
when one came, TEMPORARY_C-RNTI is not discarded and the contention is not considered not successful at that expiry. -/
abbrev contentionTimerExpiry : Rule CrEvent where
  sources := [⟨"38.321", "5.1.5"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.cause = .expiry
  demands x := if x.ntn = true ∧ x.retx = true then x.tcDiscarded ≠ some true ∧ x.success ≠ some false else x.tcDiscarded ≠ some false ∧ x.success ≠ some true ∧ x.completed ≠ some true
  respected := { goodCr with cause := .expiry, success := some false, completed := none }
  broken := { goodCr with cause := .expiry, success := some true, completed := none }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def contentionTimerExpiry.watch : Watch contentionTimerExpiry where read := look crEvents

/-! ## Completion (5.1.6) -/

/-- The completion of a procedure and what follows. `verdict`; `daps`, `ltm`: initiated for DAPS handover, for LTM cell switch.
`discarded`, `keptBfr`: it discarded the explicitly signalled contention-free resources, and not those of 4-step RA type for beam failure recovery request; `flushed3`, `flushedA`; `indicated`: what it told upper layers of the completion.
From: 38.321 5.1.6 -/
structure Completion where
  verdict : String
  daps : Bool := false
  ltm : Bool := false
  discarded : Option Bool := none
  keptBfr : Bool := true
  flushed3 : Option Bool := none
  flushedA : Option Bool := none
  indicated : List String := []
deriving DecidableEq

def completions (s : Step) (r : List Step) : List Completion :=
  if !(s.isDeed "considers" raProcedure && (s.act.value == successfully || s.act.value == unsuccessfully || s.act.value == completed)) then [] else
  let m := s.before; let r := sameCause r
  [{ verdict := s.act.value, daps := m.isFor forDapsHandover, ltm := m.isFor forLtmCellSwitch, discarded := saidAfter r "discards" cfResources, keptBfr := !didAfter r "discards" cfBfrResources,
     flushed3 := saidAfter r "flushes" msg3Harq, flushedA := saidAfter r "flushes" msgAHarq,
     indicated := ((deedsAfter r).filter fun (a, d) => d && a.verb == "indicates" && a.value == upper && (a.name == dapsDone || a.name == ltmDone)).map (·.1.name) }]

def goodCompletion : Completion := { verdict := successfully, discarded := some true, flushed3 := some true, flushedA := some true }

/-- Upon completion, the explicitly signalled contention-free resources of both RA types are discarded, except those of 4-step RA type for beam failure recovery request, and the HARQ buffers of the Msg3 buffer and of the MSGA buffer are flushed. -/
abbrev completionCleanup : Rule Completion where
  sources := [⟨"38.321", "5.1.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.discarded.isSome ∨ x.flushed3.isSome ∨ x.flushedA.isSome ∨ x.keptBfr = false
  demands x := x.discarded ≠ some false ∧ x.keptBfr = true ∧ x.flushed3 ≠ some false ∧ x.flushedA ≠ some false
  respected := goodCompletion
  broken := { goodCompletion with keptBfr := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completionCleanup.watch : Watch completionCleanup where read := look completions

/-- Upon successful completion, upper layers are told of it for a procedure initiated for DAPS handover (by the target MAC entity), and of the successful LTM cell switch for one initiated for LTM cell switch; nothing of the kind otherwise. -/
abbrev completionIndications : Rule Completion where
  sources := [⟨"38.321", "5.1.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.indicated = (if x.verdict = successfully ∧ x.daps = true then [dapsDone] else []) ++ (if x.verdict = successfully ∧ x.ltm = true then [ltmDone] else [])
  respected := goodCompletion
  broken := { goodCompletion with indicated := [ltmDone] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completionIndications.watch : Watch completionIndications where read := look completions

end FiveG.Mac
