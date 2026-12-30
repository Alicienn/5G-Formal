import FiveG.Mac.Failure

/-! The reception of a Random Access Response (38.321 5.1.4), and of an MSGB with contention resolution in 2-step RA type (5.1.4a). -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Names -/

/-- Where a response window starts, as `starts window "" (windowAt config reference)`: the configuration it comes from, and the PDCCH occasion; msgB-ResponseWindow has only the occasion. -/
def windowAt (config reference : String) : String := config ++ ": " ++ reference
def bfrConfig := "BeamFailureRecoveryConfig"
def commonConfig := "RACH-ConfigCommon"
def sib1Config := "RACH-ConfigSIB1"
def atOccasion := "at the PDCCH occasion"
def firstAfterEnd := "at the first PDCCH occasion from the end of the transmission"
def atAfterRepetitions := "at the PDCCH occasion from the end of all repetitions"
def firstAfterRepetitions := "at the first PDCCH occasion from the end of all repetitions"
/-- What the entity monitors. -/
def forRaRnti := "PDCCH of the SpCell for RA-RNTI"
def forRecovery := "PDCCH on recoverySearchSpaceId for C-RNTI"
def forMsgbRnti := "PDCCH of the SpCell for MSGB-RNTI"
def forCRnti := "PDCCH of the SpCell for C-RNTI"
/-- What the entity tells upper and lower layers. -/
def siAck := "acknowledgement for SI request"
def sib1Ack := "acknowledgement for SIB1 request"
def powerAndRamping := "target power and power ramping"
def ulGrant := "UL grant"
def successRarFields := "TPC, PUCCH resource Indicator, ChannelAccess-CPext and HARQ feedback Timing Indicator"
/-- The UL grant of the RAR puts the PUSCH in SBFD symbols. -/
def sbfdGrant := fact "UL grant in SBFD symbols"
/-- The CCCH SDU transmitted in Msg3 or in the MSGA, as a number. -/
def ccchSdu (n : Int) : Act := known "CCCH SDU" n
/-- The entity processes a Timing Advance Command as clause 5.2 says: `processes tac`. -/
def processes (tac : Int) (tag : String := "") : Act := { verb := "processes", name := "Timing Advance Command", about := tag, numbers := [tac] }

/-- Backoff Parameter values, in ms, by index (38.321 Table 7.2-1); `none` for the reserved ones. -/
def backoffValue (i : Int) : Option Int := if i < 0 then none else ([5, 10, 20, 30, 40, 60, 80, 120, 160, 240, 320, 480, 960, 1920] : List Int)[i.toNat]?

def subPdus : List Int → List (Int × Int × Int × Int)
  | k :: a :: b :: c :: rest => (k, a, b, c) :: subPdus rest
  | _ => []

/-! ## The response window -/

/-- A preamble or MSGA just transmitted, and what the entity did for its response. `two`; `bfr`: a contention-free preamble for beam failure recovery request; `ntn`: on a non-terrestrial network; `repeated`: with repetitions; `sib1`: for SIB1 request; `ltmOrder`.
`started`: the window started, its configuration and occasion; `monitors`: what the entity monitors; `cRntiInMsgA`: a C-RNTI MAC CE was included in the MSGA.
From: 38.321 5.1.4, 38.321 5.1.4a -/
structure WindowStart where
  two : Bool := false
  bfr : Bool := false
  ntn : Bool := false
  repeated : Bool := false
  sib1 : Bool := false
  ltmOrder : Bool := false
  started : Option (String × String) := none
  monitors : List String := []
  saidMonitors : Bool := false
  cRntiInMsgA : Bool := false
deriving DecidableEq

/-- The window, its configuration and its starting occasion that the text gives. -/
def WindowStart.expected (x : WindowStart) : String × String :=
  if x.two then (msgBResponseWindow, atOccasion)
  else if x.bfr then (raResponseWindow, windowAt bfrConfig (if x.ntn then atOccasion else firstAfterEnd))
  else if x.ntn then (raResponseWindow, windowAt commonConfig (if x.repeated then atAfterRepetitions else atOccasion))
  else if x.repeated then (raResponseWindow, windowAt commonConfig firstAfterRepetitions)
  else if x.sib1 then (raResponseWindow, windowAt sib1Config firstAfterEnd)
  else (raResponseWindow, windowAt commonConfig firstAfterEnd)

def WindowStart.toMonitor (x : WindowStart) : List String :=
  if x.two then forMsgbRnti :: (if x.cRntiInMsgA then [forCRnti] else []) else if x.bfr then [forRecovery] else [forRaRnti]

def windowStarts (s : Step) (r : List Step) : List WindowStart :=
  if !(s.isDeed "instructs the physical layer" transmitPreambleName || s.isDeed "instructs the physical layer" transmitMsgAName) then [] else
  let m := s.before; let r := sameCause r
  let two := s.act.name == transmitMsgAName
  let cb := (m.value preambleIndex).any (·.value == cbPreamble)
  let st := (r.find? fun y => y.isDeed "starts" raResponseWindow || y.isDeed "starts" msgBResponseWindow).map fun y => (y.act.name, y.act.value)
  let mons := (r.filter fun y => y.isDeed "monitors").map (·.act.name)
  let cur := (m.selected resourceSet).bind fun a => m.sets.find? (·.name == a.value)
  [{ two, bfr := !two && !cb && m.isFor forSpCellBfr && m.is bfrResources, ntn := m.is (nonTerrestrial m.raCell), repeated := cur.any (·.msg1), sib1 := m.isFor forSib1Request, ltmOrder := m.isFor forLtmCandidate,
     started := st, monitors := mons, saidMonitors := r.any fun y => y.saying == .omission && y.act.verb == "monitors", cRntiInMsgA := m.procedure.any fun a => a.verb == "indicates" && a.value == mux && a.name == cRntiCe }]

def goodWindow : WindowStart := { started := some (raResponseWindow, windowAt commonConfig firstAfterEnd), monitors := [forRaRnti] }

/-- Once the preamble is transmitted (except for a PDCCH order for an LTM candidate cell, which ends there), ra-ResponseWindow starts: that of BeamFailureRecoveryConfig after a contention-free preamble for beam failure recovery request, at the PDCCH occasion on a non-terrestrial network and at the first one after the transmission otherwise;
else that of RACH-ConfigCommon, at the PDCCH occasion on a non-terrestrial network (after all repetitions when repeated), at the first PDCCH occasion after all repetitions when repeated, that of RACH-ConfigSIB1 for SIB1 request, and else at the first PDCCH occasion after the transmission. The entity then monitors the PDCCH of recoverySearchSpaceId for its C-RNTI, or the PDCCH of the SpCell for RA-RNTI.
Once an MSGA is transmitted, msgB-ResponseWindow starts at the PDCCH occasion, and the entity monitors the PDCCH of the SpCell for MSGB-RNTI, and for C-RNTI when the MSGA had a C-RNTI MAC CE. -/
abbrev responseWindow : Rule WindowStart where
  sources := [⟨"38.321", "5.1.4"⟩, ⟨"38.321", "5.1.4a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.ltmOrder = false ∧ (x.started.isSome ∨ x.saidMonitors = true)
  demands x := x.started ≠ none ∧ (∀ s ∈ x.started, s = x.expected) ∧ (x.saidMonitors = true → ∀ w ∈ x.toMonitor, w ∈ x.monitors)
  respected := goodWindow
  broken := { goodWindow with started := some (raResponseWindow, windowAt sib1Config firstAfterEnd) }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def responseWindow.watch : Watch responseWindow where read := look windowStarts

/-! ## Responses -/

/-- What reached the entity while it waited for a response.
From: 38.321 5.1.4, 38.321 5.1.4a -/
inductive Reached where
  /-- a PDCCH on recoverySearchSpaceId -/
  | recovery
  /-- a Random Access Response -/
  | rar
  /-- a PDCCH addressed to the C-RNTI while waiting for an MSGB -/
  | msgBCRnti
  /-- a MAC PDU after a downlink assignment for the C-RNTI while waiting for an MSGB -/
  | msgBCRntiPdu
  /-- an MSGB -/
  | msgB
deriving DecidableEq

/-- One response and what the entity did. `index`: PREAMBLE_INDEX transmitted; `cb`: chosen among the contention-based preambles; `pdus`: the subPDUs; `onCell`, `toCRnti`, `newUplink`: of the PDCCH; `bfr`: a contention-free preamble for beam failure recovery request was transmitted.
`sib1`, `si`, `ccch`, `scaling`: SCALING_FACTOR_BI; `firstRar`: no Random Access Response was successful before in the procedure; `noPusch`: an SCell whose carrier has no pusch-Config; `sbfdGrant`; `single`, `singleTarget`, `dual`, `dualTarget`, `baseTarget`, `msgATarget`; `rampValue`: the ramping applied to the last preamble.
`cRntiInMsg`, `spCellBfr`, `bothSets`, `sdtBfr`, `cbra`, `twoSets`, `ptagRunning`, `cgSdtRunning`, `ccchNumber`: the CCCH SDU sent, `msg3Empty`.
What it did, `none` when the course does not say: `backoff`, `success`, `completed`, `ack`: what it acknowledged to upper layers, `processed`, `power`: what it indicated to lower layers, `grantIgnored`, `grantIndicated`, `tcRnti`, `cRntiSet`, `cRntiCe`, `bfrCe`, `enhancedCe`, `stored`, `msg3FromA`,
`stopped`, `finished`, `fields`, `harq`: HARQ feedback sent.
From: 38.321 5.1.4, 38.321 5.1.4a -/
structure Reception where
  kind : Reached := .rar
  index : Option Int := none
  cb : Bool := true
  pdus : List (Int × Int × Int × Int) := []
  onCell : Bool := true
  toCRnti : Bool := false
  newUplink : Bool := false
  bfr : Bool := false
  sib1 : Bool := false
  si : Bool := false
  ccch : Bool := false
  scaling : Option Int := none
  firstRar : Bool := true
  noPusch : Bool := false
  sbfdGrant : Bool := false
  single : Bool := false
  singleTarget : Option Int := none
  dual : Bool := false
  dualTarget : Option Int := none
  baseTarget : Option Int := none
  msgATarget : Option Int := none
  rampValue : Option Int := none
  cRntiInMsg : Bool := false
  spCellBfr : Bool := false
  bothSets : Bool := false
  sdtBfr : Bool := false
  cbra : Bool := false
  twoSets : Bool := false
  ptagRunning : Bool := false
  cgSdtRunning : Bool := false
  ccchNumber : Option Int := none
  msg3Empty : Bool := true
  backoff : Option Int := none
  success : Option Bool := none
  completed : Option Bool := none
  ack : List String := []
  processed : Option Bool := none
  power : Option (List Int) := none
  grantIgnored : Option Bool := none
  grantIndicated : Option Bool := none
  tcRnti : Option Int := none
  cRntiSet : Option Int := none
  cRntiCe : Option Bool := none
  bfrCe : Option Bool := none
  enhancedCe : Option Bool := none
  stored : Option Bool := none
  msg3FromA : Option Bool := none
  stopped : Option Bool := none
  finished : Option Bool := none
  fields : Option Bool := none
  harq : Bool := false
deriving DecidableEq

namespace Reception

def bi (x : Reception) : Option Int := (x.pdus.find? (·.1 == 0)).map (·.2.1)
/-- The subPDU addressed to the preamble transmitted: RAPID only, MAC RAR or fallbackRAR. -/
def matching (x : Reception) (k : Int) : Option (Int × Int × Int × Int) := x.pdus.find? fun p => p.1 == k && some p.2.1 == x.index
def successRar (x : Reception) : Option (Int × Int × Int × Int) := x.pdus.find? fun p => p.1 == 4 && some p.2.1 == x.ccchNumber
def absoluteTac (x : Reception) : Bool := x.pdus.any (·.1 == 6)

/-- PREAMBLE_BACKOFF the text gives: 0 for SIB1 request after a RAR, or without Backoff Indicator; else the value of the BI times SCALING_FACTOR_BI, in microseconds. -/
def expectedBackoff (x : Reception) : Option Int :=
  if x.kind == .rar && x.sib1 then some 0 else match x.bi with
  | none => some 0
  | some b => match backoffValue b, x.scaling with
    | some v, some s => some (v * 10 * s)
    | _, _ => none

/-- The power and ramping to indicate after a MAC RAR: in SBFD symbols, the sbfd single target if configured, else the base one, with sbfd-RACH-SingleConfig; the dual one with sbfd-RACH-DualConfig; else the base one. -/
def expectedPower (x : Reception) : Option (List Int) :=
  let t := if x.kind != .rar then x.msgATarget else if x.sbfdGrant && x.single then x.singleTarget.or x.baseTarget else if x.sbfdGrant && x.dual then x.dualTarget else x.baseTarget
  match t, x.rampValue with
  | some a, some b => some [a, b]
  | _, _ => none

end Reception

def receptionOf (s : Step) (kind : Reached) (r : List Step) : Reception :=
  let m := s.before; let r := sameCause r
  let p := if s.act.verb == "receives a PDCCH" then some s.act else m.lastPdcch
  let pdcchNumbers : List Int := ((p.map (·.numbers)).getD [])
  let cur := m.number rampingCounter; let step := m.number rampingStep
  let two := kind != .rar && kind != .recovery
  let rampValue := match cur, step with | some c, some st => some ((c - 1) * st + (if two then 0 else (m.number powerOffset2Step).getD 0 + (m.number powerOffsetRoType).getD 0)) | _, _ => none
  let ind := fun (to_ what : String) => some ((deedsAfter r).any fun (a, d) => d && a.verb == "indicates" && a.value == to_ && a.name == what)
  let verdict := fun (thing v : String) => doneAfter r fun a => a.verb == "considers" && a.name == thing && a.value == v
  { kind, index := m.lastSent.bind (·.index), cb := m.lastSent.any (·.contentionBased), pdus := if s.act.verb == "receives a MAC PDU" then subPdus s.act.numbers else [],
    onCell := (match p with | some a => a.about == m.raCell | none => false), toCRnti := (if s.act.verb == "receives a PDCCH" then s.act.name == cRnti else p.any (·.name == cRnti)),
    newUplink := (if s.act.verb == "receives a PDCCH" then s.act.numbers.head? == some 1 else pdcchNumbers.head? == some 1),
    bfr := m.lastSent.any (fun l => !l.contentionBased) && m.isFor forSpCellBfr && m.is bfrResources, sib1 := m.isFor forSib1Request, si := m.isFor forSiRequest, ccch := m.isFor forCcch, scaling := m.number scalingFactorBi,
    firstRar := m.rars == 0, noPusch := m.cellIs sCell m.raCell && !m.is (withPusch m.raCell (((m.selected carrier).map (·.value)).getD nul)), sbfdGrant := m.is sbfdGrant,
    single := m.has "sbfd-RACH-SingleConfig", singleTarget := m.param "sbfd-RACH-SingleConfig-preambleReceivedTargetPower", dual := m.has "sbfd-RACH-DualConfig", dualTarget := m.param "preambleReceivedTargetPower" "sbfd-RACH-DualConfig",
    baseTarget := m.param "preambleReceivedTargetPower", msgATarget := m.param "msgA-PreambleReceivedTargetPower", rampValue,
    cRntiInMsg := m.procedure.any fun a => a.verb == "indicates" && a.value == mux && a.name == cRntiCe, spCellBfr := m.isFor forSpCellBfr, bothSets := m.isFor forBothBfdSets, sdtBfr := m.isFor forSdtBfr,
    cbra := m.param bfrCbra == some 1, twoSets := m.is twoBfdSets, ptagRunning := m.timers.any fun (t, a) => t == timeAlignmentTimer && m.isPtag a, cgSdtRunning := m.is cgSdtOngoing && m.runs cgSdtTimer,
    ccchNumber := m.knows "CCCH SDU", msg3Empty := !m.holds msg3Buffer,
    backoff := numberAfter r preambleBackoff, success := (verdict rarReception successful).or ((verdict rarReception notSuccessful).map (!·)),
    completed := verdict raProcedure successfully, ack := ((deedsAfter r).filter fun (a, d) => d && a.verb == "indicates" && a.value == upper && (a.name == siAck || a.name == sib1Ack)).map (·.1.name),
    processed := saidAfter r "processes" "Timing Advance Command", power := ((deedsAfter r).find? fun (a, d) => d && a.verb == "indicates" && a.value == lower && a.name == powerAndRamping).map (·.1.numbers),
    grantIgnored := saidAfter r "ignores" ulGrant, grantIndicated := ind lower ulGrant, tcRnti := numberAfter r temporaryCRnti, cRntiSet := numberAfter r cRntiVariable,
    cRntiCe := ind mux cRntiCe, bfrCe := ind mux bfrCe, enhancedCe := ind mux enhancedBfrCe, stored := doneAfter r fun a => a.verb == "stores" && a.name == msg3Buffer && a.value == fromMux,
    msg3FromA := doneAfter r fun a => a.verb == "stores" && a.name == msg3Buffer && a.value == fromMsgABuffer,
    stopped := saidAfter r "stops" (if two then msgBResponseWindow else raResponseWindow), finished := saidAfter r finishesDemultiplexing.verb finishesDemultiplexing.name, fields := ind lower successRarFields,
    harq := (deedsAfter r).any fun (a, d) => d && a.verb == sendsHarqFeedback.verb }

def receptions (s : Step) (r : List Step) : List Reception :=
  let m := s.before
  if !m.ongoing || s.saying != .cause then [] else
  match m.lastSent with
  | none => []
  | some l =>
    if !l.msgA then
      if s.act.verb == "receives a PDCCH" && s.act.value == recoverySpace && m.runs raResponseWindow then [receptionOf s .recovery r]
      else if s.act.verb == "receives a MAC PDU" && m.runs raResponseWindow && (m.lastPdcch.any fun p => p.name == raRnti && p.numbers.getD 1 0 == 1) then [receptionOf s .rar r]
      else []
    else if !m.runs msgBResponseWindow then []
    else if s.act.verb == "receives a PDCCH" && s.act.name == cRnti then [receptionOf s .msgBCRnti r]
    else if s.act.verb == "receives a MAC PDU" && (m.lastPdcch.any fun p => p.name == cRnti && p.numbers.getD 1 0 == 1) then [receptionOf s .msgBCRntiPdu r]
    else if s.act.verb == "receives a MAC PDU" && (m.lastPdcch.any fun p => p.name == msgbRnti && p.numbers.getD 1 0 == 1) then [receptionOf s .msgB r]
    else []

/-- A Random Access Response with a MAC RAR for the contention-based preamble 5, the first of the procedure, and all that follows it. -/
def goodRar : Reception :=
  { index := some 5, pdus := [(2, 5, 4660, 12)], scaling := some 100, baseTarget := some (-10200), rampValue := some 200, backoff := some 0, success := some true, completed := some false, processed := some true, power := some [-10200, 200],
    grantIgnored := some false, grantIndicated := some true, tcRnti := some 4660, cRntiCe := some true, stored := some true }

/-- After a contention-free preamble for beam failure recovery request, a PDCCH on recoverySearchSpaceId addressed to the C-RNTI on the cell of the preamble completes the procedure successfully. -/
abbrev recoveryResponse : Rule Reception where
  sources := [⟨"38.321", "5.1.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .recovery ∧ x.bfr = true ∧ x.toCRnti = true ∧ x.onCell = true
  demands x := x.completed ≠ some false
  respected := { goodRar with kind := .recovery, bfr := true, toCRnti := true, cb := false, pdus := [], completed := some true }
  broken := { goodRar with kind := .recovery, bfr := true, toCRnti := true, cb := false, pdus := [], completed := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def recoveryResponse.watch : Watch recoveryResponse where read := look receptions

/-- With a Random Access Response or an MSGB, PREAMBLE_BACKOFF becomes the value of its Backoff Indicator (Table 7.2-1) times SCALING_FACTOR_BI, or 0 without Backoff Indicator; after a Random Access Response for SIB1 request, 0. -/
abbrev backoffFromResponse : Rule Reception where
  sources := [⟨"38.321", "5.1.4"⟩, ⟨"38.321", "5.1.4a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.kind = .rar ∨ x.kind = .msgB) ∧ x.backoff.isSome ∧ x.expectedBackoff.isSome
  demands x := x.backoff = x.expectedBackoff
  respected := goodRar
  broken := { goodRar with backoff := some 10000 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def backoffFromResponse.watch : Watch backoffFromResponse where read := look receptions

/-- A Random Access Response reception is considered successful exactly when it has a subPDU (RAPID only, or MAC RAR) with the RAPID of the PREAMBLE_INDEX transmitted. -/
abbrev rarMatches : Rule Reception where
  sources := [⟨"38.321", "5.1.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .rar ∧ x.success.isSome
  demands x := x.success = some ((x.matching 1).isSome || (x.matching 2).isSome)
  respected := goodRar
  broken := { goodRar with pdus := [(2, 6, 4660, 12)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rarMatches.watch : Watch rarMatches where read := look receptions

/-- With a RAPID-only subPDU for the preamble, the procedure is successfully completed and upper layers get the acknowledgement of a SIB1 request, or of an SI request, when it was initiated for one; no other acknowledgement is given. -/
abbrev rapidOnlyResponse : Rule Reception where
  sources := [⟨"38.321", "5.1.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .rar ∧ (x.matching 1).isSome
  demands x := x.completed ≠ some false ∧ x.ack = (if x.sib1 then [sib1Ack] else if x.si then [siAck] else [])
  respected := { goodRar with pdus := [(1, 5, 0, 0)], completed := some true, processed := none, power := none, grantIgnored := none, grantIndicated := none, tcRnti := none, cRntiCe := none, stored := none }
  broken := { goodRar with pdus := [(1, 5, 0, 0)], completed := some true, si := true, processed := none, power := none, grantIgnored := none, grantIndicated := none, tcRnti := none, cRntiCe := none, stored := none }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rapidOnlyResponse.watch : Watch rapidOnlyResponse where read := look receptions

/-- With a MAC RAR for the preamble (and no RAPID-only one), for the cell of the preamble: its Timing Advance Command is processed (5.2); lower layers get the target power and the ramping of the last preamble, the target being, for a PUSCH in SBFD symbols, sbfd-RACH-SingleConfig-preambleReceivedTargetPower if configured
or else preambleReceivedTargetPower with sbfd-RACH-SingleConfig, that of sbfd-RACH-DualConfig with it, and preambleReceivedTargetPower otherwise; the UL grant is ignored for an SCell whose carrier has no pusch-Config, and processed and indicated to lower layers otherwise. -/
abbrev rarActions : Rule Reception where
  sources := [⟨"38.321", "5.1.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .rar ∧ (x.matching 1).isNone ∧ (x.matching 2).isSome
  demands x := x.processed ≠ some false ∧ x.power.isSome ∧ (∀ e ∈ x.expectedPower, x.power = some e) ∧ (if x.noPusch then x.grantIgnored ≠ some false ∧ x.grantIndicated ≠ some true else x.grantIndicated = some true ∧ x.grantIgnored ≠ some true)
  respected := goodRar
  broken := { goodRar with power := some [-10000, 200] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rarActions.watch : Watch rarActions where read := look receptions

/-- After a MAC RAR for a contention-free preamble, the procedure is successfully completed; for a contention-based one, TEMPORARY_C-RNTI takes the value of the RAR and the procedure goes on. -/
abbrev rarOutcome : Rule Reception where
  sources := [⟨"38.321", "5.1.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .rar ∧ (x.matching 1).isNone ∧ (x.matching 2).isSome ∧ (x.completed.isSome ∨ x.tcRnti.isSome)
  demands x := if x.cb then x.completed ≠ some true ∧ ∀ p ∈ x.matching 2, x.tcRnti ≠ none → x.tcRnti = some p.2.2.1 else x.completed ≠ some false
  respected := goodRar
  broken := { goodRar with tcRnti := some 1 }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rarOutcome.watch : Watch rarOutcome where read := look receptions

/-- After the first successful Random Access Response of the procedure, for a contention-based preamble: a C-RNTI MAC CE is asked exactly when the transmission is not for the CCCH logical channel; the BFR MAC CEs as for the first MSGA; the MAC PDU from the Multiplexing and assembly entity is stored in the Msg3 buffer. -/
abbrev firstRarContent : Rule Reception where
  sources := [⟨"38.321", "5.1.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .rar ∧ x.cb = true ∧ x.firstRar = true ∧ (x.matching 1).isNone ∧ (x.matching 2).isSome
  demands x := (∀ c ∈ x.cRntiCe, c = !x.ccch) ∧ x.cRntiCe.isSome ∧ x.stored ≠ some false ∧
    (if x.spCellBfr ∧ x.cbra then (if x.twoSets then x.enhancedCe ≠ some false else x.bfrCe ≠ some false) else if x.bothSets then x.enhancedCe ≠ some false else True)
  respected := goodRar
  broken := { goodRar with cRntiCe := some false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstRarContent.watch : Watch firstRarContent where read := look receptions

/-- No HARQ feedback for a Random Access Response: HARQ operation does not apply to its reception. -/
abbrev noHarqForRar : Rule Reception where
  sources := [⟨"38.321", "5.1.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .rar
  demands x := x.harq = false
  respected := goodRar
  broken := { goodRar with harq := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noHarqForRar.watch : Watch noHarqForRar where read := look receptions

/-- The entity may stop ra-ResponseWindow, and its monitoring, once it has received a Random Access Response with the RAPID of its preamble; and it may stop msgB-ResponseWindow once a fallbackRAR made the reception successful. -/
abbrev mayStopWindow : Rule Reception where
  sources := [⟨"38.321", "5.1.4"⟩, ⟨"38.321", "5.1.4a"⟩]
  strength := .may
  actors := ["MAC entity"]
  applies x := (x.kind = .rar ∧ ((x.matching 1).isSome ∨ (x.matching 2).isSome)) ∨ (x.kind = .msgB ∧ (x.matching 3).isSome ∧ x.successRar.isNone)
  demands x := x.stopped = some true
  respected := { goodRar with stopped := some true }
  broken := goodRar
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStopWindow.watch : Watch mayStopWindow where read := look receptions

/-! ## MSGB -/

/-- After an MSGA with a C-RNTI MAC CE, a PDCCH of the SpCell addressed to the C-RNTI makes the reception successful, stops msgB-ResponseWindow and completes the procedure successfully: for SpCell beam failure recovery (one or both BFD-RS sets) and SDT beam failure recovery;
otherwise, when the timeAlignmentTimer of a PTAG runs or a CG-SDT procedure runs with cg-SDT-TimeAlignmentTimer, when it carries a UL grant for a new transmission. Without a running timer, a MAC PDU of a downlink assignment for the C-RNTI with an Absolute Timing Advance Command MAC CE
has its command processed (5.2), makes the reception successful, stops the window, completes the procedure and ends the disassembly and demultiplexing of the PDU. -/
abbrev msgBByCRnti : Rule Reception where
  sources := [⟨"38.321", "5.1.4a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.cRntiInMsg = true ∧ ((x.kind = .msgBCRnti ∧ ((x.spCellBfr = true ∨ x.bothSets = true ∨ x.sdtBfr = true) ∨ ((x.ptagRunning = true ∨ x.cgSdtRunning = true) ∧ x.newUplink = true)))
    ∨ (x.kind = .msgBCRntiPdu ∧ x.spCellBfr = false ∧ x.bothSets = false ∧ x.sdtBfr = false ∧ x.ptagRunning = false ∧ x.cgSdtRunning = false ∧ x.absoluteTac = true))
  demands x := x.success ≠ some false ∧ x.stopped ≠ some false ∧ x.completed ≠ some false ∧ (x.kind = .msgBCRntiPdu → x.processed ≠ some false ∧ x.finished ≠ some false)
  respected := { goodRar with kind := .msgBCRnti, cRntiInMsg := true, spCellBfr := true, toCRnti := true, pdus := [], success := some true, stopped := some true, completed := some true }
  broken := { goodRar with kind := .msgBCRnti, cRntiInMsg := true, spCellBfr := true, toCRnti := true, pdus := [], success := some true, stopped := some false, completed := some true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def msgBByCRnti.watch : Watch msgBByCRnti where read := look receptions

/-- An MSGB with a fallbackRAR for the preamble: the reception is successful; for the SpCell, its Timing Advance Command is processed (5.2) and lower layers get msgA-PreambleReceivedTargetPower and the ramping of the last preamble; for a contention-free preamble the procedure is successfully completed and the UL grant is indicated to lower layers;
for a contention-based one, TEMPORARY_C-RNTI takes the value received, the MAC PDU of the MSGA buffer goes to an empty Msg3 buffer, and the UL grant is indicated to lower layers for the Msg3. -/
abbrev fallbackRar : Rule Reception where
  sources := [⟨"38.321", "5.1.4a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .msgB ∧ (x.matching 3).isSome ∧ x.successRar.isNone
  demands x := x.success ≠ some false ∧ x.processed ≠ some false ∧ x.power.isSome ∧ (∀ e ∈ x.expectedPower, x.power = some e) ∧ x.grantIndicated = some true ∧
    (if x.cb then x.completed ≠ some true ∧ (∀ p ∈ x.matching 3, x.tcRnti ≠ none → x.tcRnti = some p.2.2.1) ∧ (x.msg3Empty = true → x.msg3FromA ≠ some false) else x.completed ≠ some false)
  respected := { goodRar with kind := .msgB, pdus := [(3, 5, 4660, 12)], msgATarget := some (-10200), power := some [-10200, 200], msg3FromA := some true, cRntiCe := none, stored := none }
  broken := { goodRar with kind := .msgB, pdus := [(3, 5, 4660, 12)], msgATarget := some (-10200), power := some [-10200, 200], msg3FromA := some false, cRntiCe := none, stored := none }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fallbackRar.watch : Watch fallbackRar where read := look receptions

/-- An MSGB with a successRAR whose UE Contention Resolution Identity matches the CCCH SDU of the MSGA: msgB-ResponseWindow is stopped; for SI request upper layers get its acknowledgement; otherwise C-RNTI takes the value of the successRAR, its Timing Advance Command is processed for the SpCell and lower layers get msgA-PreambleReceivedTargetPower and the ramping;
lower layers get its TPC, PUCCH resource Indicator, ChannelAccess-CPext and HARQ feedback Timing Indicator; the reception is successful, the procedure successfully completed, and the disassembly and demultiplexing ends. -/
abbrev successRar : Rule Reception where
  sources := [⟨"38.321", "5.1.4a"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.kind = .msgB ∧ x.successRar.isSome
  demands x := x.stopped ≠ some false ∧ x.success ≠ some false ∧ x.completed ≠ some false ∧ x.finished ≠ some false ∧ x.fields = some true ∧
    (if x.si then x.ack = [siAck] else x.ack = [] ∧ (∀ p ∈ x.successRar, x.cRntiSet ≠ none → x.cRntiSet = some p.2.2.1) ∧ x.processed ≠ some false ∧ x.power.isSome ∧ ∀ e ∈ x.expectedPower, x.power = some e)
  respected := { goodRar with kind := .msgB, pdus := [(4, 77, 4660, 12)], ccchNumber := some 77, msgATarget := some (-10200), power := some [-10200, 200], fields := some true, cRntiSet := some 4660, stopped := some true, completed := some true, finished := some true, cRntiCe := none, stored := none }
  broken := { goodRar with kind := .msgB, pdus := [(4, 77, 4660, 12)], ccchNumber := some 77, msgATarget := some (-10200), power := some [-10200, 200], fields := some false, cRntiSet := some 4660, stopped := some true, completed := some true, finished := some true, cRntiCe := none, stored := none }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def successRar.watch : Watch successRar where read := look receptions

end FiveG.Mac
