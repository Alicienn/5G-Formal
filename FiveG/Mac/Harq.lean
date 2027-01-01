import FiveG.Mac.Uplink

/-! The HARQ operation on the uplink (38.321 5.4.2): the HARQ entity (5.4.2.1) and the HARQ process (5.4.2.2). -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Words -/

/-- The HARQ entity obtains the MAC PDU to transmit for this HARQ process from `source`: `msgABuffer`, `msg3Buffer`, `mux`, or `alreadyObtained` when it considers the MAC PDU obtained. -/
def obtains (source p : String) : Act := { verb := "obtains the MAC PDU", name := source, about := p }
def alreadyObtained := "the MAC PDU already obtained"
/-- What the HARQ entity asks the Multiplexing and assembly entity after a Msg3 whose size differs from the grant. -/
def includeMsg3Sdus := "include the MAC subPDUs carrying MAC SDUs of the obtained MAC PDU"
/-- The HARQ entity delivers to a HARQ process the MAC PDU with the grant and its HARQ information (`pduAndGrant`), or the grant and its redundancy version (`grantAndRv`); it instructs it to trigger a new transmission or a retransmission (`newTx`, `retx`).
`source`: where the MAC PDU of a new transmission comes from. -/
def toProcess (what p : String) : Act := { verb := "delivers to the HARQ process", name := what, about := p }
def pduAndGrant := "MAC PDU, uplink grant and HARQ information"
def grantAndRv := "uplink grant and redundancy version"
def instructsProcess (what p : String) (source : String := "") : Act := { verb := "instructs the HARQ process", name := what, about := p, value := source }
/-- The HARQ process stores the uplink grant it receives. -/
def storesGrant (p : String) : Act := { verb := "stores the uplink grant", about := p }
def generateTx := "generate a transmission"
def harqProcessWord := "HARQ process"
def pending := "pending"
def notPending := "not pending"
def repetitionNumber := "REPETITION_NUMBER"
/-- The number of transmissions of the bundle under way on a HARQ process already made. -/
def bundleCount (p : String) (n : Int) : Act := known "transmissions made in the bundle" n p

/-! ## The HARQ entity (5.4.2.1)

A reaction starts at each delivery of an uplink grant to the HARQ entity. -/

def isUlDelivery (s : Step) : Bool := s.saying == .deed && s.act.verb == "delivers to the HARQ entity" && (s.act.name == ulInfo || s.act.name == "UL grant and HARQ information")
def readHarqGrant := look (reacting .harqGrant isUlDelivery)

namespace Reaction
/-- The kind of the grant: from the cause that brought it, `configuredGrant` for a PUSCH duration of a configured grant, `msgAPayload` for the grant of the MSGA payload of 5.1.2a. -/
def kind (x : Reaction .harqGrant) : String :=
  if x.cause.verb == "receives an uplink grant" then x.cause.name else if x.cause.verb == "reaches a PUSCH duration of a configured uplink grant" then configuredGrant else msgAPayload
def gFlag (x : Reaction .harqGrant) (f : String) : Bool :=
  if x.cause.verb == "receives an uplink grant" then x.cause.flagged 1 grantFlags f else if x.cause.verb == "reaches a PUSCH duration of a configured uplink grant" then x.cause.flagged 5 occasionFlags f else false
def proc (x : Reaction .harqGrant) : String := x.act.about
def lch (x : Reaction .harqGrant) : Bool := x.m.has "lch-basedPrioritization"
def isPrioritized (x : Reaction .harqGrant) : Bool := x.m.considered uplinkGrant x.proc == some prioritized
def autonomous (x : Reaction .harqGrant) : Bool := x.kind == configuredGrant && x.m.is (autonomousOf x.proc)
/-- The NDI of the process, as the entity last considered it. -/
def ndiToggled (x : Reaction .harqGrant) : Bool := x.m.considered ndi x.proc == some toggled
/-- The grant asks for a new transmission: NDI toggled outside the TEMPORARY_C-RNTI; the C-RNTI with an empty HARQ buffer; a Random Access Response; the MSGA payload; the C-RNTI in ra-ResponseWindow completing the procedure for beam failure recovery;
part of a bundle of a configured grant that may be used for initial transmission, with no MAC PDU obtained for the bundle. -/
def isNew (x : Reaction .harqGrant) : Bool :=
  let k := x.kind
  (k != tcRnti && x.ndiToggled) || (k == cRnti && !x.m.holds (harqBuffer x.proc)) || k == macRarGrant || k == fallbackRarGrant || k == msgAPayload || (k == cRnti && x.gFlag completesBfr)
  || (k == configuredGrant && x.gFlag inBundleGrant && x.gFlag mayStartBundle && !x.gFlag bundleObtained)
/-- Where the MAC PDU of a new transmission comes from: the MSGA buffer, the Msg3 buffer, the one already obtained, the Multiplexing and assembly entity if it has one, or nowhere. -/
def source (x : Reaction .harqGrant) : Option String :=
  let k := x.kind; let m := x.m
  if m.holds msgABuffer && (k == msgAPayload || (k == fallbackRarGrant && x.gFlag completesRa)) then some msgABuffer
  else if m.holds msg3Buffer && k == fallbackRarGrant then some msg3Buffer
  else if m.holds msg3Buffer && (k == macRarGrant || (k == cRnti && x.gFlag completesBfr)) then some msg3Buffer
  else if x.autonomous && x.gFlag prevNotPrioritized && m.holds (harqBuffer x.proc) && x.gFlag sizeMatches && x.gFlag nonePerformed then some alreadyObtained
  else if !x.lch || x.isPrioritized then some mux
  else none
/-- A MAC PDU was obtained: from a buffer, as already obtained, or from the Multiplexing and assembly entity when it gave one. -/
def obtained (x : Reaction .harqGrant) : Bool := match x.source with
  | some s => s != mux || x.did.any fun a => a.verb == "obtains the MAC PDU" && a.name == mux
  | none => false
/-- On a BWP with sTx-2Panel, the PUSCH duration of this process overlaps in time a grant received on the PDCCH, and the two are associated with different values of coresetPoolIndex: such an overlap has no effect. -/
def otherPoolOnly (p : String) : Act := fact "overlapping on PDCCH only grants of another coresetPoolIndex" "" p
/-- An overlap with a grant on the PDCCH counts: any one without sTx-2Panel, and with it only one where the two grants have the same coresetPoolIndex. -/
def pdcchOverlapCounts (x : Reaction .harqGrant) : Bool := x.gFlag overlapsPdcch && !(hasAny x.m "sTx-2Panel" && x.m.is (otherPoolOnly x.proc))
/-- A retransmission is ignored: for the CS-RNTI with an empty HARQ buffer; part of a bundle with no MAC PDU obtained for it; part of a bundle of a configured grant overlapping a grant of a Random Access Response or of the MSGA payload;
without lch-basedPrioritization, part of a bundle of a configured grant overlapping a grant on the PDCCH (of the same coresetPoolIndex with sTx-2Panel); with it, a grant not prioritized. -/
def ignored (x : Reaction .harqGrant) : Bool :=
  let k := x.kind; let cb := k == configuredGrant && x.gFlag inBundleGrant
  (k == csRnti && !x.m.holds (harqBuffer x.proc)) || (x.gFlag inBundleGrant && !x.gFlag bundleObtained) || (cb && (x.gFlag overlapsRar || x.gFlag overlapsMsgA))
  || (!x.lch && cb && x.pdcchOverlapCounts) || (x.lch && !x.isPrioritized)
end Reaction

/-- For a grant that asks for a new transmission, the HARQ entity obtains the MAC PDU from the MSGA buffer when it holds one and the grant is for the MSGA payload or comes in a fallbackRAR that completed the procedure; else from the Msg3 buffer when it holds one and the grant comes in a fallbackRAR,
in a MAC RAR, or on the PDCCH for the C-RNTI in ra-ResponseWindow completing beam failure recovery (then, if the grant size differs from the PDU and the procedure was completed upon the grant, the Multiplexing and assembly entity is asked to include the MAC SDUs of that PDU and gives the MAC PDU);
else, for a configured grant with autonomousTx whose previous grant was not prioritized, with a PDU already obtained of the grant size and never completely sent, it considers that PDU obtained; else, without lch-basedPrioritization or for a prioritized grant, from the Multiplexing and assembly entity if it has one.
With a PDU obtained, unless the grant is a configured grant with autonomousTx that is not prioritized, the PDU, the grant and its HARQ information go to the HARQ process, which is told to trigger a new transmission; with none, the HARQ buffer of the process is flushed. No retransmission is triggered. -/
abbrev harqNewTransmission : Rule (Reaction .harqGrant) where
  sources := [⟨"38.321", "5.4.2.1"⟩]
  strength := .must
  actors := ["HARQ entity", "MAC entity"]
  applies x := x.isNew = true
  demands x :=
    let msg3Extra := x.source == some msg3Buffer && x.gFlag msg3SizeDiffers && x.gFlag completesRa
    (x.did.all fun a => a.verb != "obtains the MAC PDU" || some a.name == x.source || (msg3Extra && a.name == mux)) = true
    ∧ (match x.source with | some s => s == mux || s == alreadyObtained || x.fulfils (obtains s x.proc) | none => true) = true
    ∧ (!msg3Extra || (x.fulfils (indicates mux includeMsg3Sdus) && x.fulfils (obtains mux x.proc))) = true
    ∧ x.exactly (toProcess pduAndGrant x.proc) (x.obtained && (!x.autonomous || x.isPrioritized)) = true
    ∧ x.exactly (instructsProcess newTx x.proc) (x.obtained && (!x.autonomous || x.isPrioritized)) = true
    ∧ (x.obtained || x.fulfils (flushes (harqBuffer x.proc))) = true
    ∧ x.does (instructsProcess retx x.proc) = false
  respected := { m := {}, act := delivers ulInfo "PCell" "PCell HARQ 0", cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData],
                 did := [obtains mux "PCell HARQ 0", toProcess pduAndGrant "PCell HARQ 0", instructsProcess newTx "PCell HARQ 0" mux] }
  broken := { m := {}, act := delivers ulInfo "PCell" "PCell HARQ 0", cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData],
              did := [obtains mux "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def harqNewTransmission.watch : Watch harqNewTransmission where read := readHarqGrant

/-- For a grant that asks for a retransmission, the HARQ entity ignores the grant: for the CS-RNTI with an empty HARQ buffer; part of a bundle with no MAC PDU obtained for it; part of a bundle of a configured grant whose PUSCH duration overlaps a grant of a Random Access Response or of the MSGA payload of the cell;
without lch-basedPrioritization, part of a bundle of a configured grant overlapping a grant on the PDCCH: any such grant when the BWP has no sTx-2Panel, and only one of the same coresetPoolIndex when it has it, so that a bundle overlapping a PDCCH grant of the other coresetPoolIndex is retransmitted;
with lch-basedPrioritization, a grant that is not prioritized.
Otherwise the grant and its redundancy version go to the HARQ process, which is told to trigger a retransmission. No MAC PDU is obtained and no new transmission triggered. -/
abbrev harqRetransmission : Rule (Reaction .harqGrant) where
  sources := [⟨"38.321", "5.4.2.1"⟩]
  strength := .must
  actors := ["HARQ entity", "MAC entity"]
  applies x := x.isNew = false
  demands x := x.exactly (ignores uplinkGrant) x.ignored = true ∧ x.exactly (toProcess grantAndRv x.proc) (!x.ignored) = true ∧ x.exactly (instructsProcess retx x.proc) (!x.ignored) = true
    ∧ x.does (instructsProcess newTx x.proc) = false ∧ (x.did.all fun a => a.verb != "obtains the MAC PDU") = true
  respected := { m := { buffers := [harqBuffer "PCell HARQ 0"] }, act := delivers ulInfo "PCell" "PCell HARQ 0", cause := ulGrantOn csRnti "PCell" "PCell HARQ 0" 1,
                 did := [toProcess grantAndRv "PCell HARQ 0", instructsProcess retx "PCell HARQ 0"] }
  broken := { m := {}, act := delivers ulInfo "PCell" "PCell HARQ 0", cause := ulGrantOn csRnti "PCell" "PCell HARQ 0" 1,
              did := [toProcess grantAndRv "PCell HARQ 0", instructsProcess retx "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def harqRetransmission.watch : Watch harqRetransmission where read := readHarqGrant

/-- The uplink transmission of a grant of a Random Access Response (MAC RAR or fallbackRAR) or of the MSGA payload uses HARQ process identifier 0. -/
abbrev raGrantProcess : Rule (Reaction .harqGrant) where
  sources := [⟨"38.321", "5.4.2.1"⟩]
  strength := .must
  actors := ["HARQ entity", "MAC entity"]
  applies x := (x.kind == macRarGrant || x.kind == fallbackRarGrant || x.kind == msgAPayload) = true ∧ (x.did.any fun a => a.verb == "instructs the HARQ process" || a.verb == "delivers to the HARQ process") = true
  demands x := ∀ a ∈ x.did, (a.verb = "instructs the HARQ process" ∨ a.verb = "delivers to the HARQ process") → a.about.endsWith " HARQ 0" = true
  respected := { m := { buffers := [msg3Buffer] }, act := delivers ulInfo "PCell" "PCell HARQ 0", cause := ulGrantOn macRarGrant "PCell" "PCell HARQ 0" (-1),
                 did := [obtains msg3Buffer "PCell HARQ 0", toProcess pduAndGrant "PCell HARQ 0", instructsProcess newTx "PCell HARQ 0" msg3Buffer] }
  broken := { m := { buffers := [msg3Buffer] }, act := delivers ulInfo "PCell" "PCell HARQ 2", cause := ulGrantOn macRarGrant "PCell" "PCell HARQ 2" (-1),
              did := [obtains msg3Buffer "PCell HARQ 2", toProcess pduAndGrant "PCell HARQ 2", instructsProcess newTx "PCell HARQ 2" msg3Buffer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def raGrantProcess.watch : Watch raGrantProcess where read := readHarqGrant

/-- REPETITION_NUMBER of a dynamic grant, a configured grant or a grant of a MAC RAR takes the value that lower layers provide; a grant that is part of a bundle uses the HARQ process of the bundle,
and once REPETITION_NUMBER transmissions of the bundle are made no further one is triggered within it. -/
abbrev bundleLimits : Rule (Reaction .harqGrant) where
  sources := [⟨"38.321", "5.4.2.1"⟩]
  strength := .must
  actors := ["HARQ entity", "MAC entity"]
  applies x := (x.did.any fun a => a.verb == "sets" && a.name == repetitionNumber) = true ∨ x.gFlag inBundleGrant = true
  demands x := (∀ a ∈ x.did, a.verb = "sets" → a.name = repetitionNumber → ∀ v ∈ x.m.knows "REPETITION_NUMBER from lower layers", a.num = some v)
    ∧ (x.gFlag inBundleGrant = true → ((aboutsOf x.m "bundle under way on the HARQ process").all (· == x.proc)) = true
       ∧ ∀ n ∈ x.m.knows "transmissions made in the bundle" x.proc, ∀ r ∈ x.m.number repetitionNumber, n ≥ r → (x.did.any fun a => a.verb == "instructs the HARQ process") = false)
  respected := { m := { facts := [known "REPETITION_NUMBER from lower layers" 4] }, act := delivers ulInfo "PCell" "PCell HARQ 0", cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData],
                 did := [sets repetitionNumber 4, obtains mux "PCell HARQ 0", toProcess pduAndGrant "PCell HARQ 0", instructsProcess newTx "PCell HARQ 0" mux] }
  broken := { m := { facts := [known "REPETITION_NUMBER from lower layers" 4] }, act := delivers ulInfo "PCell" "PCell HARQ 0", cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData],
              did := [sets repetitionNumber 2, obtains mux "PCell HARQ 0", toProcess pduAndGrant "PCell HARQ 0", instructsProcess newTx "PCell HARQ 0" mux] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bundleLimits.watch : Watch bundleLimits where read := readHarqGrant

/-! ### Timers when the transmission is performed -/

/-- Lower layers perform the PUSCH transmission of this HARQ process, of a grant of this kind (an RNTI, `configuredGrant`, `msgAPayload`...) and, for a configured grant, of this configuration. Flags: `newTx` a new transmission (else a retransmission), `lbtFailed` LBT failure was indicated for it;
`initialSdt`, `firstHo`, `firstLtm`: it is, or retransmits, the initial CG-SDT transmission with CCCH message or the first PUSCH transmission of a RACH-less handover or LTM cell switch. -/
def lbtFailed := "LBT failure indicated"
def performedFlags : List String := [newTx, lbtFailed, initialSdt, firstHo, firstLtm]
def performed (p kind config : String) (fl : List String := []) : Act := { verb := "performs a PUSCH transmission", name := kind, value := config, about := p, numbers := flags performedFlags fl }
def readPerformed := look (reacting .performed (causeIs "performs a PUSCH transmission"))

namespace Reaction
def pFlag (x : Reaction .performed) (f : String) : Bool := x.act.flagged 0 performedFlags f
/-- The timers that the transmission starts or restarts, and those it must not start. -/
def perfTimers (x : Reaction .performed) : List Act × List Act :=
  let p := x.act.about; let cf := x.act.value; let k := x.act.name; let lbt := x.pFlag lbtFailed; let m := x.m
  let has (t : String) := m.has t cf
  let cg := k == configuredGrant
  let cgt := if x.pFlag newTx then (cg || (k == cRnti && m.is (cgProcess p))) else (k == csRnti || (k == cRnti && m.is (cgProcess p)) || (cg && m.is (pendingFact harqProcessWord p)))
  let both := (if cgt && has configuredGrantTimer then [starts configuredGrantTimer p] else []) ++ (if cg && has cgRetxTimer then [starts cgRetxTimer p] else [])
  let sdt := if cg && x.pFlag initialSdt && (has cgSdtRetxTimer || !x.pFlag newTx) then [starts cgSdtRetxTimer p] else []
  let rrc := if cg && (x.pFlag firstHo || x.pFlag firstLtm) && (has cgRrcRetxTimer || !x.pFlag newTx) then [starts cgRrcRetxTimer p] else []
  ((if lbt then [] else both) ++ sdt ++ rrc, if lbt then both else [])
end Reaction

/-- When a PUSCH transmission is performed, at its first symbol: for a new transmission of a configured grant, configuredGrantTimer and cg-RetransmissionTimer start or restart if configured, and for a new transmission of the C-RNTI on a process configured for a configured grant, configuredGrantTimer;
for a retransmission of the CS-RNTI, of the C-RNTI on a process configured for a configured grant, or of a configured grant on a pending process, configuredGrantTimer, and for a retransmission of a configured grant cg-RetransmissionTimer; all these only when no LBT failure is indicated, and not started when one is.
For a configured grant, the initial CG-SDT transmission with CCCH message starts or restarts cg-SDT-RetransmissionTimer if configured and its retransmission starts it; the first PUSCH transmission of a RACH-less handover or LTM cell switch starts or restarts cg-RRC-RetransmissionTimer if configured and its retransmission starts it. -/
abbrev transmissionTimers : Rule (Reaction .performed) where
  sources := [⟨"38.321", "5.4.2.1"⟩]
  strength := .must
  actors := ["HARQ entity", "MAC entity"]
  applies x := x.perfTimers.1 ≠ [] ∨ x.perfTimers.2 ≠ []
  demands x := x.meets x.perfTimers.1 = true ∧ x.avoids x.perfTimers.2 = true
  respected := { m := { facts := [configured configuredGrantTimer [] "CG0"] }, act := performed "PCell HARQ 1" configuredGrant "CG0" [newTx], cause := performed "PCell HARQ 1" configuredGrant "CG0" [newTx],
                 did := [starts configuredGrantTimer "PCell HARQ 1"] }
  broken := { m := { facts := [configured configuredGrantTimer [] "CG0"] }, act := performed "PCell HARQ 1" configuredGrant "CG0" [newTx, lbtFailed], cause := performed "PCell HARQ 1" configuredGrant "CG0" [newTx, lbtFailed],
              did := [starts configuredGrantTimer "PCell HARQ 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transmissionTimers.watch : Watch transmissionTimers where read := readPerformed

/-- A new transmission of a process for which cg-RetransmissionTimer is configured, with LBT failure indicated, makes the process pending; a transmission of a pending process without LBT failure makes it not pending. -/
abbrev pendingByTransmission : Rule (Reaction .performed) where
  sources := [⟨"38.321", "5.4.2.1"⟩, ⟨"38.321", "5.4.2.2"⟩]
  strength := .must
  actors := ["HARQ entity", "HARQ process", "MAC entity"]
  applies x := (x.pFlag newTx && x.pFlag lbtFailed && x.m.has cgRetxTimer x.act.value) = true ∨ (!x.pFlag lbtFailed && x.m.is (pendingFact harqProcessWord x.act.about)) = true
  demands x := (if x.pFlag lbtFailed then x.fulfils (considers harqProcessWord pending x.act.about) else x.fulfils (considers harqProcessWord notPending x.act.about)) = true
  respected := { m := { facts := [configured cgRetxTimer [] "CG0"] }, act := performed "PCell HARQ 1" configuredGrant "CG0" [newTx, lbtFailed], cause := performed "PCell HARQ 1" configuredGrant "CG0" [newTx, lbtFailed],
                 did := [considers harqProcessWord pending "PCell HARQ 1"] }
  broken := { m := { facts := [configured cgRetxTimer [] "CG0"] }, act := performed "PCell HARQ 1" configuredGrant "CG0" [newTx, lbtFailed], cause := performed "PCell HARQ 1" configuredGrant "CG0" [newTx, lbtFailed],
              omitted := [considers harqProcessWord pending "PCell HARQ 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingByTransmission.watch : Watch pendingByTransmission where read := readPerformed

/-- The HARQ process shares a configured uplink grant with another active one. -/
def sharedProcess (p : String) : Act := fact "HARQ process of another active configured grant" "" p
def processOfConfig (p config : String) : Act := fact ("HARQ process of the configured grant " ++ config) "" p
def isPendingClear (s : Step) : Bool :=
  (s.saying == .deed && s.act.verb == "initialises or re-initialises" && s.act.name == configuredGrant) || (s.saying == .deed && s.act.verb == "flushes" && s.act.name.startsWith "HARQ buffer of ")
def readPendingClear := look (reacting .cgInitialised isPendingClear)

/-- The pending processes that a deed clears: a configured grant initialised clears its processes not associated with another active configured grant; a HARQ buffer flushed clears its process. -/
def clearedProcesses (x : Reaction .cgInitialised) : List String :=
  if x.act.verb == "flushes" then [x.act.name.drop 15 |>.toString].filter fun p => x.m.is (pendingFact harqProcessWord p)
  else (aboutsOf x.m ("HARQ process of the configured grant " ++ x.act.value)).filter fun p => x.m.is (pendingFact harqProcessWord p) && !x.m.is (sharedProcess p)

/-- A HARQ process of a configured grant with cg-RetransmissionTimer is considered not pending when the configured grant is initialised and the process is not associated with another active configured grant, and when its HARQ buffer is flushed. -/
abbrev pendingCleared : Rule (Reaction .cgInitialised) where
  sources := [⟨"38.321", "5.4.2.2"⟩]
  strength := .must
  actors := ["HARQ process", "MAC entity"]
  applies x := clearedProcesses x ≠ []
  demands x := (clearedProcesses x).all (fun p => x.fulfils (considers harqProcessWord notPending p)) = true
  respected := { m := { facts := [pendingFact harqProcessWord "PCell HARQ 1"] }, act := flushes (harqBuffer "PCell HARQ 1"), cause := performed "PCell HARQ 1" configuredGrant "CG0",
                 did := [considers harqProcessWord notPending "PCell HARQ 1"] }
  broken := { m := { facts := [pendingFact harqProcessWord "PCell HARQ 1"] }, act := flushes (harqBuffer "PCell HARQ 1"), cause := performed "PCell HARQ 1" configuredGrant "CG0",
              omitted := [considers harqProcessWord notPending "PCell HARQ 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pendingCleared.watch : Watch pendingCleared where read := readPendingClear

/-! ## The HARQ process (5.4.2.2) -/

def readProcess := look (reacting .processRequest (deedIs "instructs the HARQ process"))

/-- What happens at the time of a transmission of a HARQ process, as facts about it: a measurement gap, a collision of the retransmission with a transmission of a MAC PDU of the Msg3 or MSGA buffer; a sidelink grant for NR sidelink transmission, configured grants for V2X sidelink communication,
the NR sidelink transmission or the V2X one prioritized (as 5.22.1.3.1a and TS 36.321 5.14.1.2.2 say), the entity able to perform the uplink transmission together with the NR sidelink one or with the V2X one. -/
def gapAt := "measurement gap at the transmission"
def collidesAt := "collides with a Msg3 or MSGA transmission"
def nrSlAt := "sidelink grant for NR sidelink transmission"
def v2xAt := "configured grant for V2X sidelink communication"
def nrSlFirst := "NR sidelink transmission prioritized"
def v2xFirst := "V2X sidelink transmission prioritized"
def withNrSl := "able to transmit together with NR sidelink"
def withV2x := "able to transmit together with V2X sidelink"
def atTx (what p : String) : Act := fact what "" p

/-- The transmission of the MAC PDU is prioritized over the sidelink or can go with it: both an NR sidelink grant and V2X configured grants and neither prioritized; both, and the entity able to transmit with either; only V2X grants, not prioritized or able to go with them;
only an NR sidelink grant not prioritized, or an NR sidelink grant with which it can go; both, only one of them prioritized, and able to go with that one. -/
def ulOverSl (m : Memory) (p : String) : Bool :=
  let h (w : String) := m.is (atTx w p)
  let nr := h nrSlAt; let v := h v2xAt; let np := h nrSlFirst; let vp := h v2xFirst; let sn := h withNrSl; let sv := h withV2x
  (nr && v && !np && !vp) || (nr && v && (sn || sv)) || (!nr && v && (!vp || sv)) || (nr && !v && !np) || (nr && sn) || (nr && v && ((np && !vp && sn) || (vp && !np && sv)))

/-- A request of the HARQ entity: for a new transmission the HARQ process stores the MAC PDU in its HARQ buffer and the uplink grant, for a retransmission the uplink grant. -/
abbrev processStores : Rule (Reaction .processRequest) where
  sources := [⟨"38.321", "5.4.2.2"⟩]
  strength := .must
  actors := ["HARQ process"]
  applies x := x.act.name = newTx ∨ x.act.name = retx
  demands x := x.fulfils (storesGrant x.act.about) = true ∧ (x.act.name != newTx || x.fulfils (stores (harqBuffer x.act.about) x.act.value)) = true
  respected := { m := {}, act := instructsProcess newTx "PCell HARQ 0" mux, cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData],
                 did := [stores (harqBuffer "PCell HARQ 0") mux, storesGrant "PCell HARQ 0", instructs generateTx "PCell HARQ 0"] }
  broken := { m := {}, act := instructsProcess newTx "PCell HARQ 0" mux, cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData],
              did := [storesGrant "PCell HARQ 0", instructs generateTx "PCell HARQ 0"], omitted := [stores (harqBuffer "PCell HARQ 0") mux] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def processStores.watch : Watch processStores where read := readProcess

/-- The HARQ process tells the physical layer to generate a transmission as the stored grant says exactly when: the MAC PDU comes from the Msg3 or the MSGA buffer, or there is no measurement gap at the time and a retransmission does not collide with a transmission of a MAC PDU of those buffers;
and there is neither NR sidelink nor V2X sidelink transmission at the time, or the transmission of the MAC PDU is prioritized over the sidelink or can be performed with it. -/
abbrev generateTransmission : Rule (Reaction .processRequest) where
  sources := [⟨"38.321", "5.4.2.2"⟩]
  strength := .must
  actors := ["HARQ process"]
  applies x := x.act.name = newTx ∨ x.act.name = retx
  demands x :=
    let p := x.act.about
    let first := x.act.value == msg3Buffer || x.act.value == msgABuffer || (!x.m.is (atTx gapAt p) && (x.act.name == newTx || !x.m.is (atTx collidesAt p)))
    let sl := !(x.m.is (atTx nrSlAt p) || x.m.is (atTx v2xAt p)) || ulOverSl x.m p
    x.exactly (instructs generateTx p) (first && sl) = true
  respected := { m := {}, act := instructsProcess newTx "PCell HARQ 0" mux, cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData],
                 did := [stores (harqBuffer "PCell HARQ 0") mux, storesGrant "PCell HARQ 0", instructs generateTx "PCell HARQ 0"] }
  broken := { m := { facts := [atTx gapAt "PCell HARQ 0"] }, act := instructsProcess newTx "PCell HARQ 0" mux, cause := ulGrantOn cRnti "PCell" "PCell HARQ 0" 1 [newData],
              did := [stores (harqBuffer "PCell HARQ 0") mux, storesGrant "PCell HARQ 0", instructs generateTx "PCell HARQ 0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def generateTransmission.watch : Watch generateTransmission where read := readProcess

/-- A HARQ process receives downlink feedback information: an acknowledgement or not. -/
def harqFeedback (p : String) (ack : Bool) : Act := { verb := "receives downlink feedback information", about := p, numbers := [if ack then 1 else 0] }
def readFeedback := look (reacting .feedback (causeIs "receives downlink feedback information"))

/-- When a HARQ process receives downlink feedback information, its cg-RetransmissionTimer stops if it runs; its configuredGrantTimer stops if it runs when the feedback is an acknowledgement, and only then. -/
abbrev feedbackStops : Rule (Reaction .feedback) where
  sources := [⟨"38.321", "5.4.2.2"⟩]
  strength := .must
  actors := ["HARQ process"]
  applies x := x.act.about ≠ ""
  demands x := (!x.m.runs cgRetxTimer x.act.about || x.fulfils (stops cgRetxTimer x.act.about)) = true
    ∧ (if x.act.at 0 == some 1 then !x.m.runs configuredGrantTimer x.act.about || x.fulfils (stops configuredGrantTimer x.act.about) else !x.does (stops configuredGrantTimer x.act.about)) = true
  respected := { m := { timers := [(cgRetxTimer, "PCell HARQ 1"), (configuredGrantTimer, "PCell HARQ 1")] }, act := harqFeedback "PCell HARQ 1" true, cause := harqFeedback "PCell HARQ 1" true,
                 did := [stops cgRetxTimer "PCell HARQ 1", stops configuredGrantTimer "PCell HARQ 1"] }
  broken := { m := { timers := [(cgRetxTimer, "PCell HARQ 1"), (configuredGrantTimer, "PCell HARQ 1")] }, act := harqFeedback "PCell HARQ 1" false, cause := harqFeedback "PCell HARQ 1" false,
              did := [stops cgRetxTimer "PCell HARQ 1", stops configuredGrantTimer "PCell HARQ 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def feedbackStops.watch : Watch feedbackStops where read := readFeedback

def isCgtExpiry (s : Step) : Bool := s.saying == .cause && s.act.verb == "expires" && s.act.name == configuredGrantTimer
def readCgExpiry := look (reacting .cgExpiry isCgtExpiry)
def sdtFailure := "failure to perform the SDT procedure"

/-- When configuredGrantTimer of a HARQ process expires, its cg-RetransmissionTimer, cg-SDT-RetransmissionTimer and cg-RRC-RetransmissionTimer stop if they run; failure to perform the SDT procedure is told to upper layers exactly when the timer is that of the initial CG-SDT transmission with CCCH message and no PDCCH for the C-RNTI came after it. -/
abbrev cgTimerExpiry : Rule (Reaction .cgExpiry) where
  sources := [⟨"38.321", "5.4.2.2"⟩]
  strength := .must
  actors := ["HARQ process"]
  applies x := x.act.about ≠ ""
  demands x := ([cgRetxTimer, cgSdtRetxTimer, cgRrcRetxTimer].all fun t => !x.m.runs t x.act.about || x.fulfils (stops t x.act.about)) = true
    ∧ x.exactly (indicates upper sdtFailure) (x.m.is (sdtProcess x.act.about) && !x.m.is cgSdtAnswered) = true
  respected := { m := { facts := [sdtProcess "PCell HARQ 1"] }, act := expires configuredGrantTimer "PCell HARQ 1", cause := expires configuredGrantTimer "PCell HARQ 1", did := [indicates upper sdtFailure] }
  broken := { m := { facts := [sdtProcess "PCell HARQ 1", cgSdtAnswered] }, act := expires configuredGrantTimer "PCell HARQ 1", cause := expires configuredGrantTimer "PCell HARQ 1", did := [indicates upper sdtFailure] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgTimerExpiry.watch : Watch cgTimerExpiry where read := readCgExpiry

/-- The MAC PDU in the HARQ buffer of a process was built for a grant of this configured grant configuration. -/
def storedFrom (p config : String) : Act := fact "MAC PDU built for the configured grant" config p

/-- With cg-RetransmissionTimer, or with cg-SDT-RetransmissionTimer for the initial CG-SDT transmission, a HARQ process whose MAC PDU was built for another configured grant configuration is used on this one only when both configurations have the same TBS. -/
abbrev retxSameTbs : Rule (Reaction .ulConfigured) where
  sources := [⟨"38.321", "5.4.2.2"⟩]
  strength := .must
  actors := ["HARQ process", "MAC entity"]
  applies x := (x.m.has cgRetxTimer x.config || x.m.has cgSdtRetxTimer x.config) = true ∧ x.cgId.isSome ∧ (x.m.get "is" "MAC PDU built for the configured grant" x.cgProc).any (·.value != x.config) = true
  demands x := ∀ f ∈ x.m.get "is" "MAC PDU built for the configured grant" x.cgProc, x.m.param "TBS" f.value = x.m.param "TBS" x.config
  respected := { m := { facts := [configured cgRetxTimer [] "CG0", storedFrom "PCell HARQ 1" "CG1", configured "TBS" [100] "CG0", configured "TBS" [100] "CG1", previousUl "PCell HARQ 1" configuredGrant],
                        timers := [(configuredGrantTimer, "PCell HARQ 1")] }, act := configuredUl "PCell" "CG0" 1 10 0 0 0, cause := configuredUl "PCell" "CG0" 1 10 0 0 0,
                 did := [sets harqProcessId 1 "PCell", delivers ulInfo "PCell" "PCell HARQ 1", considers cgUciNdi notToggled "PCell HARQ 1"] }
  broken := { m := { facts := [configured cgRetxTimer [] "CG0", storedFrom "PCell HARQ 1" "CG1", configured "TBS" [100] "CG0", configured "TBS" [120] "CG1", previousUl "PCell HARQ 1" configuredGrant],
                     timers := [(configuredGrantTimer, "PCell HARQ 1")] }, act := configuredUl "PCell" "CG0" 1 10 0 0 0, cause := configuredUl "PCell" "CG0" 1 10 0 0 0,
              did := [sets harqProcessId 1 "PCell", delivers ulInfo "PCell" "PCell HARQ 1", considers cgUciNdi notToggled "PCell HARQ 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retxSameTbs.watch : Watch retxSameTbs where read := readUlConfigured

end FiveG.Mac
