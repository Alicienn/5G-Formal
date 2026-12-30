import FiveG.Mac.Prioritization

/-! The Scheduling Request (38.321 5.4.4).

An SR is triggered by the deed `triggers "SR"`, about what triggered it (`srFor`), with the SR configuration as value and the code of its kind; the course then states it pending (`pendingSr`) until a deed `cancels "SR"` about the same thing, after which the fact ceases.
SR_COUNTER and sr-ProhibitTimer are about the SR configuration. A transmitted MAC PDU (`pduSent`) names what it carries. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Words -/

def srWord := "SR"
def srCounter := "SR_COUNTER"
def srProhibitTimer := "sr-ProhibitTimer"
/-- What triggered an SR: `srFor "BSR" lc` for a BSR triggered by a logical channel, `srFor "DSR" lc`, `srFor "SCell BFR" cell`, `srFor "BFD-RS set BFR" (cell ++ " set " ++ n)`, `srFor "consistent LBT failure" cell`,
`srFor "positioning measurement gap request" ""`, `srFor "event triggered L1 measurement report" ""`, `srFor "Pre-emptive BSR" ""`, `srFor "Timing Advance report" ""`. -/
def srFor (kind subject : String) : String := if subject == "" then kind else kind ++ " " ++ subject
/-- The kinds of what triggers an SR, whose code the deed carries. -/
def srKinds : List String := ["BSR", "DSR", "SCell BFR", "BFD-RS set BFR", "consistent LBT failure", "positioning measurement gap request", "event triggered L1 measurement report", "Pre-emptive BSR", "Timing Advance report"]
def srCode (kind : String) : Int := (srKinds.idxOf kind : Int)
def triggersSr (kind subject cfg : String) : Act := { verb := "triggers", name := srWord, about := srFor kind subject, value := cfg, numbers := [srCode kind] }
def pendingSr (kind subject cfg : String) : Act := { pendingFact srWord (srFor kind subject) cfg with numbers := [srCode kind] }
def cancelsSr (source : String) : Act := { verb := "cancels", name := srWord, about := source }
/-- The logical channel or the procedure is mapped by RRC to this SR configuration. -/
def srMapping (key cfg : String) : Act := fact "mapped to the SR configuration" cfg key
/-- The pending SR about `source` was triggered by this kind. -/
def srKind (m : Memory) (source : String) (kind : String) : Bool := m.facts.any fun f => f.verb == "is" && f.name == "pending SR" && f.about == source && f.numbers == [srCode kind]
/-- The SR was triggered for this: its configuration is looked up by the logical channel for a BSR or a DSR, else by what triggered it. -/
def srKeyIs (source key : String) : Bool := source == key || source == srFor "BSR" key || source == srFor "DSR" key
/-- The pending SRs, with their configuration. -/
def pendingSrs (m : Memory) : List (String × String) := (m.facts.filter fun f => f.verb == "is" && f.name == "pending SR").map fun f => (f.about, f.value)
/-- The SR was triggered after the assembly of the MAC PDU being transmitted. -/
def afterAssembly (source : String) : Act := fact "SR triggered after the MAC PDU assembly" "" source

def posMgRequest := "Positioning Measurement Gap Activation/Deactivation Request MAC CE"
def consistentLbt := "consistent LBT failure"
def taReportWord := "Timing Advance report"
def dsrWord := "DSR"
def l1ReportWord := "event triggered L1 measurement report"

/-- A BSR MAC CE of this format with the buffer status up to the last event that triggered a BSR before the assembly. -/
def bsrItem (format : String) : String := format ++ " MAC CE up to the last event"
def bsrFormats : List String := ["Long BSR", "Refined Long BSR", "Short BSR", "Extended Long BSR", "Extended Short BSR"]
def preemptiveBsr := "Pre-emptive BSR MAC CE"
def bfrInfoCe := "BFR MAC CE"
def enhancedBfrInfoCe := "Enhanced BFR MAC CE"
def lbtCe := "LBT failure MAC CE"
def lbtForAll := "LBT failure MAC CE for all SCells that triggered consistent LBT failure"
def taReport := "Timing Advance Report MAC CE"
def dsrAnyCe := "DSR MAC CE"
def dsrCeAll := "DSR MAC CE with all PDCP SDUs of the DSR"
def dsrSdusAll := "all PDCP SDUs associated with the DSR"
def l1Report := "Event Triggered L1 Measurement Report MAC CE"
def pduItems : List String := bsrFormats.map bsrItem ++ [preemptiveBsr, bfrInfoCe, enhancedBfrInfoCe, lbtCe, lbtForAll, taReport, dsrAnyCe, dsrCeAll, dsrSdusAll, l1Report]
/-- A MAC PDU is transmitted on a grant of this kind (as in `decides`), carrying these items of `pduItems`, the ones that concern a cell, a BFD-RS set or a logical channel concerning `subject`:
`bsrItem f` a BSR MAC CE of format `f` with the buffer status up to the last event that triggered a BSR before the assembly, `preemptiveBsr`, `bfrInfoCe` (with information for the SCell), `enhancedBfrInfoCe` (an Enhanced or Truncated Enhanced BFR MAC CE for the BFD-RS set, `cell ++ " set " ++ n`),
`lbtCe` (consistent LBT failure for the SCell), `lbtForAll` (consistent LBT failure for all the SCells that triggered it), `taReport`, `dsrAnyCe`, `dsrCeAll` (a DSR MAC CE with the delay information of all PDCP SDUs of the DSR of the logical channel), `dsrSdusAll` (all those PDCP SDUs), `l1Report`. -/
def pduSent (kind : String) (items : List String) (subject : String := "") : Act := { verb := "transmits a MAC PDU", name := kind, about := subject, numbers := flags pduItems items }
/-- The transmitted MAC PDU carries the item; and for this subject. -/
def carries (pdu : Act) (item : String) : Bool := pdu.flagged 0 pduItems item
def carriesFor (pdu : Act) (item subject : String) : Bool := carries pdu item && pdu.about == subject
/-- It carries a Long, Refined Long or Short BSR up to the last event; any BSR MAC CE up to the last event. -/
def bsrUpToLastIn (pdu : Act) : Bool := ["Long BSR", "Refined Long BSR", "Short BSR"].any fun f => carries pdu (bsrItem f)
def anyBsrUpToLastIn (pdu : Act) : Bool := bsrFormats.any fun f => carries pdu (bsrItem f)
def raGrantKind (k : String) : Bool := k == macRarGrant || k == fallbackRarGrant || k == msgAPayload

/-! ## Triggering (SR_COUNTER and the corresponding configuration) -/

def isSrTrigger (s : Step) : Bool := s.saying == .deed && s.act.verb == "triggers" && s.act.name == srWord
def readSrTrigger := look (reacting .srTriggered isSrTrigger)

/-- When an SR is triggered and no other SR is pending for the same SR configuration, SR_COUNTER of that configuration is set to 0. -/
abbrev srCounterReset : Rule (Reaction .srTriggered) where
  sources := [⟨"38.321", "5.4.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := ((pendingSrs x.m).all fun (s, c) => c != x.act.value || s == x.act.about) = true
  demands x := x.fulfils (sets srCounter 0 x.act.value) = true
  respected := { m := {}, act := triggersSr "BSR" "LCH1" "SR0", cause := triggersSr "BSR" "LCH1" "SR0", did := [triggersSr "BSR" "LCH1" "SR0", sets srCounter 0 "SR0"] }
  broken := { m := {}, act := triggersSr "BSR" "LCH1" "SR0", cause := triggersSr "BSR" "LCH1" "SR0", did := [triggersSr "BSR" "LCH1" "SR0"], omitted := [sets srCounter 0 "SR0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srCounterReset.watch : Watch srCounterReset where read := readSrTrigger

/-- The SR configuration of a triggered SR is the one RRC mapped to the logical channel that triggered the BSR or the DSR, or to the SCell beam failure recovery, the beam failure recovery of the BFD-RS set, the consistent LBT failure recovery, the positioning measurement gap request or the event triggered L1 measurement report, when such a configuration exists.
An SR triggered by Pre-emptive BSR or Timing Advance reporting may use any SR configuration. -/
abbrev srConfiguration : Rule (Reaction .srTriggered) where
  sources := [⟨"38.321", "5.4.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.m.facts.any fun f => f.verb == "is" && f.name == "mapped to the SR configuration" && srKeyIs x.act.about f.about) = true
    ∧ x.act.numbers ≠ [srCode "Pre-emptive BSR"] ∧ x.act.numbers ≠ [srCode "Timing Advance report"]
  demands x := (x.m.facts.any fun f => f.verb == "is" && f.name == "mapped to the SR configuration" && srKeyIs x.act.about f.about && f.value == x.act.value) = true
  respected := { m := { facts := [srMapping "LCH1" "SR0"] }, act := triggersSr "BSR" "LCH1" "SR0", cause := triggersSr "BSR" "LCH1" "SR0", did := [triggersSr "BSR" "LCH1" "SR0", sets srCounter 0 "SR0"] }
  broken := { m := { facts := [srMapping "LCH1" "SR0"] }, act := triggersSr "BSR" "LCH1" "SR1", cause := triggersSr "BSR" "LCH1" "SR1", did := [triggersSr "BSR" "LCH1" "SR1", sets srCounter 0 "SR1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srConfiguration.watch : Watch srConfiguration where read := readSrTrigger

/-! ## Cancellation -/

def readPduSent := look (reacting .pduSent (causeIs "transmits a MAC PDU"))

/-- A pending SR is cancelled, with its sr-ProhibitTimer stopped if it runs. -/
def srCancelled {k : On} (x : Reaction k) (s cfg : String) : Bool := x.fulfils (cancelsSr s) && (!x.m.runs srProhibitTimer cfg || x.fulfils (stops srProhibitTimer cfg))

/-- What the transmitted MAC PDU cancels among the pending SRs triggered before its assembly: an SR for BSR when it carries a Long, Refined Long or Short BSR with the buffer status up to the last event that triggered a BSR before the assembly;
an SR of Pre-emptive BSR when it carries that Pre-emptive BSR MAC CE; an SR of beam failure recovery of an SCell when it carries a BFR MAC CE for the SCell; of a BFD-RS set when it carries an (Truncated) Enhanced BFR MAC CE for the set; of consistent LBT failure recovery of an SCell when it carries an LBT failure MAC CE for it. -/
def pduCancels (x : Reaction .pduSent) (s : String) : Bool :=
  !x.m.is (afterAssembly s) &&
  ((srKind x.m s "BSR" && bsrUpToLastIn x.act) || (srKind x.m s "Pre-emptive BSR" && carries x.act preemptiveBsr) || (s == srFor "SCell BFR" x.act.about && carries x.act bfrInfoCe)
   || (s == srFor "BFD-RS set BFR" x.act.about && carries x.act enhancedBfrInfoCe) || (s == srFor consistentLbt x.act.about && carries x.act lbtCe))

/-- When a MAC PDU is transmitted, a pending SR triggered before its assembly is cancelled, and the sr-ProhibitTimer of its configuration stopped if it runs: an SR for BSR when the PDU includes a Long, Refined Long or Short BSR MAC CE with the buffer status up to the last event that triggered a BSR before the assembly (all such SRs);
an SR triggered by Pre-emptive BSR when the PDU contains the relevant Pre-emptive BSR MAC CE; an SR of beam failure recovery of an SCell when the PDU includes a BFR MAC CE with information for this SCell; an SR of beam failure recovery of a BFD-RS set when it includes an Enhanced or Truncated Enhanced BFR MAC CE for that set;
an SR of consistent LBT failure recovery of an SCell when it includes an LBT failure MAC CE indicating consistent LBT failure for this SCell. -/
abbrev srCancelOnPdu : Rule (Reaction .pduSent) where
  sources := [⟨"38.321", "5.4.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := ((pendingSrs x.m).any fun (s, _) => pduCancels x s) = true
  demands x := ((pendingSrs x.m).all fun (s, c) => !pduCancels x s || srCancelled x s c) = true
  respected := { m := { facts := [pendingSr "BSR" "LCH1" "SR0"], timers := [(srProhibitTimer, "SR0")] }, act := pduSent cRnti [bsrItem "Long BSR"], cause := pduSent cRnti [bsrItem "Long BSR"],
                 did := [cancelsSr (srFor "BSR" "LCH1"), stops srProhibitTimer "SR0"] }
  broken := { m := { facts := [pendingSr "BSR" "LCH1" "SR0"], timers := [(srProhibitTimer, "SR0")] }, act := pduSent cRnti [bsrItem "Long BSR"], cause := pduSent cRnti [bsrItem "Long BSR"],
              did := [cancelsSr (srFor "BSR" "LCH1")], omitted := [stops srProhibitTimer "SR0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srCancelOnPdu.watch : Watch srCancelOnPdu where read := readPduSent

/-- What may cancel SRs besides a transmitted MAC PDU: the UL grants that can accommodate all pending data available for transmission (`accommodates`), the deactivation of an SCell, and the cancellation of what triggered an SR. -/
def accommodates : Act := { verb := "has UL grants that can accommodate all pending data available for transmission" }
def sCellDeactivated (c : String) : Act := { verb := "deactivates the SCell", about := c }
def isSrCheck (s : Step) : Bool :=
  (s.saying == .cause && (s.act.verb == accommodates.verb || s.act.verb == "deactivates the SCell"))
  || (s.saying == .deed && s.act.verb == "cancels" && [posMgRequest, consistentLbt, taReportWord, dsrWord, l1ReportWord].contains s.act.name)
def readSrCheck := look (reacting .srCheck isSrCheck)

/-- What the event cancels: all SRs for BSR when the grants can accommodate all pending data; an SR of beam failure recovery of a deactivated SCell or of a BFD-RS set of it; once the event is done, an SR of the positioning measurement gap request whose MAC CE is cancelled,
of consistent LBT failure recovery of an SCell with no consistent LBT failure left triggered for it, of Timing Advance reporting with no report left triggered, of DSR or event triggered L1 measurement report whose trigger is cancelled. -/
def checkCancels (x : Reaction .srCheck) (s : String) : Bool :=
  let a := x.act
  let after : Memory := { x.m with facts := x.m.facts.filter fun f => !(f.name == "pending " ++ a.name && (a.about == "" || f.about == a.about)) }
  if a.verb == accommodates.verb then srKind x.m s "BSR"
  else if a.verb == "deactivates the SCell" then s == srFor "SCell BFR" a.about || (srKind x.m s "BFD-RS set BFR" && x.m.is (fact "BFD-RS set of the SCell" a.about s))
  else (a.name == posMgRequest && srKind x.m s "positioning measurement gap request")
    || (a.name == consistentLbt && s == srFor consistentLbt a.about && !after.is (pendingFact consistentLbt a.about))
    || (a.name == taReportWord && srKind x.m s "Timing Advance report" && !(after.facts.any fun f => f.name == "pending " ++ taReportWord))
    || (a.name == dsrWord && s == srFor dsrWord a.about) || (a.name == l1ReportWord && srKind x.m s "event triggered L1 measurement report")

/-- All pending SRs for BSR are cancelled, with their sr-ProhibitTimer stopped, when the UL grants can accommodate all pending data available for transmission. A pending SR not for BSR is cancelled, with its sr-ProhibitTimer stopped if it runs: for beam failure recovery of an SCell, or of a BFD-RS set of an SCell, when this SCell is deactivated;
for a positioning measurement gap request whose MAC CE that triggered it is cancelled; for consistent LBT failure recovery of an SCell when all consistent LBT failures triggered for it are cancelled; for Timing Advance reporting when all triggered reports are cancelled; for DSR or event triggered L1 measurement report when the one that triggered it is cancelled. -/
abbrev srCancelOnEvent : Rule (Reaction .srCheck) where
  sources := [⟨"38.321", "5.4.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := ((pendingSrs x.m).any fun (s, _) => checkCancels x s) = true
  demands x := ((pendingSrs x.m).all fun (s, c) => !checkCancels x s || srCancelled x s c) = true
  respected := { m := { facts := [pendingSr "SCell BFR" "SCell1" "SR2"] }, act := sCellDeactivated "SCell1", cause := sCellDeactivated "SCell1", did := [cancelsSr (srFor "SCell BFR" "SCell1")] }
  broken := { m := { facts := [pendingSr "SCell BFR" "SCell1" "SR2"] }, act := sCellDeactivated "SCell1", cause := sCellDeactivated "SCell1", omitted := [cancelsSr (srFor "SCell BFR" "SCell1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srCancelOnEvent.watch : Watch srCancelOnEvent where read := readSrCheck

/-! ## Signalling -/

/-- The flags of an evaluation of the pending SRs of an SR configuration: `noValidPucch` no valid PUCCH resource is configured for them; `srOccasionFlag` an SR transmission occasion on the valid PUCCH resource; `gapOverlap` that PUCCH resource overlaps a measurement gap;
the cases that prioritize the SR: `noConflict` it overlaps no UL-SCH resource whose simultaneous transmission with the SR is not allowed by configuration, no SL-SCH and no SL-PRS resource; `withSlSch` the entity can transmit it together with the SL-SCH resource; `lchWins` the case of lch-basedPrioritization (no overlap with a grant of a Random Access Response, of the TEMPORARY_C-RNTI or MSGA payload, an SR for BSR overlapping other UL-SCH resources, the physical layer able to signal it, its logical channel of higher priority than every overlapping grant not de-prioritized and not allowed together with it);
`slThresholds` the case of sl-PrioritizationThres and ul-PrioritizationThres for an SR of 5.22.1.5; `slSchCase` and `slPrsCase` the cases where an SL-SCH or an SL-PRS resource overlaps and the SR wins over it; `lbtFailed` lower layers indicate LBT failure for the signalled SR. -/
def noValidPucch := "no valid PUCCH resource"
def srOccasionFlag := "SR transmission occasion"
def gapOverlap := "overlaps a measurement gap"
def noConflict := "no overlapping resource"
def withSlSch := "together with the SL-SCH transmission"
def lchWins := "prioritized by lch-basedPrioritization"
def slThresholds := "prioritized by the sidelink thresholds"
def slSchCase := "prioritized over the SL-SCH transmission"
def slPrsCase := "prioritized over the SL-PRS transmission"
def srFlags : List String := [noValidPucch, srOccasionFlag, gapOverlap, noConflict, withSlSch, lchWins, slThresholds, slSchCase, slPrsCase, lbtFailed]
def srEvaluation (cfg : String) (fl : List String := []) : Act := { verb := "evaluates its pending SRs", name := cfg, numbers := flags srFlags fl }
def readSrEvaluation := look (reacting .srOccasion (causeIs "evaluates its pending SRs"))
def rachLessHoConfigured (m : Memory) : Bool := m.has "rach-LessHO"
def signalSr := "signal the SR on one valid PUCCH resource for SR"
/-- An overlapping uplink grant whose simultaneous transmission with the SR is allowed by configuration. -/
def simultaneousWithSr (p : String) : Act := fact "allowed together with the SR" "" p
def lbtFailureRecoveryConfig := "lbt-FailureRecoveryConfig"

namespace Reaction
def srFlag (x : Reaction .srOccasion) (f : String) : Bool := x.act.flagged 0 srFlags f
def cfg (x : Reaction .srOccasion) : String := x.act.name
def mine (x : Reaction .srOccasion) : List String := ((pendingSrs x.m).filter (·.2 == x.cfg)).map (·.1)
def toRa (x : Reaction .srOccasion) : Bool := x.srFlag noValidPucch && !x.m.is rachLessLtmOngoing && !rachLessHoConfigured x.m
def eligible (x : Reaction .srOccasion) : Bool := !x.toRa && x.srFlag srOccasionFlag && !x.m.runs srProhibitTimer x.cfg && !x.srFlag gapOverlap
def wins (x : Reaction .srOccasion) : Bool := [noConflict, withSlSch, lchWins, slThresholds, slSchCase, slPrsCase].any x.srFlag
def counter (x : Reaction .srOccasion) : Int := (x.m.number srCounter x.cfg).getD 0
def underMax (x : Reaction .srOccasion) : Bool := match x.m.param "sr-TransMax" x.cfg with | some n => x.counter < n | none => true
end Reaction

/-- For a pending SR without a valid PUCCH resource configured, while no RACH-less LTM cell switch is ongoing and rach-LessHO is not configured, a Random Access procedure is initiated on the SpCell and the pending SR is cancelled. -/
abbrev srWithoutPucch : Rule (Reaction .srOccasion) where
  sources := [⟨"38.321", "5.4.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.toRa = true ∧ x.mine ≠ []
  demands x := x.fulfils (initiates spCell) = true ∧ (x.mine.all fun s => x.fulfils (cancelsSr s)) = true
  respected := { m := { facts := [pendingSr "BSR" "LCH1" "SR0"] }, act := srEvaluation "SR0" [noValidPucch], cause := srEvaluation "SR0" [noValidPucch], did := [initiates spCell, cancelsSr (srFor "BSR" "LCH1")] }
  broken := { m := { facts := [pendingSr "BSR" "LCH1" "SR0"] }, act := srEvaluation "SR0" [noValidPucch], cause := srEvaluation "SR0" [noValidPucch], did := [cancelsSr (srFor "BSR" "LCH1")], omitted := [initiates spCell] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srWithoutPucch.watch : Watch srWithoutPucch where read := readSrEvaluation

/-- At an SR transmission occasion on the valid PUCCH resource of the configuration of a pending SR, with sr-ProhibitTimer not running and no overlap with a measurement gap, the SR transmission is considered prioritized exactly when one of the cases holds: no conflicting UL-SCH, SL-SCH or SL-PRS resource overlaps;
the entity can transmit it with the SL-SCH resource; the case of lch-basedPrioritization; the case of the sidelink thresholds; an overlapping SL-SCH or SL-PRS resource over which the SR wins. Otherwise it is considered de-prioritized. -/
abbrev srPrioritized : Rule (Reaction .srOccasion) where
  sources := [⟨"38.321", "5.4.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.eligible = true ∧ x.mine ≠ []
  demands x := x.exactly (considers srTransmission prioritized x.cfg) x.wins = true ∧ x.exactly (considers srTransmission deprioritized x.cfg) (!x.wins) = true
  respected := { m := { facts := [pendingSr "BSR" "LCH1" "SR0"] }, act := srEvaluation "SR0" [srOccasionFlag, noConflict], cause := srEvaluation "SR0" [srOccasionFlag, noConflict],
                 did := [considers srTransmission prioritized "SR0", instructs signalSr "SR0", sets srCounter 1 "SR0", starts srProhibitTimer "SR0"] }
  broken := { m := { facts := [pendingSr "BSR" "LCH1" "SR0"] }, act := srEvaluation "SR0" [srOccasionFlag], cause := srEvaluation "SR0" [srOccasionFlag],
              did := [considers srTransmission prioritized "SR0", instructs signalSr "SR0", sets srCounter 1 "SR0", starts srProhibitTimer "SR0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srPrioritized.watch : Watch srPrioritized where read := readSrEvaluation

/-- With a prioritized SR transmission, the other overlapping uplink grants are considered de-prioritized, except those allowed together with the SR by configuration; a de-prioritized configured grant with autonomousTx whose PUSCH has started has configuredGrantTimer and cg-RetransmissionTimer of its HARQ process stopped. -/
abbrev srOverGrants : Rule (Reaction .srOccasion) where
  sources := [⟨"38.321", "5.4.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.eligible = true ∧ x.wins = true ∧ x.mine ≠ [] ∧ overlapsOf x.m ≠ []
  demands x := ((overlapsOf x.m).all fun (_, p, _, _, _, auto) =>
    if x.m.is (simultaneousWithSr p) then !x.does (considers uplinkGrant deprioritized p)
    else x.fulfils (considers uplinkGrant deprioritized p) && (!auto || (x.fulfils (stops configuredGrantTimer p) && x.fulfils (stops cgRetxTimer p)))) = true
  respected := { m := { facts := [pendingSr "BSR" "LCH1" "SR0", overlapGrant configuredGrant "PCell HARQ 2" (some 5) false true false] }, act := srEvaluation "SR0" [srOccasionFlag, lchWins], cause := srEvaluation "SR0" [srOccasionFlag, lchWins],
                 did := [considers srTransmission prioritized "SR0", considers uplinkGrant deprioritized "PCell HARQ 2", instructs signalSr "SR0", sets srCounter 1 "SR0", starts srProhibitTimer "SR0"] }
  broken := { m := { facts := [pendingSr "BSR" "LCH1" "SR0", overlapGrant configuredGrant "PCell HARQ 2" (some 5) false true false] }, act := srEvaluation "SR0" [srOccasionFlag, lchWins], cause := srEvaluation "SR0" [srOccasionFlag, lchWins],
              did := [considers srTransmission prioritized "SR0", instructs signalSr "SR0", sets srCounter 1 "SR0", starts srProhibitTimer "SR0"], omitted := [considers uplinkGrant deprioritized "PCell HARQ 2"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srOverGrants.watch : Watch srOverGrants where read := readSrEvaluation

/-- What a prioritized SR transmission asks, and forbids: under sr-TransMax, the SR signalled on one valid PUCCH resource, and SR_COUNTER incremented by 1 with sr-ProhibitTimer started when no LBT failure is indicated, SR_COUNTER only incremented when LBT failure is indicated and lbt-FailureRecoveryConfig is not configured;
at sr-TransMax, RRC told to release PUCCH and SRS for all Serving Cells, configured downlink assignments, uplink grants and PUSCH resources for semi-persistent CSI reporting cleared, and, without rach-LessHO and without an ongoing RACH-less LTM cell switch, a Random Access procedure on the SpCell with all pending SRs cancelled. -/
def srSteps (x : Reaction .srOccasion) : List Act × List Act :=
  let c := x.cfg; let lbt := x.srFlag lbtFailed; let n := x.counter
  if x.underMax then
    ([instructs signalSr c] ++ (if !lbt then [sets srCounter (n + 1) c, starts srProhibitTimer c] else if !x.m.has lbtFailureRecoveryConfig then [sets srCounter (n + 1) c] else []),
     (if lbt then [starts srProhibitTimer c] else []) ++ (if lbt && x.m.has lbtFailureRecoveryConfig then [sets srCounter (n + 1) c] else []) ++ [indicates rrc releasePucch])
  else
    ([indicates rrc releasePucch, indicates rrc releaseSrs, clears assignmentsAndGrants, clears spCsiPusch]
       ++ (if !rachLessHoConfigured x.m && !x.m.is rachLessLtmOngoing then initiates spCell :: (pendingSrs x.m).map (fun (s, _) => cancelsSr s) else []),
     [instructs signalSr c])

/-- With a prioritized SR transmission and SR_COUNTER below sr-TransMax, the physical layer is told to signal the SR on one valid PUCCH resource; without LBT failure indicated, SR_COUNTER is incremented by 1 and sr-ProhibitTimer started; with LBT failure indicated and lbt-FailureRecoveryConfig not configured, SR_COUNTER is only incremented.
Otherwise RRC is told to release PUCCH and SRS for all Serving Cells, all configured downlink assignments and uplink grants and all PUSCH resources for semi-persistent CSI reporting are cleared, and, when rach-LessHO is not configured and no RACH-less LTM cell switch is ongoing, a Random Access procedure is initiated on the SpCell and all pending SRs are cancelled; the SR is not signalled. -/
abbrev srSignalling : Rule (Reaction .srOccasion) where
  sources := [⟨"38.321", "5.4.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.eligible = true ∧ x.wins = true ∧ x.mine ≠ []
  demands x := x.meets (srSteps x).1 = true ∧ x.avoids (srSteps x).2 = true
  respected := { m := { facts := [pendingSr "BSR" "LCH1" "SR0", configured "sr-TransMax" [4] "SR0"] }, act := srEvaluation "SR0" [srOccasionFlag, noConflict], cause := srEvaluation "SR0" [srOccasionFlag, noConflict],
                 did := [considers srTransmission prioritized "SR0", instructs signalSr "SR0", sets srCounter 1 "SR0", starts srProhibitTimer "SR0"] }
  broken := { m := { facts := [pendingSr "BSR" "LCH1" "SR0", configured "sr-TransMax" [4] "SR0"] }, act := srEvaluation "SR0" [srOccasionFlag, noConflict, lbtFailed], cause := srEvaluation "SR0" [srOccasionFlag, noConflict, lbtFailed],
              did := [considers srTransmission prioritized "SR0", instructs signalSr "SR0", sets srCounter 1 "SR0", starts srProhibitTimer "SR0"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def srSignalling.watch : Watch srSignalling where read := readSrEvaluation

/-! ## Stopping a Random Access procedure started for a pending SR -/

/-- A Random Access procedure is ongoing for a pending SR of this kind that had no valid PUCCH resource configured; `raAfterAssembly`: it was initiated after the assembly of the MAC PDU being transmitted. -/
def raForSr (kind subject : String) : Act := { fact "Random Access procedure ongoing for a pending SR without valid PUCCH resource" "" (srFor kind subject) with numbers := [srCode kind] }
def raKind (m : Memory) (s kind : String) : Bool := m.facts.any fun f => f.verb == "is" && f.name == "Random Access procedure ongoing for a pending SR without valid PUCCH resource" && f.about == s && f.numbers == [srCode kind]
def raAfterAssembly := fact "Random Access procedure initiated after the MAC PDU assembly"
def stopsRa : Act := { verb := "stops", name := raProcedure }
def raSources (m : Memory) : List String := aboutsOf m "Random Access procedure ongoing for a pending SR without valid PUCCH resource"

/-- The event allows stopping the Random Access procedure ongoing for a pending SR of this kind. A transmitted MAC PDU counts only on a grant that is not of a Random Access Response or of the MSGA payload: for BSR (procedure initiated before the assembly), when it includes a BSR MAC CE with the buffer status up to the last event before the assembly; for BFR of an SCell, a BFR MAC CE for it;
for BFR of a BFD-RS set, an (Truncated) Enhanced BFR MAC CE for it; for consistent LBT failure recovery, an LBT failure MAC CE for all SCells that triggered it; for Timing Advance report, a Timing Advance Report MAC CE; for DSR, a DSR MAC CE or all PDCP SDUs of the DSR; for event triggered L1 measurement report, such a (Truncated) MAC CE.
Other events: for BSR, grants that can accommodate all pending data (procedure initiated before the assembly); for BFR of an SCell, its deactivation with all triggered BFRs for SCells cancelled; for consistent LBT failure recovery, all SCells that triggered it deactivated; for the positioning measurement gap request, its MAC CE cancelled; for DSR, all its PDCP SDUs discarded. -/
def raStopReason (m : Memory) (cause : Act) (s : String) : Bool :=
  let sent := cause.verb == "transmits a MAC PDU" && !raGrantKind cause.name
  let early := !m.is raAfterAssembly
  (raKind m s "BSR" && early && ((sent && anyBsrUpToLastIn cause) || cause.verb == accommodates.verb))
  || (s == srFor "SCell BFR" cause.about && ((sent && carries cause bfrInfoCe) || (cause.verb == "deactivates the SCell" && !(m.facts.any fun f => f.name == "pending BFR"))))
  || (s == srFor "BFD-RS set BFR" cause.about && sent && carries cause enhancedBfrInfoCe)
  || (raKind m s "consistent LBT failure" && ((sent && carries cause lbtForAll) || m.is (fact "all SCells that triggered consistent LBT failure recovery deactivated")))
  || (raKind m s "positioning measurement gap request" && m.is (fact "Positioning Measurement Gap Activation/Deactivation Request MAC CE cancelled"))
  || (raKind m s "Timing Advance report" && sent && carries cause taReport)
  || (raKind m s dsrWord && ((sent && (carries cause dsrAnyCe || carriesFor cause dsrSdusAll (cause.about) && s == srFor dsrWord cause.about)) || m.is (fact "all PDCP SDUs associated with the DSR discarded")))
  || (raKind m s "event triggered L1 measurement report" && sent && carries cause l1Report)

/-- When the Random Access procedure ongoing for a pending SR without valid PUCCH resource meets one of the conditions of its kind, the MAC entity may stop it. -/
abbrev raStopMay : Rule (Reaction .pduSent) where
  sources := [⟨"38.321", "5.4.4"⟩]
  strength := .may
  actors := ["MAC entity"]
  applies x := x.m.ongoing = true ∧ ((raSources x.m).any fun s => raStopReason x.m x.act s) = true
  demands x := x.does stopsRa = true
  respected := { m := { ongoing := true, facts := [raForSr "BSR" "LCH1"] }, act := pduSent cRnti [bsrItem "Short BSR"], cause := pduSent cRnti [bsrItem "Short BSR"], did := [stopsRa] }
  broken := { m := { ongoing := true, facts := [raForSr "BSR" "LCH1"] }, act := pduSent cRnti [bsrItem "Short BSR"], cause := pduSent cRnti [bsrItem "Short BSR"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def raStopMay.watch : Watch raStopMay where read := readPduSent

def isRaStop (s : Step) : Bool := s.saying == .deed && s.act.verb == "stops" && s.act.name == raProcedure
def readRaStop := look (reacting .raStopped isRaStop)

/-- A stop that another clause asks for: the reset of the MAC entity (5.12), or the deactivation of the SCell of the procedure by a MAC CE or by the expiry of its sCellDeactivationTimer (5.9). -/
def stopElsewhere (m : Memory) (cause : Act) : Bool :=
  (cause.verb == "is told by upper layers" && cause.name == "reset of the MAC entity")
  || (cause.verb == "receives the MAC CE" && (cause.name == "SCell Activation/Deactivation" || cause.name == "Enhanced SCell Activation/Deactivation") && cause.numbers.head? == some 0 && cause.about == m.raCell)
  || (cause.verb == "expires" && cause.name == "sCellDeactivationTimer" && cause.about == m.raCell)

/-- The MAC entity stops a Random Access procedure ongoing for a pending SR without valid PUCCH resource only when one of the conditions of 5.4.4 for its kind holds at the event that leads to the stop. A stop that the reset of the entity or the deactivation of the SCell asks for is not judged here. -/
abbrev raStopOnlyIf : Rule (Reaction .raStopped) where
  sources := [⟨"38.321", "5.4.4"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := raSources x.m ≠ [] ∧ stopElsewhere x.m x.cause = false
  demands x := ((raSources x.m).any fun s => raStopReason x.m x.cause s) = true
  respected := { m := { ongoing := true, facts := [raForSr "BSR" "LCH1"] }, act := stopsRa, cause := pduSent cRnti [bsrItem "Short BSR"], did := [stopsRa] }
  broken := { m := { ongoing := true, facts := [raForSr "BSR" "LCH1"] }, act := stopsRa, cause := pduSent macRarGrant [bsrItem "Short BSR"], did := [stopsRa] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def raStopOnlyIf.watch : Watch raStopOnlyIf where read := readRaStop

end FiveG.Mac
