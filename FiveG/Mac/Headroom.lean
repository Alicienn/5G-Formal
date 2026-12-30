import FiveG.Mac.Reports

/-! Power Headroom Reporting (38.321 5.4.6).

A PHR is triggered by the deed `triggers "PHR"`; an MPE P-MPR report by `triggers "MPE P-MPR report"` about the FR2 Serving Cell. The course states each pending (`pendingFact`) until it is cancelled.
What the entity obtains from the physical layer for a Serving Cell is the deed `obtainsValue field cell`. The cells that a Multiple Entry PHR covers (activated, with configured uplink, of a MAC entity whose active DL BWP is not dormant, or of the E-UTRA MAC entity) are stated by `phrCell`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Words -/

def phrWord := "PHR"
def mpeReport := "MPE P-MPR report"
def phrPeriodicTimer := "phr-PeriodicTimer"
def phrProhibitTimer := "phr-ProhibitTimer"
def mpeProhibitTimer := "mpe-ProhibitTimer"
def obtainsValue (field cell : String) : Act := { verb := "obtains from the physical layer", name := field, about := cell }
def type1 := "Type 1 power headroom"
def twoType1 := "two Type 1 power headroom values"
def type3 := "Type 3 power headroom"
def type2 := "Type 2 power headroom"
def type1RealFirst := "Type 1 power headroom of the real PUSCH of the first TCI-State or TCI-UL-State"
def type1RealSecond := "Type 1 power headroom of the real PUSCH of the second TCI-State or TCI-UL-State"
def type1FirstReal := "Type 1 power headroom of the first real transmission"
def type1RefFirst := "Type 1 power headroom of the reference PUSCH of the first TCI-State or TCI-UL-State"
def type1RefLowSet := "Type 1 power headroom of the reference PUSCH of the SRS-ResourceSet with the lower SRS-resourceSetID"
def pcmaxFc := "PCMAX,f,c"
def pcmaxAssumed := "PCMAX,f,c for assumed PUSCH"
def twoPcmax := "two PCMAX,f,c,k"
def pcmaxFirst := "PCMAX,f,c of the PUSCH of the first TCI-State or TCI-UL-State"
def pcmaxSecond := "PCMAX,f,c of the PUSCH of the second TCI-State or TCI-UL-State"
def mpe := "MPE"
def twoMpe := "two MPEk"
def mpeFirst := "MPE of the PUSCH of the first TCI-State or TCI-UL-State"
def mpeSecond := "MPE of the PUSCH of the second TCI-State or TCI-UL-State"
def mpeI := "MPEi"
def resourceI := "Resourcei"
def dpc := "DPC"
/-- Facts about a Serving Cell for the PHR. -/
def phrCell (c : String) : Act := fact "activated Serving Cell counted in the Multiple Entry PHR" "" c
def multipanel (c : String) : Act := fact "configured with multipanelSchemeSDM or multipanelSchemeSFN" "" c
def mtrpRepetition (c : String) : Act := fact "configured with multiple TRP PUSCH repetition" "" c
def cellTwoPhr (c : String) : Act := fact "of a MAC entity configured with twoPHRMode" "" c
def realPusch (c : String) : Act := fact "real PUSCH transmission at the slot of the PHR MAC CE" "" c
def firstTciReal (c : String) : Act := fact "first TCI-State or TCI-UL-State applied for a real PUSCH transmission" "" c
def secondTciReal (c : String) : Act := fact "second TCI-State or TCI-UL-State applied for a real PUSCH transmission" "" c
def ulAllocated (c : String) : Act := fact "UL resources allocated for transmission on" "" c
def otherUlAllocated (c : String) : Act := fact "the other MAC entity has UL resources allocated for transmission on" "" c
def onFr2 (c : String) : Act := fact "operating on FR2" "" c
def onFr1 (c : String) : Act := fact "operating on FR1" "" c
def ofOtherEntity (c : String) : Act := fact "associated with the other MAC entity" "" c
def dynamicTp (c : String) : Act := fact "dynamicTransformPrecoderFieldPresenceDCI enabled in the active BWP" "" c
def assumedAvailable (c : String) : Act := fact "PCMAX,f,c for assumed PUSCH available" "" c
def otherEntityMpe (c : String) : Act := fact "of a MAC entity configured with mpe-Reporting-FR2" "" c
def ueMtrpType1 := fact "supports mTRP-PUSCH-PHR-Type1-Reporting-r17"
def dpcTriggered := fact "power class change reporting triggered"
def otherIsEutra := fact "the other MAC entity is an E-UTRA MAC entity"
def eutraSpCell := "SpCell of the E-UTRA MAC entity"
def firstSinceReset := fact "first UL resource allocated for a new transmission since the last MAC reset"
def phrCe := "MAC CE for PHR"

/-! ## Triggering -/

/-- The events of 5.4.6, as causes: `phrEvent kind value`; flags of the event are facts of the memory where they matter. -/
def phrEvent (kind : String) (value : Int := 0) (c : String := "") : Act := { verb := "has a power headroom event", name := kind, numbers := [value], about := c }
def pathlossChange := "path loss change for a pathloss reference RS of an activated non-dormant Serving Cell since the last PHR"
def configuresPhr := "configuration or reconfiguration of the power headroom reporting functionality"
def disablesPhr := "configuration that disables the power headroom reporting functionality"
def sCellActivation := "activation of an SCell with configured uplink whose firstActiveDownlinkBWP-Id is not dormant BWP"
def scgActivation := "activation of an SCG"
def psCellAddition := "addition of the PSCell"
def backoffChange := "change of the required power backoff of a Serving Cell with UL resources or PUCCH since the last PHR with them"
def dormantToActive := "switch of an SCell with configured uplink from dormant BWP to non-dormant DL BWP"
def dutyCycle := "uplink duty cycle exceedance or return to the power class"
def mpeAbove := "measured P-MPR of an activated FR2 Serving Cell at or above mpe-Threshold since the last PHR"
def mpeChange := "change of the measured P-MPR of an activated FR2 Serving Cell since the last PHR due to it"
def scgDeactivated := fact "SCG deactivated"
def ulForNew := fact "UL resources for new transmission"
def isPhrEvent (s : Step) : Bool := (s.saying == .cause && (s.act.verb == "has a power headroom event" || (s.act.verb == "expires" && s.act.name == phrPeriodicTimer)))
def readPhrEvent := look (reacting .phrEvent isPhrEvent)

/-- What the event triggers: a PHR, or an MPE P-MPR report about the cell (the event's `about`), or nothing. -/
def phrTriggered (x : Reaction .phrEvent) : Option Act :=
  let m := x.m; let k := x.act.name; let v := (x.act.at 0).getD 0
  let factor := (m.param "phr-Tx-PowerFactorChange").getD 0
  let prohibitOver := !m.runs phrProhibitTimer
  if x.act.verb == "expires" then some (triggersReport phrWord)
  else if k == pathlossChange || k == backoffChange then (if prohibitOver && m.is ulForNew && v > factor then some (triggersReport phrWord) else none)
  else if k == configuresPhr || k == sCellActivation || k == scgActivation || k == dormantToActive then some (triggersReport phrWord)
  else if k == psCellAddition then (if m.is scgDeactivated then none else some (triggersReport phrWord))
  else if k == dutyCycle then (if m.has "dpc-Reporting-FR1" then some (triggersReport phrWord) else none)
  else if k == mpeAbove || k == mpeChange then
    (if m.has "mpe-Reporting-FR2" && !m.runs mpeProhibitTimer && (k == mpeAbove || v > factor) then some (triggersReport mpeReport x.act.about) else none)
  else none

/-- A PHR is triggered exactly at these events: phr-ProhibitTimer expired and, with UL resources for new transmission, a path loss change of more than phr-Tx-PowerFactorChange dB for a pathloss reference of an activated Serving Cell (active DL BWP not dormant) since the last PHR;
phr-PeriodicTimer expiry; configuration or reconfiguration of the function, not to disable it; activation of an SCell with configured uplink whose firstActiveDownlinkBWP-Id is not dormant BWP; activation of an SCG; addition of the PSCell unless the SCG is deactivated;
phr-ProhibitTimer expired and, with UL resources for new transmission, a change of more than phr-Tx-PowerFactorChange dB of the required power backoff of a cell with UL resources or PUCCH; switch of an SCell with configured uplink from dormant BWP to a non-dormant DL BWP; with dpc-Reporting-FR1, uplink duty cycle exceedance or return to the power class;
with mpe-Reporting-FR2 and mpe-ProhibitTimer not running, the measured P-MPR of an activated FR2 cell at or above mpe-Threshold, or changed by more than phr-Tx-PowerFactorChange dB since the last PHR due to it (an MPE P-MPR report). -/
abbrev phrTrigger : Rule (Reaction .phrEvent) where
  sources := [⟨"38.321", "5.4.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.verb ≠ ""
  demands x := (match phrTriggered x with | some a => x.fulfils a | none => true) = true
    ∧ (x.did.all fun a => !(a.verb == "triggers" && (a.name == phrWord || a.name == mpeReport)) || (phrTriggered x).any fun b => b.like a) = true
  respected := { m := { facts := [configured "phr-Tx-PowerFactorChange" [3], ulForNew] }, act := phrEvent pathlossChange 4, cause := phrEvent pathlossChange 4, did := [triggersReport phrWord] }
  broken := { m := { facts := [configured "phr-Tx-PowerFactorChange" [3], ulForNew], timers := [(phrProhibitTimer, "")] }, act := phrEvent pathlossChange 4, cause := phrEvent pathlossChange 4, did := [triggersReport phrWord] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def phrTrigger.watch : Watch phrTrigger where read := readPhrEvent

/-! ## At a new transmission -/

/-- At the first UL resource allocated for a new transmission since the last MAC reset, phr-PeriodicTimer starts. -/
abbrev phrFirstResource : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is firstSinceReset = true
  demands x := x.fulfils (starts phrPeriodicTimer) = true
  respected := { m := { facts := [firstSinceReset] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, did := [starts phrPeriodicTimer] }
  broken := { m := { facts := [firstSinceReset] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, omitted := [starts phrPeriodicTimer] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def phrFirstResource.watch : Watch phrFirstResource where read := readTx

def phrPending (x : Reaction .newTransmission) : Bool := pendingOf x phrWord || pendingOf x mpeReport
def phrDue (x : Reaction .newTransmission) : Bool := phrPending x && x.m.is (fits phrCe)
def twoMode (m : Memory) : Bool := m.has "twoPHRMode"
def anyCell (m : Memory) (f : String → Act) : Bool := m.facts.any fun a => a.verb == "is" && m.is (f a.about)
def multiple (m : Memory) : Bool := m.param "multiplePHR" == some 1

/-- The PHR MAC CE the entity generates: with multiplePHR true, the Enhanced Multiple Entry PHR with mpe-Reporting-FR2-r17; else with twoPHRMode, the Enhanced Multiple Entry PHR for multiple TRP STx2P when a cell is configured with multipanelSchemeSDM or SFN, for multiple TRP when one is configured with multiple TRP PUSCH repetition;
else the Multiple Entry PHR with assumed PUSCH with phr-AssumedPUSCH-Reporting; else the Multiple Entry PHR. Without it, the Single Entry counterparts, where the conditions look at the Serving Cell of the report. -/
def phrFormat (m : Memory) : String :=
  if multiple m then
    if m.has "mpe-Reporting-FR2-r17" then "MAC CE for Enhanced Multiple Entry PHR"
    else if twoMode m && anyCell m multipanel then "MAC CE for Enhanced Multiple Entry PHR for multiple TRP STx2P"
    else if twoMode m && anyCell m mtrpRepetition then "MAC CE for Enhanced Multiple Entry PHR for multiple TRP"
    else if m.has "phr-AssumedPUSCH-Reporting" then "MAC CE for Multiple Entry PHR with assumed PUSCH"
    else "MAC CE for Multiple Entry PHR"
  else
    if m.has "mpe-Reporting-FR2-r17" then "MAC CE for Enhanced Single Entry PHR"
    else if twoMode m && m.is (multipanel "PCell") then "MAC CE for Enhanced Single Entry PHR for multiple TRP STx2P"
    else if twoMode m && m.is (mtrpRepetition "PCell") then "MAC CE for Enhanced Single Entry PHR for multiple TRP"
    else if m.has "phr-AssumedPUSCH-Reporting" then "MAC CE for Single Entry PHR with assumed PUSCH"
    else "MAC CE for Single Entry PHR"
def phrItems (x : Reaction .newTransmission) : List Act := x.items.filter fun a => (classOf a) == some 9

/-- While a PHR is triggered and not cancelled and the allocated UL resources of a new transmission can accommodate the configured PHR MAC CE plus its subheader as a result of LCP, the Multiplexing and Assembly procedure generates and transmits the PHR MAC CE of the configured format, based on the values the physical layer reports:
with multiplePHR true, the Enhanced Multiple Entry PHR with mpe-Reporting-FR2-r17, else with twoPHRMode the Enhanced Multiple Entry PHR for multiple TRP STx2P when a Serving Cell is configured with multipanelSchemeSDM or SFN, for multiple TRP when one is configured with multiple TRP PUSCH repetition, else the Multiple Entry PHR with assumed PUSCH with phr-AssumedPUSCH-Reporting, else the Multiple Entry PHR;
without multiplePHR true, the Single Entry counterparts in the same order, the conditions looking at the Serving Cell. -/
abbrev phrGeneration : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := phrDue x = true
  demands x := x.does (includes (phrFormat x.m)) = true ∧ ((phrItems x).all fun a => a.name == phrFormat x.m) = true
  respected := { m := { facts := [pendingFact phrWord "", fits phrCe] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 did := [obtainsValue type1 "PCell", obtainsValue pcmaxFc "PCell", includes "MAC CE for Single Entry PHR", starts phrPeriodicTimer, starts phrProhibitTimer, cancelsReport phrWord] }
  broken := { m := { facts := [pendingFact phrWord "", fits phrCe, configured "multiplePHR" [1]] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
              did := [obtainsValue type1 "PCell", obtainsValue pcmaxFc "PCell", includes "MAC CE for Single Entry PHR", starts phrPeriodicTimer, starts phrProhibitTimer, cancelsReport phrWord] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def phrGeneration.watch : Watch phrGeneration where read := readTx

/-- What a Multiple Entry PHR asks the entity to obtain for a Serving Cell, as a list of needs, each met by one of its fields. -/
def multiNeeds (m : Memory) (c : String) : List (List String) :=
  let mp := m.is (multipanel c); let rep := m.is (mtrpRepetition c); let two := m.is (cellTwoPhr c); let own := !m.is (ofOtherEntity c)
  let real := m.has "phr-ModeOtherCG" && m.param "phr-ModeOtherCG" == some 1
  let alloc := m.is (ulAllocated c) || (m.is (otherUlAllocated c) && real)
  let fr2 := m.is (onFr2 c); let fr1 := m.is (onFr1 c)
  let mpeCfg := if own then m.has "mpe-Reporting-FR2" else m.is (otherEntityMpe c)
  let ph : List (List String) :=
    if twoMode m then
      (if mp && two then [[twoType1]] else if rep && two then (if m.is ueMtrpType1 then [[twoType1]] else [[twoType1, type3]]) else [[type1, type3]])
    else if (rep || mp) && two then
      (if m.is (realPusch c) then (if mp then (if m.is (firstTciReal c) then [[type1RealFirst]] else [[type1RealSecond]]) else [[type1FirstReal]])
       else (if mp then [[type1RefFirst]] else if m.is ueMtrpType1 then [[type1RefLowSet]] else [[type1RefLowSet, type3]]))
    else [[type1, type3]]
  let fields : List (List String) :=
    if m.has "phr-AssumedPUSCH-Reporting" then
      (if alloc then (if m.is (dynamicTp c) && m.is (assumedAvailable c) then [[pcmaxAssumed]] else []) ++ [[pcmaxFc]] ++ (if m.has "mpe-Reporting-FR2" && fr2 && own then [[mpe]] else []) else [])
    else if twoMode m && anyCell m multipanel && mp && two then [[twoPcmax]] ++ (if mpeCfg && fr2 then [[twoMpe]] else [])
    else if (!twoMode m || anyCell m mtrpRepetition) && mp && two then
      (if m.is (firstTciReal c) then [[pcmaxFirst]] ++ (if mpeCfg && fr2 then [[mpeFirst]] else [])
       else if m.is (secondTciReal c) then [[pcmaxSecond]] ++ (if mpeCfg && fr2 then [[mpeSecond]] else []) else [])
    else if alloc then
      [[pcmaxFc]] ++ (if m.has "mpe-Reporting-FR2" && fr2 && own then [[mpe]] else []) ++ (if m.has "mpe-Reporting-FR2-r17" && fr2 && own then [[mpeI], [resourceI]] else [])
        ++ (if m.has "dpc-Reporting-FR1" && m.is dpcTriggered && fr1 && own then [[dpc]] else [])
    else []
  ph ++ fields

/-- What a Single Entry PHR asks the entity to obtain for the PCell. -/
def singleNeeds (m : Memory) : List (List String) :=
  let c := "PCell"
  (if twoMode m && (anyCell m mtrpRepetition || anyCell m multipanel) then [[twoType1]] else [[type1]])
  ++ (if m.has "phr-AssumedPUSCH-Reporting" && m.is (dynamicTp c) && m.is (assumedAvailable c) then [[pcmaxAssumed]] else [])
  ++ (if twoMode m && m.is (multipanel c) then [[twoPcmax]] ++ (if m.has "mpe-Reporting-FR2" && m.is (onFr2 c) then [[twoMpe]] else [])
      else [[pcmaxFc]] ++ (if m.has "mpe-Reporting-FR2" && m.is (onFr2 c) then [[mpe]] else []) ++ (if m.has "mpe-Reporting-FR2-r17" && m.is (onFr2 c) then [[mpeI], [resourceI]] else [])
        ++ (if m.has "dpc-Reporting-FR1" && m.is (onFr1 c) then [[dpc]] else []))

/-- The cells of a Multiple Entry PHR. -/
def phrCells (m : Memory) : List String := aboutsOf m "activated Serving Cell counted in the Multiple Entry PHR"
def needsMet {k : On} (x : Reaction k) (c : String) (needs : List (List String)) : Bool := needs.all fun alts => alts.any fun f => x.fulfils (obtainsValue f c)

/-- Before a PHR MAC CE is generated, the entity obtains from the physical layer, for a Multiple Entry PHR and for each activated Serving Cell with configured uplink of any MAC entity whose active DL BWP is not dormant and each one of the E-UTRA MAC entity: the power headroom values that the table of 5.4.6 gives for twoPHRMode, multipanelSchemeSDM or SFN, multiple TRP PUSCH repetition, real or reference PUSCH and the TCI-State applied
(Type 1 or Type 3 where it leaves the choice), and the PCMAX,f,c, MPE, MPEi, Resourcei and DPC fields it gives for phr-AssumedPUSCH-Reporting, UL resources allocated, FR1 or FR2 and the reporting configured; with phr-Type2OtherCell true and an E-UTRA other MAC entity, the Type 2 power headroom of its SpCell, and with phr-ModeOtherCG real its PCMAX,f,c.
For a Single Entry PHR, the Type 1 power headroom of the PCell (two values with twoPHRMode for multiple TRP PUSCH repetition or multipanelSchemeSDM or SFN), the PCMAX,f,c for assumed PUSCH where enabled and available, and the PCMAX,f,c (two with twoPHRMode and multipanel), MPE, MPEi, Resourcei and DPC fields that apply. -/
abbrev phrValues : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := phrDue x = true
  demands x :=
    if multiple x.m then
      ((phrCells x.m).all fun c => needsMet x c (multiNeeds x.m c)) = true
      ∧ (!(x.m.param "phr-Type2OtherCell" == some 1 && x.m.is otherIsEutra) || needsMet x eutraSpCell ([[type2]] ++ (if x.m.param "phr-ModeOtherCG" == some 1 then [[pcmaxFc]] else []))) = true
    else needsMet x "PCell" (singleNeeds x.m) = true
  respected := { m := { facts := [pendingFact phrWord "", fits phrCe] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 did := [obtainsValue type1 "PCell", obtainsValue pcmaxFc "PCell", includes "MAC CE for Single Entry PHR", starts phrPeriodicTimer, starts phrProhibitTimer, cancelsReport phrWord] }
  broken := { m := { facts := [pendingFact phrWord "", fits phrCe] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
              did := [obtainsValue type1 "PCell", includes "MAC CE for Single Entry PHR", starts phrPeriodicTimer, starts phrProhibitTimer, cancelsReport phrWord], omitted := [obtainsValue pcmaxFc "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def phrValues.watch : Watch phrValues where read := readTx

/-- When the PHR MAC CE is generated: phr-PeriodicTimer and phr-ProhibitTimer start or restart and all triggered PHRs are cancelled; for an MPE P-MPR report, mpe-ProhibitTimer also starts or restarts and the triggered MPE P-MPR reporting is cancelled for the Serving Cells in the PHR MAC CE. -/
abbrev phrAfterReport : Rule (Reaction .newTransmission) where
  sources := [⟨"38.321", "5.4.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := phrDue x = true
  demands x := x.meets [starts phrPeriodicTimer, starts phrProhibitTimer] = true ∧ (!pendingOf x phrWord || x.fulfils (cancelsReport phrWord)) = true
    ∧ (!pendingOf x mpeReport || (x.fulfils (starts mpeProhibitTimer) && (aboutsOf x.m ("pending " ++ mpeReport)).all fun c => x.fulfils (cancelsReport mpeReport c))) = true
  respected := { m := { facts := [pendingFact phrWord "", fits phrCe] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
                 did := [obtainsValue type1 "PCell", obtainsValue pcmaxFc "PCell", includes "MAC CE for Single Entry PHR", starts phrPeriodicTimer, starts phrProhibitTimer, cancelsReport phrWord] }
  broken := { m := { facts := [pendingFact phrWord "", fits phrCe] }, act := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100, cause := txInfo cRnti "PCell" "PCell HARQ 0" 1 14 0 false (-1) (-1) (-1) 100,
              did := [obtainsValue type1 "PCell", obtainsValue pcmaxFc "PCell", includes "MAC CE for Single Entry PHR", starts phrPeriodicTimer, starts phrProhibitTimer], omitted := [cancelsReport phrWord] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def phrAfterReport.watch : Watch phrAfterReport where read := readTx

/-- During an ongoing SDT procedure, when the UL grants can accommodate all pending data available for transmission but not, in addition, the PHR MAC CE plus its subheader, all triggered PHRs are cancelled. -/
abbrev phrSdtCancel : Rule (Reaction .srCheck) where
  sources := [⟨"38.321", "5.4.6"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.verb = accommodates.verb ∧ leavesOut x.act phrCe = true ∧ x.m.is sdtOngoing = true ∧ (aboutsOf x.m ("pending " ++ phrWord) ≠ [] ∨ aboutsOf x.m ("pending " ++ mpeReport) ≠ [])
  demands x := ((aboutsOf x.m ("pending " ++ phrWord)).all fun c => x.fulfils (cancelsReport phrWord c)) = true ∧ ((aboutsOf x.m ("pending " ++ mpeReport)).all fun c => x.fulfils (cancelsReport mpeReport c)) = true
  respected := { m := { facts := [pendingFact phrWord "", sdtOngoing] }, act := accommodatesBut [phrCe], cause := accommodatesBut [phrCe], did := [cancelsReport phrWord] }
  broken := { m := { facts := [pendingFact phrWord "", sdtOngoing] }, act := accommodatesBut [phrCe], cause := accommodatesBut [phrCe], omitted := [cancelsReport phrWord] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def phrSdtCancel.watch : Watch phrSdtCancel where read := readSrCheck

end FiveG.Mac
