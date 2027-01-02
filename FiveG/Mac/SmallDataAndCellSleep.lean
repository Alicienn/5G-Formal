import FiveG.Mac.LaterProcedures

/-! Small Data Transmission (38.321 5.27), and the cell DTX and DRX (5.34).

## How a course says it

* Upper layers initiate an SDT procedure: the cause `sdtInitiated moSdt` or `sdtInitiated mtSdt`. While it is ongoing, the fact `sdtOngoing` holds, with `sdtFor moSdt` or `sdtFor mtSdt`, and `sdtByRa` once its Random Access procedure is successfully completed, `sdtByCg` once its initial CG-SDT transmission is performed.
* The data volume pending on the RBs configured for SDT is the fact `sdtVolume bytes`. A logical channel with data has `dataOf lc bytes`.
* Cell DTX or DRX is activated on a cell: the fact `cellSleepOn word cell`, `word` one of `cellDtx` and `cellDrx`. The cell is in its Active Period while cellDTX-DRX-onDurationTimer runs for it. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## SDT: the start -/

def moSdt := "MO-SDT"
def mtSdt := "MT-SDT"
def sdtInitiated (kind : String) : Act := { fromUpper "SDT procedure" with value := kind }
def isSdtStart (s : Step) : Bool := s.saying == .cause && (s.act == sdtInitiated moSdt || s.act == sdtInitiated mtSdt)
def maxToNextCg := "MAX_DURATION_TO_NEXT_CG_OCCASION"
def rsrpThreshold := "RSRP_THRESHOLD"
def moMaxParam := "cg-SDT-MaxDurationToNextCG-Occasion"
def mtMaxParam := "cg-MT-SDT-MaxDurationToNextCG-Occasion"
def sdtRsrpParam := "sdt-RSRP-Threshold"
def mtSdtRsrpParam := "mt-SDT-RSRP-Threshold"
def sdtVolumeParam := "sdt-DataVolumeThreshold"
def leastOf : List Int → Option Int
  | [] => none
  | a :: l => some (l.foldl min a)
/-- The logical channels with data. -/
def busyChannels (m : Memory) : List String := (m.facts.filter fun f => f.verb == "knows" && f.name == "data available for transmission" && f.num.any (0 < ·)).map (·.about)
/-- The values of the two variables, `none` when they are not set. -/
def sdtMaxDuration (m : Memory) (kind : String) : Option Int := if kind == moSdt then leastOf ((busyChannels m).filterMap fun lc => m.param moMaxParam lc) else m.param mtMaxParam
def sdtRsrpThreshold (m : Memory) (kind : String) : Option Int := if kind == moSdt then m.param sdtRsrpParam else (m.param mtSdtRsrpParam) <|> m.param sdtRsrpParam
def givesOrNot {k : String} (x : Answer k) (var : String) (v : Option Int) : Bool := match v with
  | some n => x.gives var n ""
  | none => !x.did.any fun a => a.verb == "sets" && a.name == var

def sdtAccepted := "conditions for initiating the SDT procedure fulfilled"
def sdtRefused := "conditions for initiating the SDT procedure not fulfilled"
def sdtVolume (v : Int) : Act := known "data volume pending on the RBs configured for SDT" v

/-- When upper layers initiate the SDT procedure for MO-SDT, MAX_DURATION_TO_NEXT_CG_OCCASION is set to the shortest cg-SDT-MaxDurationToNextCG-Occasion among the logical channels that have it configured and have data for transmission, and RSRP_THRESHOLD to sdt-RSRP-Threshold. For MT-SDT, the first is set to cg-MT-SDT-MaxDurationToNextCG-Occasion, and the second to mt-SDT-RSRP-Threshold, or to sdt-RSRP-Threshold when that one is not configured. A variable whose parameter is not configured is not set. -/
abbrev sdtVariables : Rule (Answer "sdtVariables") where
  sources := [⟨"38.321", "5.27.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := givesOrNot x maxToNextCg (sdtMaxDuration x.m x.act.value) = true ∧ givesOrNot x rsrpThreshold (sdtRsrpThreshold x.m x.act.value) = true
  respected := answer _ (sdtInitiated moSdt) [sets maxToNextCg 20, sets rsrpThreshold (-10500), selects carrier nul, indicates upper sdtRefused] { facts := [dataOf "LCH4" 50, dataOf "LCH5" 10, configured moMaxParam [40] "LCH4", configured moMaxParam [20] "LCH5", configured moMaxParam [5] "LCH6", configured sdtRsrpParam [-10500], sdtVolume 60, configured sdtVolumeParam [1000], rsrpNow (-9000)] }
  broken := answer _ (sdtInitiated mtSdt) [sets rsrpThreshold (-10500)] { facts := [configured mtSdtRsrpParam [-11000], configured sdtRsrpParam [-10500]] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdtVariables.watch : Watch sdtVariables where read := look (answeringAll "sdtVariables" (isSdtStart))

/-- CG-SDT is configured on this carrier; its TA is valid (5.27.2) in the first available CG occasion for the initial transmission; an SSB configured for CG-SDT has its SS-RSRP above cg-SDT-RSRP-ThresholdSSB. -/
def cgSdtOn (carrier : String) : Act := fact "configured with CG-SDT on the carrier" "" carrier
def cgSdtTaGood := fact "in possession of a valid TA for CG-SDT at the first CG occasion"
def cgSdtSsbGood := fact "in reach of an SSB above the threshold of CG-SDT"
/-- configuredGrantType1Allowed is configured for CG-SDT on this logical channel, with a value other than true. -/
def cgNotAllowed (lc : String) : Act := fact "configured for CG-SDT without configuredGrantType1Allowed true" "" lc
/-- The time from the initiation to the first available CG occasion for the initial CG-SDT transmission. -/
def timeToCg (t : Int) : Act := known "time to the first CG occasion for CG-SDT" t
/-- A set of Random Access resources for RA-SDT is configured on the BWP of the initial uplink (of initialUplinkBWP-RedCap for an (e)RedCap UE that has it) of this carrier, and clause 5.1.1b can select it. -/
def raSdtSetOn (carrier : String) : Act := fact "in possession of a selectable set of Random Access resources for RA-SDT" "" carrier

/-- SDT may go on, by the data volume (for MO-SDT only) and by the RSRP. -/
def sdtAdmitted (m : Memory) (kind : String) : Bool :=
  (kind == mtSdt || (match m.knows "data volume pending on the RBs configured for SDT", m.param sdtVolumeParam with | some v, some t => v ≤ t | _, _ => false))
  && (match sdtRsrpThreshold m kind with | none => true | some t => (rsrpOf m).any (t < ·))
def sdtCarrier (m : Memory) : String := if m.is (withSul (spCellName m)) && (match rsrpOf m, m.param "rsrp-ThresholdSSB-SUL" with | some r, some t => r < t | _, _ => false) then sul else nul
def cgSdtChosen (m : Memory) (kind : String) : Bool :=
  m.is (cgSdtOn (sdtCarrier m)) && m.is cgSdtTaGood && (kind == mtSdt || (busyChannels m).all fun lc => !m.is (cgNotAllowed lc)) && m.is cgSdtSsbGood
  && (match sdtMaxDuration m kind with | none => true | some t => (m.knows "time to the first CG occasion for CG-SDT").any (· < t))
def raSdtChosen (m : Memory) (kind : String) : Bool := !cgSdtChosen m kind && (m.is (raSdtSetOn (sdtCarrier m)) || kind == mtSdt)
def performsCgSdt (carrier : String) : Act := { performs "5.8.2" with value := carrier }

/-- When SDT is initiated, and the pending data volume of the RBs configured for SDT is at most sdt-DataVolumeThreshold (for MO-SDT only) and the RSRP of the downlink pathloss reference is above RSRP_THRESHOLD or this is not set, the SUL carrier is selected if the Serving Cell has supplementary uplink and the RSRP is below rsrp-ThresholdSSB-SUL, else the NUL carrier. -/
abbrev sdtCarrierSelected : Rule (Answer "sdtCarrierSelected") where
  sources := [⟨"38.321", "5.27.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := sdtAdmitted x.m x.act.value = true ∧ (rsrpOf x.m).isSome = true
  demands x := x.fulfils (selects carrier (sdtCarrier x.m)) = true ∧ x.does (selects carrier (if sdtCarrier x.m == sul then nul else sul)) = false
  respected := answer _ (sdtInitiated mtSdt) [selects carrier sul, indicates upper sdtAccepted] { facts := [cell spCell "PCell", withSul "PCell", configured "rsrp-ThresholdSSB-SUL" [-9500], rsrpNow (-10000)] }
  broken := answer _ (sdtInitiated mtSdt) [selects carrier nul, indicates upper sdtAccepted] { facts := [cell spCell "PCell", withSul "PCell", configured "rsrp-ThresholdSSB-SUL" [-9500], rsrpNow (-10000)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdtCarrierSelected.watch : Watch sdtCarrierSelected where read := look (answeringAll "sdtCarrierSelected" (isSdtStart))

/-- The entity tells upper layers whether the conditions for initiating SDT are fulfilled, one or the other. They are not when the data volume (MO-SDT) or the RSRP does not admit it.
When admitted, CG-SDT is performed on the selected carrier (5.8.2) and the conditions are fulfilled if CG-SDT is configured there with a valid TA in the first available CG occasion, if for MO-SDT no logical channel with data has configuredGrantType1Allowed configured for CG-SDT without the value true, if an SSB for CG-SDT is above cg-SDT-RSRP-ThresholdSSB, and if this occasion comes sooner than MAX_DURATION_TO_NEXT_CG_OCCASION or this is not set.
Else, when a set of Random Access resources for RA-SDT can be selected on this carrier, or for MT-SDT in any case, they are fulfilled, and a running cg-SDT-TimeAlignmentTimer is considered as expired with the actions of 5.2. Else they are not fulfilled. CG-SDT is performed in no other case. -/
abbrev sdtDecided : Rule (Answer "sdtDecided") where
  sources := [⟨"38.321", "5.27.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (rsrpOf x.m).isSome = true
  demands x := (let k := x.act.value; let ok := sdtAdmitted x.m k; let cg := ok && cgSdtChosen x.m k; let ra := ok && raSdtChosen x.m k
    tells x [(indicates upper sdtAccepted, cg || ra), (indicates upper sdtRefused, !(cg || ra)), (performsCgSdt (sdtCarrier x.m), cg)]
    && (!(ra && x.m.timers.any fun t => t.1 == cgSdtTimer) || !(x.omitted.any fun a => a.verb == "considers as expired" && a.name == cgSdtTimer))
    && (ra || !(x.did.any fun a => a.verb == "considers as expired" && a.name == cgSdtTimer))) = true
  respected := answer _ (sdtInitiated moSdt) [sets maxToNextCg 20, selects carrier nul, indicates upper sdtAccepted, performsCgSdt nul] { facts := [sdtVolume 60, configured sdtVolumeParam [1000], rsrpNow (-9000), cgSdtOn nul, cgSdtTaGood, cgSdtSsbGood, dataOf "LCH4" 50, configured moMaxParam [20] "LCH4", timeToCg 10] }
  broken := answer _ (sdtInitiated moSdt) [sets maxToNextCg 20, selects carrier nul, indicates upper sdtAccepted, performsCgSdt nul] { facts := [sdtVolume 60, configured sdtVolumeParam [1000], rsrpNow (-9000), cgSdtOn nul, cgSdtTaGood, cgSdtSsbGood, dataOf "LCH4" 50, configured moMaxParam [20] "LCH4", timeToCg 30] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdtDecided.watch : Watch sdtDecided where read := look (answeringAll "sdtDecided" (isSdtStart))

/-! ## SDT: what it is performed with, and what follows -/

def sdtFor (kind : String) : Act := fact "in an SDT procedure initiated for" kind
def sdtMeans (means : String) : Act := { verb := "performs the SDT procedure", name := means }
def raSdt := "RA-SDT"

/-- An SDT procedure initiated for MO-SDT can be performed by a Random Access procedure with 2-step or 4-step RA type (RA-SDT) or by a configured grant Type 1 (CG-SDT); one initiated for MT-SDT by a Random Access procedure, which is not RA-SDT, or by CG-SDT. -/
abbrev sdtMeansMay : Rule (Answer "sdtMeansMay") where
  sources := [⟨"38.321", "5.27.1"⟩]
  strength := .may
  actors := ["MAC entity", "UE"]
  applies x := x.m.is (sdtFor moSdt) = true ∨ x.m.is (sdtFor mtSdt) = true
  demands x := x.act.name ∈ (if x.m.is (sdtFor moSdt) then [raSdt, forCgSdt] else [raProcedure, forCgSdt])
  respected := { m := { facts := [sdtFor mtSdt] }, act := sdtMeans forCgSdt, cause := { verb := "begins" } }
  broken := { m := { facts := [sdtFor mtSdt] }, act := sdtMeans raSdt, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdtMeansMay.watch : Watch sdtMeansMay where read := look (answeringAll "sdtMeansMay" (fun s => s.isDeed "performs the SDT procedure"))

/-- An SDT procedure initiated for MT-SDT is not performed by RA-SDT. -/
abbrev mtSdtNotByRaSdt : Rule (Answer "mtSdtNotByRaSdt") where
  sources := [⟨"38.321", "5.27.1"⟩]
  strength := .must
  actors := ["MAC entity", "UE"]
  applies x := x.m.is (sdtFor mtSdt) = true
  demands x := x.act.name ≠ raSdt
  respected := { m := { facts := [sdtFor mtSdt] }, act := sdtMeans raProcedure, cause := { verb := "begins" } }
  broken := { m := { facts := [sdtFor mtSdt] }, act := sdtMeans raSdt, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mtSdtNotByRaSdt.watch : Watch mtSdtNotByRaSdt where read := look (answeringAll "mtSdtNotByRaSdt" (fun s => s.isDeed "performs the SDT procedure"))

def sdtByRa := fact "past the Random Access procedure of the SDT procedure"
def sdtByCg := fact "past the initial transmission of the CG-SDT procedure"
/-- A PDCCH occasion of the cell. -/
def pdcchOccasion (c : String) : Act := reaches "PDCCH occasion" c
def isPdcchOccasion (s : Step) : Bool := s.saying == .cause && s.act == pdcchOccasion s.act.about
def storedCRnti := "PDCCH for the C-RNTI stored in the UE Inactive AS context"
def raCRnti := "PDCCH for the C-RNTI received in the Random Access Response"
def csRntiPdcch := "PDCCH for the CS-RNTI"

/-- Until the SDT procedure is terminated, the UE monitors: once the Random Access procedure of the SDT is successfully completed, the PDCCH for the C-RNTI received in the Random Access Response; once the initial transmission of CG-SDT is performed, the PDCCH for the C-RNTI stored in the UE Inactive AS context and for the CS-RNTI. -/
abbrev sdtPdcch : Rule (Answer "sdtPdcch") where
  sources := [⟨"38.321", "5.27.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.m.is sdtOngoing = true ∧ (x.m.is sdtByRa = true ∨ x.m.is sdtByCg = true)
  demands x := (if x.m.is sdtByCg then x.meets [monitors storedCRnti x.act.about, monitors csRntiPdcch x.act.about] else x.does (monitors raCRnti x.act.about)) = true
  respected := answer _ (pdcchOccasion "PCell") [monitors storedCRnti "PCell", monitors csRntiPdcch "PCell"] { facts := [sdtOngoing, sdtByCg] }
  broken := answer _ (pdcchOccasion "PCell") [monitors storedCRnti "PCell"] { facts := [sdtOngoing, sdtByCg] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdtPdcch.watch : Watch sdtPdcch where read := look (answeringAll "sdtPdcch" (isPdcchOccasion))

def sdtBfrTimer := "sdt-BeamFailureRecoveryProhibitTimer"
/-- The UE measures the SSB selected in the last Random Access procedure that was successfully completed. -/
def selectedSsbRsrp (v : Int) : Act := { verb := "measures the SS-RSRP of the SSB of the last successful Random Access procedure", numbers := [v] }
/-- No SSB has an SS-RSRP above rsrp-ThresholdSSB. -/
def noSsbAbove := fact "without any SSB above rsrp-ThresholdSSB"
def sdtBeamLost (m : Memory) (a : Act) : Bool :=
  m.has sdtBfrTimer && !m.runs sdtBfrTimer && m.is sdtOngoing && m.is sdtByRa && (match a.num, m.param "rsrp-ThresholdSSB" with | some v, some t => v < t | _, _ => false)
def isSelectedSsb (s : Step) : Bool := causeIs (selectedSsbRsrp 0).verb s

/-- During an RA-SDT procedure for MO-SDT, or an MT-SDT procedure for which a Random Access procedure was triggered, when sdt-BeamFailureRecoveryProhibitTimer is configured and does not run and the SSB selected in the last successful Random Access procedure has its SS-RSRP below rsrp-ThresholdSSB, this timer is started and a Random Access procedure initiated. In the other cases, neither is done for that SSB. When no SSB is above the threshold, whether the procedure is initiated is left open. -/
abbrev sdtBeamRecovery : Rule (Answer "sdtBeamRecovery") where
  sources := [⟨"38.321", "5.27.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.m.param "rsrp-ThresholdSSB").isSome = true ∧ x.m.is noSsbAbove = false
  demands x := tells x [(starts sdtBfrTimer, sdtBeamLost x.m x.act), (initiates (spCellName x.m), sdtBeamLost x.m x.act)] = true
  respected := answer _ (selectedSsbRsrp (-11500)) [starts sdtBfrTimer, initiates "PCell"] { facts := [cell spCell "PCell", configured sdtBfrTimer [100], configured "rsrp-ThresholdSSB" [-11000], sdtOngoing, sdtByRa] }
  broken := answer _ (selectedSsbRsrp (-11500)) [starts sdtBfrTimer, initiates "PCell"] { facts := [cell spCell "PCell", configured sdtBfrTimer [100], configured "rsrp-ThresholdSSB" [-11000], sdtOngoing, sdtByRa], timers := [(sdtBfrTimer, "")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sdtBeamRecovery.watch : Watch sdtBeamRecovery where read := look (answeringAll "sdtBeamRecovery" (isSelectedSsb))

/-! ## The TA of CG-SDT (5.27.2) -/

/-- When the CG-SDT configuration is received, the entity stores the current RSRP of the downlink pathloss reference for the validation of the TA. -/
abbrev cgSdtRsrpStored : Rule (Answer "cgSdtRsrpStored") where
  sources := [⟨"38.321", "5.27.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (rsrpOf x.m).isSome = true
  demands x := (rsrpOf x.m).all (x.gives storedRsrp · forCgSdt) = true
  respected := answer _ (configuresRsrpUse forCgSdt) [sets storedRsrp (-9000) forCgSdt] { facts := [rsrpNow (-9000)] }
  broken := answer _ (configuresRsrpUse forCgSdt) [sets storedRsrp (-9500) forCgSdt] { facts := [rsrpNow (-9000)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgSdtRsrpStored.watch : Watch cgSdtRsrpStored where read := look (answeringAll "cgSdtRsrpStored" (fun s => s.saying == .cause && s.act == configuresRsrpUse forCgSdt))

def taOfCgSdt := "TA of the initial CG-SDT transmission with CCCH message"
/-- The stored and the current RSRP are valid as TS 38.133 says. -/
def rsrpValuesValid := fact "in possession of valid RSRP values for the TA validation of CG-SDT"

/-- The entity considers the TA of the initial CG-SDT transmission with CCCH message valid exactly when the stored and the current RSRP of the downlink pathloss reference are valid as TS 38.133 says, the current one has neither increased nor decreased from the stored one by more than cg-SDT-RSRP-ChangeThreshold, if configured, and cg-SDT-TimeAlignmentTimer runs. -/
abbrev cgSdtTaValidity : Rule (Answer "cgSdtTaValidity") where
  sources := [⟨"38.321", "5.27.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (x.act.value == validWord) = (x.m.is rsrpValuesValid && withinThreshold (x.m.number storedRsrp forCgSdt) (rsrpOf x.m) (x.m.param "cg-SDT-RSRP-ChangeThreshold") && x.m.timers.any fun t => t.1 == cgSdtTimer)
  respected := { m := { facts := [rsrpNow (-9200), rsrpValuesValid, configured "cg-SDT-RSRP-ChangeThreshold" [300]], values := [sets storedRsrp (-9000) forCgSdt], timers := [(cgSdtTimer, "")] }, act := considers taOfCgSdt validWord, cause := { verb := "begins" } }
  broken := { m := { facts := [rsrpNow (-9200), rsrpValuesValid, configured "cg-SDT-RSRP-ChangeThreshold" [300]], values := [sets storedRsrp (-9000) forCgSdt] }, act := considers taOfCgSdt validWord, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cgSdtTaValidity.watch : Watch cgSdtTaValidity where read := look (answeringAll "cgSdtTaValidity" (fun s => s.isDeed "considers" taOfCgSdt))

/-! ## Cell DTX and cell DRX (5.34) -/

def cellDtx := "cell DTX operation"
def cellDrx := "cell DRX operation"
def cellSleepOn (word c : String) : Act := fact ("with activated " ++ word) "" c
def sleepTimer := "cellDTX-DRX-onDurationTimer"
def configuredSleep (word c : String) : Act := configured word [] c
/-- Lower layers indicate the activation or the deactivation of cell DTX or cell DRX on the cell. -/
def sleepIndicated (word c : String) (on : Bool) : Act := { fromLower word c with numbers := [if on then 1 else 0] }
/-- Upper layers configure cellDTX-DRX-Config: its cellDTX-DRX-ConfigType (`dtx`, `drx`, `dtxdrx`, or `released`), and whether cellDTX-DRX-ActivationStatus is set to activated. -/
def configuresSleep (c type : String) (activated : Bool) : Act := { fromUpper "cellDTX-DRX-Config" c with value := type, numbers := [if activated then 1 else 0] }
def typeHas (type word : String) : Bool := type == "dtxdrx" || (type == "dtx" && word == cellDtx) || (type == "drx" && word == cellDrx)
/-- What the event makes of cell DTX or DRX on the cell: activated or not; `none` when it says nothing of it. -/
def sleepAfter (a : Act) (word : String) : Option Bool :=
  if a.verb == "is told by lower layers" && a.name == word then some (a.num == some 1)
  else if a.verb == "is told by upper layers" && a.name == "cellDTX-DRX-Config" then some (typeHas a.value word && a.num == some 1) else none
def isSleepChange (s : Step) : Bool := s.saying == .cause && ((sleepAfter s.act cellDtx).isSome || (sleepAfter s.act cellDrx).isSome)
def considersSleep (word c : String) (on : Bool) : Act := considers word (if on then activatedVerdict else deactivatedVerdict) c

/-- Cell DTX operation of a Serving Cell is activated or deactivated by the indication of lower layers that says so, and by the configuration of cellDTX-DRX-Config: with type dtx or dtxdrx, it is activated if cellDTX-DRX-ActivationStatus is activated and deactivated if it is deactivated; when the configuration is released or becomes cell DRX only, it is deactivated and its configurations are released. The same holds for cell DRX operation with the types drx and dtxdrx. -/
abbrev sleepActivated : Rule (Answer "sleepActivated") where
  sources := [⟨"38.321", "5.34.2"⟩, ⟨"38.321", "5.34.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := ([cellDtx, cellDrx].all fun w => (sleepAfter x.act w).all fun on => !x.skips (considersSleep w x.act.about on) && !x.does (considersSleep w x.act.about (!on))
    && (x.act.verb != "is told by upper layers" || typeHas x.act.value w || !x.m.has w x.act.about || !x.skips (releasesConfigurations (w ++ " of " ++ x.act.about)))) = true
  respected := answer _ (configuresSleep "PCell" "drx" true) [considersSleep cellDtx "PCell" false, releasesConfigurations (cellDtx ++ " of PCell"), considersSleep cellDrx "PCell" true] { facts := [configuredSleep cellDtx "PCell"] }
  broken := answer _ (configuresSleep "PCell" "dtxdrx" false) [considersSleep cellDtx "PCell" false, considersSleep cellDrx "PCell" true]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sleepActivated.watch : Watch sleepActivated where read := look (answeringAll "sleepActivated" (isSleepChange))

/-- Cell DTX or cell DRX operation is activated or deactivated on a Serving Cell by nothing else than an indication of lower layers about it, or the configuration of cellDTX-DRX-Config of this cell by upper layers. -/
abbrev sleepChangedOnlyThen : Rule (Answer "sleepChangedOnlyThen") where
  sources := [⟨"38.321", "5.34.2"⟩, ⟨"38.321", "5.34.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := (sleepAfter x.cause x.act.name).isSome = true ∧ x.cause.about = x.act.about
  respected := { m := {}, act := considersSleep cellDtx "PCell" true, cause := sleepIndicated cellDtx "PCell" true }
  broken := { m := {}, act := considersSleep cellDtx "PCell" true, cause := sleepIndicated cellDrx "PCell" true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sleepChangedOnlyThen.watch : Watch sleepChangedOnlyThen where read := look (answeringAll "sleepChangedOnlyThen" (fun s => s.isDeed "considers" cellDtx || s.isDeed "considers" cellDrx))

/-- A subframe begins, by the SFN of the cell (of the SpCell when the SFNs of the carriers of the cell group are not aligned). -/
def subframeBegins (c : String) (sfn subframe : Int) : Act := reaches "beginning of a subframe" c [sfn, subframe]
def sleeping (m : Memory) (word c : String) : Bool := m.is (cellSleepOn word c)
def sleepCycleStarts (m : Memory) (a : Act) : Bool := match a.at 0, a.at 1, m.param "cellDTX-DRX-Cycle" a.about, m.param "cellDTX-DRX-StartOffset" a.about with
  | some f, some s, some c, some o => 0 < c && (f * 10 + s) % c == o
  | _, _, _, _ => false

/-- While cell DTX, or cell DRX, is activated for a Serving Cell, cellDTX-DRX-onDurationTimer is started for it cellDTX-DRX-SlotOffset after the beginning of each subframe where [(SFN × 10) + subframe number] modulo cellDTX-DRX-Cycle equals cellDTX-DRX-StartOffset. It is not started at another subframe, nor while neither is activated. -/
abbrev sleepOnDuration : Rule (Answer "sleepOnDuration") where
  sources := [⟨"38.321", "5.34.2"⟩, ⟨"38.321", "5.34.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.has cellDtx x.act.about = true ∨ x.m.has cellDrx x.act.about = true
  demands x := x.exactly (starts sleepTimer x.act.about drxAfterSlotOffset) ((sleeping x.m cellDtx x.act.about || sleeping x.m cellDrx x.act.about) && sleepCycleStarts x.m x.act) = true
    ∧ (x.did.all fun a => !(a.verb == "starts" && a.name == sleepTimer) || a == starts sleepTimer x.act.about drxAfterSlotOffset) = true
  respected := answer _ (subframeBegins "PCell" 4 3) [starts sleepTimer "PCell" drxAfterSlotOffset] { facts := [configuredSleep cellDtx "PCell", cellSleepOn cellDtx "PCell", configured "cellDTX-DRX-Cycle" [20] "PCell", configured "cellDTX-DRX-StartOffset" [3] "PCell"] }
  broken := answer _ (subframeBegins "PCell" 5 3) [starts sleepTimer "PCell" drxAfterSlotOffset] { facts := [configuredSleep cellDtx "PCell", cellSleepOn cellDtx "PCell", configured "cellDTX-DRX-Cycle" [20] "PCell", configured "cellDTX-DRX-StartOffset" [3] "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sleepOnDuration.watch : Watch sleepOnDuration where read := look (answeringAll "sleepOnDuration" (fun s => s.saying == .cause && s.act.verb == "reaches" && s.act.name == "beginning of a subframe"))

/-- A retransmission timer of DRX runs on a Serving Cell of the DRX group of this cell: the group of the cell is the fact `sleepGroup cell group`, and a HARQ process is named after its cell. -/
def sleepGroup (c group : String) : Act := fact "in the DRX group" group c
def groupOf (m : Memory) (c : String) : String := ((m.get "is" "in the DRX group" c).map (·.value)).getD ""
def retxInGroup (m : Memory) (c : String) : Bool := m.timers.any fun t => [drxRetxDl, drxRetxUl, drxRetxSl].contains t.1 && (t.2.startsWith c || (m.facts.any fun f => f.name == "in the DRX group" && f.value == groupOf m c && t.2.startsWith f.about) || groupOf m c == "")
/-- Cell DTX does not free the entity of the PDCCH on this cell. -/
def dtxListens (m : Memory) (c : String) : Bool :=
  !sleeping m cellDtx c || m.runs sleepTimer c || retxInGroup m c || m.runs contentionResolutionTimer || m.runs msgBResponseWindow || m.is drxSrSent || m.is drxAfterRar || (m.runs raResponseWindow && m.cellIs spCell c)

/-- The occasion is one that DRX or another clause asks to monitor, apart from cell DTX. -/
def watched (c : String) : Act := fact "asked by the other clauses to monitor the PDCCH" "" c

/-- On a Serving Cell configured with cell DTX, the PDCCH is monitored, as TS 38.213 and the other clauses say, while cell DTX is deactivated or the cell is in its cell DTX Active Period; while drx-RetransmissionTimerDL, drx-RetransmissionTimerUL or drx-RetransmissionTimerSL runs on a Serving Cell of its DRX group; while ra-ContentionResolutionTimer or msgB-ResponseWindow runs; while an SR sent on PUCCH is pending;
until a PDCCH with a new transmission for the C-RNTI comes after the Random Access Response to a preamble that the entity did not choose among the contention-based ones; and, on the SpCell, while ra-ResponseWindow runs. The occasion is one that the other clauses ask to monitor (`watched`). -/
abbrev cellDtxListening : Rule (Answer "cellDtxListening") where
  sources := [⟨"38.321", "5.34.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.has cellDtx x.act.about = true ∧ dtxListens x.m x.act.about = true ∧ x.m.is (watched x.act.about) = true
  demands x := watchesPdcch x x.act.about = true
  respected := answer _ (pdcchOccasion "PCell") [monitors forPdcch "PCell"] { facts := [configuredSleep cellDtx "PCell", cellSleepOn cellDtx "PCell", watched "PCell"], timers := [(sleepTimer, "PCell")] }
  broken := answer _ (pdcchOccasion "PCell") [] { facts := [configuredSleep cellDtx "PCell", cellSleepOn cellDtx "PCell", watched "PCell", drxSrSent] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellDtxListening.watch : Watch cellDtxListening where read := look (answeringAll "cellDtxListening" (isPdcchOccasion))

/-- What the entity need not do outside the cell DTX Active Period. -/
def dtxSpared : List String := ["PDCCH monitoring", "reception of the configured downlink assignment", "indication of the configured downlink assignment to the HARQ entity", "HARQ Process ID of the configured downlink assignment", "NDI toggled for the configured downlink assignment"]
def sparesOn (what c : String) : Act := { verb := "spares itself", name := what, about := c }

/-- While cell DTX is activated on a Serving Cell that is not in its cell DTX Active Period, the entity may leave out: the monitoring of the PDCCH for its RNTIs of 5.7 and 5.7b, unless another case of the clause asks for it; and for a configured downlink assignment for SPS, the reception of its transport block, its indication to the HARQ entity with the stored HARQ information, the setting of its HARQ Process ID, and the consideration of its NDI as toggled. -/
abbrev cellDtxSpares : Rule (Answer "cellDtxSpares") where
  sources := [⟨"38.321", "5.34.1"⟩, ⟨"38.321", "5.34.2"⟩]
  strength := .may
  actors := ["MAC entity"]
  applies x := x.act.name ∈ dtxSpared ∧ sleeping x.m cellDtx x.act.about = true
  demands x := x.m.runs sleepTimer x.act.about = false ∧ (x.act.name = "PDCCH monitoring" → dtxListens x.m x.act.about = false)
  respected := { m := { facts := [configuredSleep cellDtx "PCell", cellSleepOn cellDtx "PCell"] }, act := sparesOn "PDCCH monitoring" "PCell", cause := pdcchOccasion "PCell" }
  broken := { m := { facts := [configuredSleep cellDtx "PCell", cellSleepOn cellDtx "PCell"], timers := [(sleepTimer, "PCell")] }, act := sparesOn "PDCCH monitoring" "PCell", cause := pdcchOccasion "PCell" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellDtxSpares.watch : Watch cellDtxSpares where read := look (answeringAll "cellDtxSpares" (saidDeed "spares itself"))

/-- Something configured or an SR goes on at this cell: the deeds that cell DRX forbids outside its Active Period. `about` is the cell. -/
def onSleepingCell (what c : String) : Act := { verb := "does on the Serving Cell", name := what, about := c }
def drxForbidden : List String := ["instruction to signal an SR on PUCCH", "increment of SR_COUNTER", "start of sr-ProhibitTimer", "delivery of a configured uplink grant to the HARQ entity", "new transmission or retransmission of the HARQ process of a configured uplink grant",
  "CSI report on PUCCH", "semi-persistent CSI on PUSCH", "UE Initiated Report Indication for mode-A on PUCCH", "periodic or semi-persistent SRS not for positioning"]
/-- The PUCCH of the UE Initiated Report Indication and the PUSCH of its mode-B report: the cells of both. -/
def modeBPair (pucchCell puschCell : String) : Act := { verb := "sends the UE Initiated Report Indication and the mode-B report", name := puschCell, about := pucchCell }
def outsideDrx (m : Memory) (c : String) : Bool := sleeping m cellDrx c && !m.runs sleepTimer c

/-- While cell DRX is activated on a Serving Cell that is not in its cell DRX Active Period, the entity there does not: instruct the physical layer to signal an SR, nor increment SR_COUNTER or start sr-ProhibitTimer for an SR; deliver a configured uplink grant to the HARQ entity, nor have its HARQ process transmit or retransmit;
report CSI on PUCCH or semi-persistent CSI on PUSCH; send the UE Initiated Report Indication of mode-A on PUCCH; transmit periodic or semi-persistent SRS that is not for positioning. Nor does it send the indication on PUCCH and its mode-B report on PUSCH when the cell of either is outside its Active Period. -/
abbrev cellDrxSilence : Rule (Answer "cellDrxSilence") where
  sources := [⟨"38.321", "5.34.1"⟩, ⟨"38.321", "5.34.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := (x.act.name ∈ drxForbidden ∧ outsideDrx x.m x.act.about = true) ∨ (x.act.verb = (modeBPair "" "").verb ∧ (outsideDrx x.m x.act.about || outsideDrx x.m x.act.name) = true)
  demands x := x.did = []
  respected := { m := { facts := [cellSleepOn cellDrx "PCell"] }, act := onSleepingCell "CSI report on PUCCH" "PCell", cause := { verb := "begins" }, omitted := [onSleepingCell "CSI report on PUCCH" "PCell"] }
  broken := { m := { facts := [cellSleepOn cellDrx "SCell1"] }, act := modeBPair "PCell" "SCell1", cause := { verb := "begins" }, did := [modeBPair "PCell" "SCell1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellDrxSilence.watch : Watch cellDrxSilence where read := look (saidOrNot "cellDrxSilence" fun a => a.verb == (onSleepingCell "" "").verb || a.verb == (modeBPair "" "").verb)

/-- In the cell DRX Active Period of a Serving Cell with cell DRX activated, the entity may send there its Scheduling Requests and its configured uplink grant transmissions. -/
abbrev cellDrxUses : Rule (Answer "cellDrxUses") where
  sources := [⟨"38.321", "5.34.1"⟩, ⟨"38.321", "5.34.3"⟩]
  strength := .may
  actors := ["MAC entity"]
  applies x := sleeping x.m cellDrx x.act.about = true ∧ x.act.name ∈ drxForbidden
  demands x := x.m.runs sleepTimer x.act.about = true
  respected := { m := { facts := [cellSleepOn cellDrx "PCell"], timers := [(sleepTimer, "PCell")] }, act := onSleepingCell "delivery of a configured uplink grant to the HARQ entity" "PCell", cause := { verb := "begins" } }
  broken := { m := { facts := [cellSleepOn cellDrx "PCell"] }, act := onSleepingCell "delivery of a configured uplink grant to the HARQ entity" "PCell", cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellDrxUses.watch : Watch cellDrxUses where read := look (answeringAll "cellDrxUses" (fun s => s.isDeed (onSleepingCell "" "").verb))

def emergencyStarts : Act := fromUpper "emergency service initiated"
def accessIdentityGiven (n : Int) : Act := { fromUpper "Access Identity" with numbers := [n] }

/-- While cell DRX is activated on the SpCell and the SpCell is not in its cell DRX Active Period, the entity initiates a Random Access procedure when upper layers initiate an emergency service, and when they provide Access Identity 1 or 2; for another Access Identity, this is no reason to initiate one. -/
abbrev cellDrxWakesForPriority : Rule (Answer "cellDrxWakesForPriority") where
  sources := [⟨"38.321", "5.34.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := outsideDrx x.m (spCellName x.m) = true
  demands x := x.exactly (initiates (spCellName x.m)) (x.act == emergencyStarts || x.act == accessIdentityGiven 1 || x.act == accessIdentityGiven 2) = true
  respected := answer _ (accessIdentityGiven 2) [initiates "PCell"] { facts := [cell spCell "PCell", cellSleepOn cellDrx "PCell"] }
  broken := answer _ (accessIdentityGiven 11) [initiates "PCell"] { facts := [cell spCell "PCell", cellSleepOn cellDrx "PCell"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cellDrxWakesForPriority.watch : Watch cellDrxWakesForPriority where read := look (answeringAll "cellDrxWakesForPriority" (fun s => s.saying == .cause && (s.act == emergencyStarts || s.act.name == (accessIdentityGiven 0).name)))

def sdtSubject : Subject where
  title := "Small data transmission"
  members := [⟨sdtVariables.watch⟩, ⟨sdtCarrierSelected.watch⟩, ⟨sdtDecided.watch⟩, ⟨sdtMeansMay.watch⟩, ⟨mtSdtNotByRaSdt.watch⟩, ⟨sdtPdcch.watch⟩, ⟨sdtBeamRecovery.watch⟩, ⟨cgSdtRsrpStored.watch⟩, ⟨cgSdtTaValidity.watch⟩]
  scenario := exhibit 1 sdtVariables.respected ++ exhibit 2 sdtCarrierSelected.respected ++ exhibit 3 sdtDecided.respected ++ exhibit 4 sdtMeansMay.respected .deed ++ exhibit 5 mtSdtNotByRaSdt.respected .deed ++ exhibit 6 sdtPdcch.respected ++ exhibit 7 sdtBeamRecovery.respected ++ exhibit 8 cgSdtRsrpStored.respected ++ exhibit 9 cgSdtTaValidity.respected .deed
  together := Or.inr (by decide +kernel)

def cellDtxSubject : Subject where
  title := "Cell DTX and DRX: activation, on-duration, PDCCH"
  members := [⟨sleepActivated.watch⟩, ⟨sleepChangedOnlyThen.watch⟩, ⟨sleepOnDuration.watch⟩, ⟨cellDtxListening.watch⟩, ⟨cellDtxSpares.watch⟩, ⟨cellDrxWakesForPriority.watch⟩]
  scenario := exhibit 1 sleepActivated.respected ++ exhibit 2 sleepChangedOnlyThen.respected .deed ++ exhibit 3 sleepOnDuration.respected ++ exhibit 4 cellDtxListening.respected ++ exhibit 5 cellDtxSpares.respected .deed ++ exhibit 6 cellDrxWakesForPriority.respected
  together := Or.inr (by decide +kernel)

def cellDrxSubject : Subject where
  title := "Silence of cell DRX outside the Active Period"
  members := [⟨cellDrxSilence.watch⟩, ⟨cellDrxUses.watch⟩]
  scenario := exhibit 1 cellDrxSilence.respected .omission ++ exhibit 2 cellDrxUses.respected .deed
  together := Or.inr (by decide +kernel)

end FiveG.Mac
