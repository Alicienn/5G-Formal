import FiveG.Mac.SidelinkSelection

/-! Sidelink grants given by the network and their use (38.321 5.8.3, and 5.22.1.1 for resource allocation mode 1, scheme 1 and for each PSSCH or PSCCH duration), and the sidelink DRX (5.28).

## How a course says it

* A sidelink grant on the PDCCH is the cause `receivesSlGrant rnti for_ p`: `for_` is one of `newTx`, `retx`, `cgActivation`, `cgDeactivation`, which the contents of the PDCCH say (the NDI, toggled or not, for SL-RNTI); `p` is the Sidelink process or, for a configured sidelink grant, this grant, such as `"SL CG 1"`.
* A configured sidelink grant on a Dedicated SL-PRS resource pool has the fact `cgOnDedicated cfg`.
* For SL DRX, what an SCI says is a set of facts about its Sidelink process, `sciIs property p`; its pair of Layer-2 IDs, or its destination, has a name, such as `"pair 1"`. -/
namespace FiveG.Mac
open FiveG.Nas (Saying)

/-! ## Grants on the PDCCH -/

def slRnti := "SL-RNTI"
def slCsRnti := "SL-CS-RNTI"
def slPrsRnti := "SL-PRS-RNTI"
def slPrsCsRnti := "SL-PRS-CS-RNTI"
def receivesSlGrant (rnti for_ p : String) : Act := { verb := "receives a sidelink grant on the PDCCH", name := rnti, value := for_, about := p }
def isSlGrant (s : Step) : Bool := causeIs "receives a sidelink grant on the PDCCH" s
def forInitial := "initial transmission, and retransmissions if available, of a single MAC PDU or SL-PRS"
def forRetransmissions := "retransmissions of a single MAC PDU or SL-PRS"
def usesReceived (use p : String) : Act := { verb := "uses the received sidelink grant to determine its durations and occasions", name := use, about := p }

/-- In mode 1 or scheme 1, a dynamic sidelink grant received on the PDCCH determines the PSCCH durations, the PSSCH durations and the SL-PRS occasions: for the initial transmission, and the retransmissions if available, of a single MAC PDU or SL-PRS, when it is for SL-RNTI with a toggled NDI or for SL-PRS-RNTI; for retransmissions of a single MAC PDU, when it is for SL-RNTI with an NDI not toggled, or for SL-CS-RNTI with contents that indicate retransmission for the HARQ process of an activated configured sidelink grant. -/
abbrev slDynamicGrantUsed : Rule (Answer "slDynamicGrantUsed") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is slModeOne = true ∧ x.act.value ∈ [newTx, retx]
  demands x := (let again := x.act.value == retx; tells x [(usesReceived forRetransmissions x.act.about, again), (usesReceived forInitial x.act.about, !again)]) = true
  respected := answer _ (receivesSlGrant slRnti retx "SL 1") [usesReceived forRetransmissions "SL 1"] { facts := [slModeOne] }
  broken := answer _ (receivesSlGrant slCsRnti retx "SL 1") [usesReceived forInitial "SL 1"] { facts := [slModeOne] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slDynamicGrantUsed.watch : Watch slDynamicGrantUsed where read := look (answeringAll "slDynamicGrantUsed" (isSlGrant))

def initialisesSl (cfg : String) : Act := { verb := "initialises or re-initialises", name := "configured sidelink grant", about := cfg }
def configuredSl := "configured sidelink grant"

/-- When the PDCCH for SL-CS-RNTI or SL-PRS-CS-RNTI indicates the activation of a configured sidelink grant Type 2, the entity triggers its confirmation, stores it, and initialises or re-initialises it to determine its PSCCH durations, PSSCH durations and SL-PRS occasions. When the PDCCH indicates the deactivation, the entity triggers the confirmation, and neither stores nor initialises the grant. -/
abbrev slTypeTwoCommand : Rule (Answer "slTypeTwoCommand") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is slModeOne = true ∧ x.act.value ∈ [cgActivation, cgDeactivation] ∧ x.act.name ∈ [slCsRnti, slPrsCsRnti]
  demands x := (let on := x.act.value == cgActivation; tells x [(triggersReport slGrantConfirmation x.act.about, true), (stores configuredSl x.act.about, on), (initialisesSl x.act.about, on)]) = true
  respected := answer _ (receivesSlGrant slCsRnti cgActivation "SL CG 1") [triggersReport slGrantConfirmation "SL CG 1", stores configuredSl "SL CG 1", initialisesSl "SL CG 1"] { facts := [slModeOne] }
  broken := answer _ (receivesSlGrant slPrsCsRnti cgDeactivation "SL CG 1") [triggersReport slGrantConfirmation "SL CG 1", initialisesSl "SL CG 1"] { facts := [slModeOne] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slTypeTwoCommand.watch : Watch slTypeTwoCommand where read := look (answeringAll "slTypeTwoCommand" (isSlGrant))

/-- The MAC PDU of the process was positively acknowledged (5.22.1.3.1a). -/
def slAcked (p : String) : Act := { verb := "obtains a positive acknowledgement of the MAC PDU", about := p }
/-- A grant, dynamic or selected, is still there for retransmissions of the MAC PDU of the process. -/
def slRetxLeft (kind p : String) : Act := fact ("in possession of retransmission resources of a " ++ kind ++ " for its MAC PDU") "" p
def dynamicSl := "dynamic sidelink grant"
/-- The acknowledged MAC PDU is one of several sent in consecutive slots, and some slots remain for it. -/
def slSlotsLeft (p : String) : Act := fact "at a multi-consecutive slots transmission with slots left for the MAC PDU" "" p
def retxDurations := "PSCCH and PSSCH durations of the retransmissions"

/-- When a dynamic or a selected sidelink grant is available for retransmissions of a MAC PDU that was positively acknowledged, the PSCCH and PSSCH durations of these retransmissions are cleared from the grant; for a selected grant, except when the acknowledgement is for a transmission in several consecutive slots of which some remain for the MAC PDU. -/
abbrev slAckedCleared : Rule (Answer "slAckedCleared") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (slRetxLeft dynamicSl x.act.about) = true ∨ (x.m.is (slRetxLeft slSelectedGrant x.act.about) = true ∧ x.m.is (slSlotsLeft x.act.about) = false)
  demands x := x.fulfils (clears retxDurations x.act.about) = true
  respected := answer _ (slAcked "SL 1") [clears retxDurations "SL 1"] { facts := [slRetxLeft dynamicSl "SL 1"] }
  broken := answer _ (slAcked "SL 1") [] { facts := [slRetxLeft slSelectedGrant "SL 1"] } [clears retxDurations "SL 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slAckedCleared.watch : Watch slAckedCleared where read := look (answeringAll "slAckedCleared" (causeIs "obtains a positive acknowledgement of the MAC PDU"))

/-! ## Each PSSCH or PSCCH duration -/

/-- A PSSCH duration not on a Dedicated SL-PRS pool, or a PSCCH duration on one, for a sidelink grant of this process. -/
def psschDuration (p : String) : Act := reaches "PSSCH duration of a sidelink grant" p
def pscchOnDedicated (p : String) : Act := reaches "PSCCH duration on a Dedicated SL-PRS resource pool" p
/-- The duration is the first transmission opportunity of an activated configured sidelink grant in this period, sl-PeriodCG or sl-PRS-PeriodCG. -/
def firstOfSlPeriod (p : String) : Act := fact "at the first transmission opportunity of a configured sidelink grant in its period" "" p
/-- The entity decides not to use the selected grant for the next PSSCH duration of an initial transmission. -/
def slNextUnused (p : String) : Act := fact "deciding not to use the selected sidelink grant at the next initial opportunity" "" p
/-- The interval signalled with this transmission. -/
def signalledInterval := "signalled resource reservation interval"
def slHarqId := "HARQ Process ID of the sidelink grant"
def prsProcessId := "SL-PRS Process ID of the sidelink grant"
def thisDurationInitial (p : String) : Act := considers "this sidelink transmission" "initial transmission" p
def deliversSlGrant (p : String) : Act := { verb := "delivers to the Sidelink HARQ entity", name := "sidelink grant, MCS and HARQ information", about := p }
def setSomehow {k : String} (x : Answer k) (var p : String) : Bool := !x.omitted.any fun a => a.verb == "sets" && a.name == var && a.about == p

/-- For each sidelink grant in a PSSCH duration outside the Dedicated SL-PRS pools, the entity chooses an MCS, and delivers the grant, the MCS and the HARQ information to the Sidelink HARQ entity. When the duration is the first PSSCH opportunity of an activated configured sidelink grant in its sl-PeriodCG, it also sets the HARQ Process ID for it and for the later durations of this period, determines that it is used for an initial transmission, and flushes the HARQ buffer of the process. -/
abbrev psschDurationUsed : Rule (Answer "psschDurationUsed") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.fulfils (deliversSlGrant x.act.about) = true ∧ setSomehow x slMcs x.act.about = true ∧ (!x.m.is (firstOfSlPeriod x.act.about) || (setSomehow x slHarqId x.act.about && !x.skips (thisDurationInitial x.act.about) && !x.skips (flushes (harqBuffer x.act.about)))) = true
  respected := answer _ (psschDuration "SL 1") [sets slMcs 5 "SL 1", sets slHarqId 2 "SL 1", thisDurationInitial "SL 1", flushes (harqBuffer "SL 1"), deliversSlGrant "SL 1"] { facts := [firstOfSlPeriod "SL 1"] }
  broken := answer _ (psschDuration "SL 1") [sets slMcs 5 "SL 1", sets slHarqId 2 "SL 1", deliversSlGrant "SL 1"] { facts := [firstOfSlPeriod "SL 1"] } [flushes (harqBuffer "SL 1")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def psschDurationUsed.watch : Watch psschDurationUsed where read := look (answeringAll "psschDurationUsed" (fun s => s.saying == .cause && s.act == psschDuration s.act.about))

/-- For each PSCCH duration on a Dedicated SL-PRS pool, the entity processes the sidelink grant as 5.22.1.3.4 says. When the duration is the first PSCCH opportunity of an activated configured sidelink grant in its sl-PRS-PeriodCG, it also sets the SL-PRS Process ID for it and for the later occasions of this period, and determines that this occasion is used for an initial transmission. -/
abbrev pscchDurationUsed : Rule (Answer "pscchDurationUsed") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.fulfils { performs "5.22.1.3.4" with about := x.act.about } = true ∧ (!x.m.is (firstOfSlPeriod x.act.about) || (setSomehow x prsProcessId x.act.about && !x.skips (thisDurationInitial x.act.about))) = true
  respected := answer _ (pscchOnDedicated "SL 1") [{ performs "5.22.1.3.4" with about := "SL 1" }]
  broken := answer _ (pscchOnDedicated "SL 1") [{ performs "5.22.1.3.4" with about := "SL 1" }] { facts := [firstOfSlPeriod "SL 1"] } [thisDurationInitial "SL 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pscchDurationUsed.watch : Watch pscchDurationUsed where read := look (answeringAll "pscchDurationUsed" (fun s => s.saying == .cause && s.act == pscchOnDedicated s.act.about))

/-- The resource reservation interval of a PSSCH duration is 0 in mode 1 or scheme 1, and, in mode 2 or scheme 2, when the entity decides not to use the selected grant for the next initial opportunity; else it is the selected value. On a Dedicated SL-PRS pool, it is 0 with scheme 1 or without several SL-PRS transmissions, and the selected value with several SL-PRS transmissions in scheme 2. -/
abbrev slIntervalSignalled : Rule (Answer "slIntervalSignalled") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is slModeOne = true ∨ x.m.is (slNextUnused x.act.about) = true ∨ (reservationOf x.m x.act.about).isSome = true ∨ x.m.is (slSeveral x.act.about) = false
  demands x := x.act.num = (if x.m.is slModeOne || !x.m.is (slSeveral x.act.about) || x.m.is (slNextUnused x.act.about) then some 0 else reservationOf x.m x.act.about)
  respected := { m := { facts := [slSeveral "SL 1"], values := [sets reservationInterval 100 "SL 1"] }, act := sets signalledInterval 100 "SL 1", cause := psschDuration "SL 1" }
  broken := { m := { facts := [slModeOne] }, act := sets signalledInterval 100 "SL 1", cause := psschDuration "SL 1" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slIntervalSignalled.watch : Watch slIntervalSignalled where read := look (answeringAll "slIntervalSignalled" (fun s => s.isDeed "sets" signalledInterval))

/-- The MCS table selected for the grant; one that its pool allows. -/
def choosesMcsTable (p table : String) : Act := { verb := "selects the MCS table", name := table, about := p }
def mcsTableAllowed (pool table : String) : Act := fact "a pool of resources that allows the MCS table" table (pool ++ " " ++ table)
def minMcs := "sl-MinMCS-PSSCH of sl-ConfigDedicatedNR"
def maxMcs := "sl-MaxMCS-PSSCH of sl-ConfigDedicatedNR"
def betweenLimits (v lo hi : Option Int) : Bool := v.all fun v => lo.all (· ≤ v) && hi.all (v ≤ ·)

/-- In mode 1, or scheme 1 on a Shared SL-PRS pool, the MCS of a PSSCH duration is within the range from sl-MinMCS-PSSCH to sl-MaxMCS-PSSCH that sl-ConfigDedicatedNR gives for the selected MCS table, if configured. -/
abbrev slMcsModeOne : Rule (Answer "slMcsModeOne") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is slModeOne = true
  demands x := betweenLimits x.act.num (x.m.param minMcs) (x.m.param maxMcs) = true
  respected := { m := { facts := [slModeOne, configured minMcs [3], configured maxMcs [12]] }, act := sets slMcs 5 "SL 1", cause := psschDuration "SL 1" }
  broken := { m := { facts := [slModeOne, configured minMcs [3], configured maxMcs [12]] }, act := sets slMcs 15 "SL 1", cause := psschDuration "SL 1" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slMcsModeOne.watch : Watch slMcsModeOne where read := look (answeringAll "slMcsModeOne" (fun s => s.isDeed "sets" slMcs))

/-- The MCS table selected for a sidelink grant is one that the pool of resources of the grant allows. -/
abbrev slMcsTable : Rule (Answer "slMcsTable") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := poolOf x.m x.act.about ≠ ""
  demands x := x.m.is (mcsTableAllowed (poolOf x.m x.act.about) x.act.name) = true
  respected := { m := { facts := [slPool "SL 1" "Pool 1", mcsTableAllowed "Pool 1" "qam64"] }, act := choosesMcsTable "SL 1" "qam64", cause := psschDuration "SL 1" }
  broken := { m := { facts := [slPool "SL 1" "Pool 1", mcsTableAllowed "Pool 1" "qam64"] }, act := choosesMcsTable "SL 1" "qam256", cause := psschDuration "SL 1" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slMcsTable.watch : Watch slMcsTable where read := look (answeringAll "slMcsTable" (fun s => s.isDeed "selects the MCS table"))

/-! ## Process IDs and slots of a configured sidelink grant -/

/-- PeriodicitySL, in logical slots: T'max over 10240 ms, times sl-PeriodCG or sl-PRS-PeriodCG in ms. `none` when this is not a whole number: the rounding signs of the formula are lost in the text at hand, and nothing is judged then. -/
def periodicitySl (slots period : Int) : Option Int := if (slots * period) % 10240 == 0 then some (slots * period / 10240) else none
/-- The first slot of an SL transmission of the grant: its number S, CURRENT_slot, and the process ID associated. -/
def slCgSlot (cfg : String) (s slot id : Int) : Act := { verb := "associates the first slot of the sidelink grant", about := cfg, numbers := [s, slot, id] }
def isSlCgSlot (s : Step) : Bool := s.isDeed "associates the first slot of the sidelink grant"
def slPeriodParam := "sl-PeriodCG"
def prsPeriodParam := "sl-PRS-PeriodCG"
def cgOnDedicated (cfg : String) : Act := fact "on a Dedicated SL-PRS resource pool" "" cfg
def slotsOfPool := "number of slots of the resource pool in 10240 ms"
def slHarqCount := "sl-NrOfHARQ-Processes"
def slHarqOffset := "sl-HARQ-ProcID-offset"
def prsProcesses := "nrOfSL-PRSProc"
def slPeriodicity (m : Memory) (cfg : String) : Option Int := match m.knows slotsOfPool cfg, m.param (if m.is (cgOnDedicated cfg) then prsPeriodParam else slPeriodParam) cfg with
  | some t, some p => if 0 < t && 0 < p then periodicitySl t p else none
  | _, _ => none
def slProcessId (m : Memory) (cfg : String) (slot : Int) : Option Int := match slPeriodicity m cfg, (if m.is (cgOnDedicated cfg) then m.knows prsProcesses else m.param slHarqCount cfg) with
  | some per, some n => if 0 < n then some ((slot / per) % n + (if m.is (cgOnDedicated cfg) then 0 else (m.param slHarqOffset cfg).getD 0)) else none
  | _, _ => none

def slTimeOffset := "sl-TimeOffsetCG-Type1"

/-- The HARQ Process ID of the first slot of an SL transmission of a configured sidelink grant is [floor(CURRENT_slot / PeriodicitySL)] modulo sl-NrOfHARQ-Processes, plus sl-HARQ-ProcID-offset; on a Dedicated SL-PRS pool, the SL-PRS Process ID is that quotient modulo nrOfSL-PRSProc, without offset. CURRENT_slot is the logical slot in the pool. -/
abbrev slProcessDerived : Rule (Answer "slProcessDerived") where
  sources := [⟨"38.321", "5.22.1.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := ((x.act.at 1).bind (slProcessId x.m x.act.about)).isSome = true
  demands x := x.act.at 2 = (x.act.at 1).bind (slProcessId x.m x.act.about)
  respected := { m := { facts := [known slotsOfPool 10240 "SL CG 1", configured slPeriodParam [100] "SL CG 1", configured slHarqCount [4] "SL CG 1", configured slHarqOffset [8] "SL CG 1", configured slTimeOffset [30] "SL CG 1"] }, act := slCgSlot "SL CG 1" 5 530 9, cause := { verb := "begins" } }
  broken := { m := { facts := [known slotsOfPool 10240 "SL CG 1", configured slPeriodParam [100] "SL CG 1", configured slHarqCount [4] "SL CG 1", configured slHarqOffset [8] "SL CG 1"] }, act := slCgSlot "SL CG 1" 5 530 1, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slProcessDerived.watch : Watch slProcessDerived where read := look (answeringAll "slProcessDerived" (isSlCgSlot))

def slReference := "sl-ReferenceSlotCG-Type1"
def slStartSlot := "sl-StartSlotCG-Type2"
/-- The slot from which the occasions of the grant are counted: the reference slot, 0 by default, and the offset for Type 1; the slot where the grant was (re)initialised for Type 2. -/
def slOrigin (m : Memory) (cfg : String) : Option Int := (m.knows slStartSlot cfg) <|> (m.param slTimeOffset cfg).map (· + (m.knows slReference cfg).getD 0)
def slSlotOf (m : Memory) (cfg : String) (s : Int) : Option Int := match slOrigin m cfg, slPeriodicity m cfg, m.knows slotsOfPool cfg with
  | some o, some p, some t => some ((o + s * p) % t)
  | _, _, _ => none

/-- The first slot of the Sth sidelink grant of a configured sidelink grant is the logical slot of the pool (origin + S × PeriodicitySL) modulo T'max, T'max being the number of slots of the pool. The origin is sl-ReferenceSlotCG-Type1 + sl-TimeOffsetCG-Type1 for Type 1, and for Type 2 sl-StartSlotCG-Type2, the slot of the first transmission opportunity where the grant was (re)initialised. PeriodicitySL is T'max / 10240 ms times sl-PeriodCG, or sl-PRS-PeriodCG on a Dedicated SL-PRS pool. -/
abbrev slCgOccasions : Rule (Answer "slCgOccasions") where
  sources := [⟨"38.321", "5.8.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := ((x.act.at 0).bind (slSlotOf x.m x.act.about)).isSome = true
  demands x := x.act.at 1 = (x.act.at 0).bind (slSlotOf x.m x.act.about)
  respected := { m := { facts := [known slotsOfPool 10240 "SL CG 1", configured slPeriodParam [100] "SL CG 1", configured slTimeOffset [30] "SL CG 1", configured slHarqCount [4] "SL CG 1"] }, act := slCgSlot "SL CG 1" 103 90 0, cause := { verb := "begins" } }
  broken := { m := { facts := [known slotsOfPool 10240 "SL CG 1", configured slPeriodParam [100] "SL CG 1", configured slTimeOffset [30] "SL CG 1"] }, act := slCgSlot "SL CG 1" 103 10330 0, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slCgOccasions.watch : Watch slCgOccasions where read := look (answeringAll "slCgOccasions" (isSlCgSlot))

/-! ## Configuration, release and confirmation (5.8.3) -/

/-- RRC configures, or releases, this configured sidelink grant; `type` is 1 or 2. -/
def rrcConfiguresSl (cfg : String) (type : Int) : Act := { fromUpper "configured sidelink grant" cfg with numbers := [type] }
def rrcReleasesSl (cfg : String) : Act := fromUpper "release of the configured sidelink grant" cfg
def initialisesEvery (cfg period : String) : Act := { initialisesSl cfg with value := period }
def allSlGrants := "all its sidelink grants"

/-- When a configured sidelink grant Type 1 is configured, the entity stores the grant that RRC provides and initialises or re-initialises it, by sl-TimeOffsetCG-Type1 and sl-TimeResourceCG-Type1, to determine its PSCCH durations, PSSCH durations and SL-PRS occasions, recurring with sl-PeriodCG; on a Dedicated SL-PRS pool, its PSCCH durations and SL-PRS occasions, recurring with sl-PRS-PeriodCG. -/
abbrev slTypeOneConfigured : Rule (Answer "slTypeOneConfigured") where
  sources := [⟨"38.321", "5.8.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.num = some 1
  demands x := (let dedicated := x.m.is (cgOnDedicated x.act.about); !x.skips (stores configuredSl x.act.about) && tells x [(initialisesEvery x.act.about slPeriodParam, !dedicated), (initialisesEvery x.act.about prsPeriodParam, dedicated)]) = true
  respected := answer _ (rrcConfiguresSl "SL CG 1" 1) [stores configuredSl "SL CG 1", initialisesEvery "SL CG 1" slPeriodParam]
  broken := answer _ (rrcConfiguresSl "SL CG 1" 1) [stores configuredSl "SL CG 1", initialisesEvery "SL CG 1" slPeriodParam] { facts := [cgOnDedicated "SL CG 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slTypeOneConfigured.watch : Watch slTypeOneConfigured where read := look (answeringAll "slTypeOneConfigured" (fun s => s.saying == .cause && s.act.verb == "is told by upper layers" && s.act.name == "configured sidelink grant"))

/-- When RRC releases a configured sidelink grant, all the corresponding configurations are released and all the corresponding sidelink grants are cleared. -/
abbrev slReleased : Rule (Answer "slReleased") where
  sources := [⟨"38.321", "5.8.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := x.meets [releasesConfigurations x.act.about, clears allSlGrants x.act.about] = true
  respected := answer _ (rrcReleasesSl "SL CG 1") [releasesConfigurations "SL CG 1", clears allSlGrants "SL CG 1"]
  broken := answer _ (rrcReleasesSl "SL CG 1") [releasesConfigurations "SL CG 1"] {} [clears allSlGrants "SL CG 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slReleased.watch : Watch slReleased where read := look (answeringAll "slReleased" (fun s => s.saying == .cause && s.act == rrcReleasesSl s.act.about))

def slConfirmationCe := "Sidelink Configured Grant Confirmation MAC CE"
def pendingConfirmations (m : Memory) : List String := aboutsOf m ("pending " ++ slGrantConfirmation)

/-- While a configured sidelink grant confirmation is triggered and not cancelled, when the entity has UL resources for a new transmission, it generates a Sidelink Configured Grant Confirmation MAC CE and cancels the confirmation. Without such a confirmation, it generates none. -/
abbrev slConfirmationSent : Rule (Answer "slConfirmationSent") where
  sources := [⟨"38.321", "5.8.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.verb ≠ noResources.verb
  demands x := (let l := pendingConfirmations x.m; x.exactly (includes slConfirmationCe) (!l.isEmpty) && l.all fun c => !x.skips (cancelsReport slGrantConfirmation c)) = true
  respected := answer _ (newTxOn "PCell") [includes slConfirmationCe, cancelsReport slGrantConfirmation "SL CG 1"] { facts := [pendingFact slGrantConfirmation "SL CG 1"] }
  broken := answer _ (newTxOn "PCell") [includes slConfirmationCe]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slConfirmationSent.watch : Watch slConfirmationSent where read := look (answeringAll "slConfirmationSent" (isUlOpportunity))

/-- The pending or sent confirmation was triggered by the deactivation of this grant. -/
def slDeactivated (cfg : String) : Act := fact "a configured sidelink grant Type 2 deactivated by the PDCCH and not yet cleared" "" cfg

/-- A configured sidelink grant Type 2 is cleared immediately after the first transmission of the Sidelink Configured Grant Confirmation MAC CE that its deactivation triggered. -/
abbrev slClearedAfterConfirmation : Rule (Answer "slClearedAfterConfirmation") where
  sources := [⟨"38.321", "5.8.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (slDeactivated x.act.about) = true
  demands x := x.fulfils (clears configuredSl x.act.about) = true
  respected := answer _ (sendsCe slConfirmationCe "SL CG 1") [clears configuredSl "SL CG 1"] { facts := [slDeactivated "SL CG 1"] }
  broken := answer _ (sendsCe slConfirmationCe "SL CG 1") [] { facts := [slDeactivated "SL CG 1"] } [clears configuredSl "SL CG 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slClearedAfterConfirmation.watch : Watch slClearedAfterConfirmation where read := look (answeringAll "slClearedAfterConfirmation" (ceSent slConfirmationCe))

/-! ## SL DRX: the timers of a receiving UE (5.28.1, 5.28.2) -/

def slOnDuration := "sl-drx-onDurationTimer"
def slGcOnDuration := "sl-DRX-GC-BC-OnDurationTimer"
def slInactivity := "sl-drx-InactivityTimer"
def slGcInactivity := "sl-DRX-GC-InactivityTimer"
def slRetxTimer := "sl-drx-RetransmissionTimer"
def slGcRetxTimer := "sl-DRX-GC-RetransmissionTimer"
def slRtt := "sl-drx-HARQ-RTT-Timer"
def slDrxTimers : List String := [slOnDuration, slGcOnDuration, slInactivity, slGcInactivity, slRetxTimer, slGcRetxTimer]
def slDrxUsed := fact "configured with SL DRX"
/-- The other causes of the Active Time that the text lists. -/
def slActiveCauses : List String := ["within sl-LatencyBoundCSI-Report without the SL-CSI reporting MAC CE received", "between the request of SL-CSI reporting and the SL-CSI reporting MAC CE", "at a slot of a periodic transmission announced by the transmitting UE",
  "between a Direct Link Establishment Request and the RRCReconfigurationSidelink with the initial DRX configuration or the end of the establishment", "between an RRCReconfigurationSidelink with the initial DRX configuration and its answer"]
def slAwake (m : Memory) : Bool := (m.timers.any fun t => slDrxTimers.contains t.1) || slActiveCauses.any fun c => m.is (fact c)
def sciOccasion : Act := reaches "occasion of an SCI"
def sci := "SCI, 1st and 2nd stage"

/-- With SL DRX, while the sidelink is in Active Time, the entity monitors the SCI, 1st and 2nd stage. Active Time is the time while an on-duration, inactivity or retransmission timer of SL DRX runs (the unicast ones or those of groupcast and broadcast); the time of sl-LatencyBoundCSI-Report when the SL-CSI reporting MAC CE is not received, or from the request to the reception of this MAC CE;
the slots of the periodic transmissions that the transmitting UE announced; the time from a (ProSe) Direct Link Establishment Request to the RRCReconfigurationSidelink with the initial DRX configuration or to the end of the establishment; and the time from that RRCReconfigurationSidelink to its complete or failure message. -/
abbrev slDrxMonitoring : Rule (Answer "slDrxMonitoring") where
  sources := [⟨"38.321", "5.28.1"⟩, ⟨"38.321", "5.28.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is slDrxUsed = true ∧ slAwake x.m = true
  demands x := x.does (monitors sci) = true
  respected := answer _ (sciOccasion) [monitors sci] { facts := [slDrxUsed], timers := [(slInactivity, "pair 1")] }
  broken := answer _ (sciOccasion) [] { facts := [slDrxUsed], timers := [(slRetxTimer, "SL 1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slDrxMonitoring.watch : Watch slDrxMonitoring where read := look (answeringAll "slDrxMonitoring" (fun s => s.saying == .cause && s.act == sciOccasion))

def sciIs (property p : String) : Act := fact ("the process of an SCI " ++ property) "" p
def Memory.sci (m : Memory) (property p : String) : Bool := m.is (sciIs property p)
def sciUnicast := "for unicast"
def sciGroupcast := "for groupcast"
def sciBroadcast := "for broadcast"
def sciForUs := "whose Layer-1 IDs match the intended Layer-2 IDs"
def sciNext := "with a next retransmission opportunity"
def sciPsfch := "in a pool with PSFCH"
def sciFeedback := "with HARQ feedback enabled"
def sciNegativeOnly := "with negative-only acknowledgement"
def slUndecoded := "whose data was not successfully decoded"
def slNackLost := "whose negative acknowledgement was not transmitted because of the UL/SL prioritization"
def retxTimerOf (m : Memory) (p : String) : String := if m.sci sciUnicast p then slRetxTimer else slGcRetxTimer
def atNextSlot := "in the first slot after the expiry"

/-- When sl-drx-HARQ-RTT-Timer of a Sidelink process that is not a broadcast one expires, the retransmission timer (sl-drx-RetransmissionTimer, or sl-DRX-GC-RetransmissionTimer for groupcast) starts for it in the first slot after the expiry if its data was not successfully decoded, or if, for unicast, the negative acknowledgement was not transmitted because of the UL/SL prioritization; otherwise it does not start. -/
abbrev slRttExpired : Rule (Answer "slRttExpired") where
  sources := [⟨"38.321", "5.28.2"⟩, ⟨"38.321", "5.28.1"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.sci sciBroadcast x.act.about = false
  demands x := x.exactly (starts (retxTimerOf x.m x.act.about) x.act.about atNextSlot) (x.m.sci slUndecoded x.act.about || (x.m.sci sciUnicast x.act.about && x.m.sci slNackLost x.act.about)) = true
  respected := answer _ (expires slRtt "SL 1") [starts slRetxTimer "SL 1" atNextSlot] { facts := [sciIs sciUnicast "SL 1", sciIs slUndecoded "SL 1"] }
  broken := answer _ (expires slRtt "SL 1") [starts slRetxTimer "SL 1" atNextSlot] { facts := [sciIs sciUnicast "SL 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slRttExpired.watch : Watch slRttExpired where read := look (answeringAll "slRttExpired" (fun s => s.saying == .cause && s.act == expires slRtt s.act.about))

/-- An SCI is received for the process; `key` is its pair of Layer-2 IDs or, for groupcast, its destination. -/
def receivesSci (p key : String) : Act := { verb := "receives an SCI", about := p, value := key }
def atSciSlot := "in the first slot after the SCI reception"
def inactivityOf (m : Memory) (p : String) : String := if m.sci sciUnicast p then slInactivity else slGcInactivity
def isSci (s : Step) : Bool := causeIs "receives an SCI" s

/-- In the Active Time of SL DRX, when an SCI for a new transmission is received whose Layer-1 IDs are those expected, the inactivity timer starts or restarts in the first slot after it: sl-drx-InactivityTimer of the pair for unicast, when its Source Layer-1 ID is the 8 LSB of the intended Destination Layer-2 ID and its Destination Layer-1 ID the 16 LSB of the intended Source Layer-2 ID; sl-DRX-GC-InactivityTimer of the destination for groupcast, when its Destination Layer-1 ID is the 16 LSB of the intended Destination Layer-2 ID. For another SCI, it does not start. -/
abbrev slInactivityStarted : Rule (Answer "slInactivityStarted") where
  sources := [⟨"38.321", "5.28.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is slDrxUsed = true ∧ slAwake x.m = true
  demands x := x.exactly (starts (inactivityOf x.m x.act.about) x.act.value atSciSlot) (x.m.sci newData x.act.about && x.m.sci sciForUs x.act.about && !x.m.sci sciBroadcast x.act.about) = true
  respected := answer _ (receivesSci "SL 1" "pair 1") [starts slInactivity "pair 1" atSciSlot] { facts := [slDrxUsed, sciIs sciUnicast "SL 1", sciIs newData "SL 1", sciIs sciForUs "SL 1"], timers := [(slOnDuration, "pair 1")] }
  broken := answer _ (receivesSci "SL 1" "pair 1") [starts slInactivity "pair 1" atSciSlot] { facts := [slDrxUsed, sciIs sciUnicast "SL 1", sciIs sciForUs "SL 1"], timers := [(slOnDuration, "pair 1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slInactivityStarted.watch : Watch slInactivityStarted where read := look (answeringAll "slInactivityStarted" (isSci))

/-- In the Active Time of SL DRX, when an SCI indicates an SL transmission, the retransmission timer of its Sidelink process is stopped. -/
abbrev slRetxTimerStopped : Rule (Answer "slRetxTimerStopped") where
  sources := [⟨"38.321", "5.28.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is slDrxUsed = true ∧ x.m.runs (retxTimerOf x.m x.act.about) x.act.about = true
  demands x := x.fulfils (stops (retxTimerOf x.m x.act.about) x.act.about) = true
  respected := answer _ (receivesSci "SL 1" "pair 1") [stops slRetxTimer "SL 1"] { facts := [slDrxUsed, sciIs sciUnicast "SL 1"], timers := [(slRetxTimer, "SL 1")] }
  broken := answer _ (receivesSci "SL 1" "pair 1") [] { facts := [slDrxUsed, sciIs sciUnicast "SL 1"], timers := [(slRetxTimer, "SL 1")] } [stops slRetxTimer "SL 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slRetxTimerStopped.watch : Watch slRetxTimerStopped where read := look (answeringAll "slRetxTimerStopped" (isSci))

def rttValue := "sl-drx-HARQ-RTT-Timer of the process"
def timeToNextResource (p : String) (slots : Int) : Act := known "time to the next retransmission resource of the SCI" slots p
def rttParam (unicast feedback : Bool) : String := (if unicast then "sl-drx-HARQ-RTT-Timer" else "sl-DRX-GC-HARQ-RTT-Timer") ++ (if feedback then "1" else "2")
def rttWanted (m : Memory) (p : String) : Option Int :=
  if m.sci sciNext p then m.knows "time to the next retransmission resource of the SCI" p
  else if m.sci sciPsfch p then m.param (rttParam (m.sci sciUnicast p) (m.sci sciFeedback p)) else some 0

/-- For an SCI that indicates an SL transmission, unicast or groupcast, the value of sl-drx-HARQ-RTT-Timer comes: from the timing of the next retransmission resource, if the SCI indicates one; else, with PSFCH configured for the grant, from the configured timer: sl-drx-HARQ-RTT-Timer1 with HARQ feedback enabled or sl-drx-HARQ-RTT-Timer2 with it disabled for unicast, sl-DRX-GC-HARQ-RTT-Timer1 or sl-DRX-GC-HARQ-RTT-Timer2 for groupcast; else, without PSFCH, it is 0 slots. -/
abbrev slRttValue : Rule (Answer "slRttValue") where
  sources := [⟨"38.321", "5.28.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.sci sciBroadcast x.act.about = false ∧ (rttWanted x.m x.act.about).isSome = true
  demands x := x.act.num = rttWanted x.m x.act.about
  respected := { m := { facts := [sciIs sciUnicast "SL 1", sciIs sciPsfch "SL 1", sciIs sciFeedback "SL 1", configured (rttParam true true) [8]] }, act := sets rttValue 8 "SL 1", cause := receivesSci "SL 1" "pair 1" }
  broken := { m := { facts := [sciIs sciUnicast "SL 1"] }, act := sets rttValue 8 "SL 1", cause := receivesSci "SL 1" "pair 1" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slRttValue.watch : Watch slRttValue where read := look (answeringAll "slRttValue" (fun s => s.isDeed "sets" rttValue))

/-- The moments when the timer may start. -/
def afterPssch := "in the slot following the end of the PSSCH transmission"
def afterPsfchSent := "in the first slot after the end of the PSFCH transmission with the feedback"
def afterPsfchResource := "in the first slot after the end of the PSFCH resource of the feedback"
def afterLastPsfch := "in the first slot after the end of the last PSFCH occasion"
def psfchOccasions := "sl-NumPSFCH-Occasions"
/-- What became of the feedback. -/
def feedbackSent := "whose HARQ feedback was transmitted"
def feedbackPrioritized := "whose HARQ feedback was not transmitted because of the UL/SL prioritization"
def feedbackLbtFailed := "whose HARQ feedback was not transmitted because of an SL LBT failure"
def feedbackPositive := "whose HARQ feedback is a positive acknowledgement, with negative-only acknowledgement"
def rttStart (m : Memory) (p : String) : Option String :=
  let several := m.has psfchOccasions; let sent := m.sci feedbackSent p; let lost := m.sci feedbackPrioritized p; let lbt := m.sci feedbackLbtFailed p
  if !m.sci sciPsfch p then some afterPssch
  else if !m.sci sciFeedback p then some (if m.sci sciNext p then afterPssch else if several then afterLastPsfch else afterPsfchResource)
  else if m.sci sciUnicast p then (if several then (if sent then some afterPsfchSent else if lost || lbt then some afterLastPsfch else none) else if sent then some afterPsfchSent else if lost || lbt then some afterPsfchResource else none)
  else if m.sci sciNegativeOnly p then (if sent then some afterPsfchSent else if lost || m.sci feedbackPositive p then some afterPsfchResource else none)
  else if several then some afterLastPsfch else if sent then some afterPsfchSent else if lost then some afterPsfchResource else none

/-- sl-drx-HARQ-RTT-Timer of a unicast or groupcast Sidelink process starts: without PSFCH for the grant, or with HARQ feedback disabled and a retransmission scheduled in the SCI, in the slot after the PSSCH; with feedback disabled and no retransmission scheduled, after the PSFCH resource, or after the last PSFCH occasion if sl-NumPSFCH-Occasions is configured.
With feedback enabled: for unicast, after the PSFCH transmission that carries it; if it is not sent (UL/SL prioritization, SL LBT failure), after the PSFCH resource, or after the last occasion if several are configured. For groupcast with positive-negative acknowledgement, the same, but always after the last occasion if several are configured. For groupcast with negative-only acknowledgement, after the PSFCH transmission that carries it, or after the PSFCH resource if it is not sent because of the prioritization or because it is a positive one. -/
abbrev slRttStarted : Rule (Answer "slRttStarted") where
  sources := [⟨"38.321", "5.28.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.sci sciBroadcast x.act.about = false ∧ (rttStart x.m x.act.about).isSome = true
  demands x := some x.act.value = rttStart x.m x.act.about
  respected := { m := { facts := [sciIs sciGroupcast "SL 1", sciIs sciPsfch "SL 1", sciIs sciFeedback "SL 1", sciIs sciNegativeOnly "SL 1", sciIs feedbackPositive "SL 1"] }, act := starts slRtt "SL 1" afterPsfchResource, cause := receivesSci "SL 1" "group 1" }
  broken := { m := { facts := [sciIs sciGroupcast "SL 1", sciIs sciPsfch "SL 1", sciIs sciFeedback "SL 1", configured psfchOccasions [4], sciIs feedbackSent "SL 1"] }, act := starts slRtt "SL 1" afterPsfchSent, cause := receivesSci "SL 1" "group 1" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slRttStarted.watch : Watch slRttStarted where read := look (answeringAll "slRttStarted" (fun s => s.isDeed "starts" slRtt))

/-! ## SL DRX: the cycle -/

/-- A destination of groupcast or broadcast: a value that sl-DRX-GC-BC-PerQoS-List maps to one of its QoS profiles, or the default one of sl-DefaultDRX-GC-BC. -/
def perQos (quantity dst : String) (values : List Int) : Act := configured (quantity ++ " of sl-DRX-GC-BC-PerQoS-List") values dst
def byDefault (quantity : String) (value : Int) : Act := configured (quantity ++ " of sl-DefaultDRX-GC-BC") [value]
/-- A QoS profile of the destination is mapped to none of the profiles of the list. -/
def unmappedProfile (dst : String) : Act := fact "a destination with a QoS profile that sl-DRX-GC-BC-PerQoS-List does not map" "" dst
def gcCycle := "sl-DRX-GC-BC-Cycle"
def groupcastOf (dst : String) : Act := fact "a destination of groupcast" "" dst
def gcChoices (m : Memory) (quantity dst : String) : List Int := ((listParam m (quantity ++ " of sl-DRX-GC-BC-PerQoS-List") dst).getD [])
  ++ (if m.is (unmappedProfile dst) || ((listParam m (quantity ++ " of sl-DRX-GC-BC-PerQoS-List") dst).getD []).isEmpty then ((m.param (quantity ++ " of sl-DefaultDRX-GC-BC")).toList) else [])
def greatestOf : List Int → Option Int
  | [] => none
  | a :: l => some (l.foldl max a)

/-- For each Destination Layer-2 ID of groupcast or broadcast with SL DRX, the values that count are those that sl-DRX-GC-BC-PerQoS-List maps to its QoS profiles and, if one of its profiles is not in the list, the one of sl-DefaultDRX-GC-BC. Among them, the entity selects the shortest sl-DRX-GC-BC-Cycle, the longest sl-DRX-GC-BC-OnDurationTimer and, for groupcast, the longest sl-DRX-GC-InactivityTimer; the only one when there is only one. -/
abbrev slGroupParameters : Rule (Answer "slGroupParameters") where
  sources := [⟨"38.321", "5.28.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.act.name ∈ [gcCycle, slGcOnDuration, slGcInactivity] ∧ gcChoices x.m x.act.name x.act.about ≠ [] ∧ (x.act.name = slGcInactivity → x.m.is (groupcastOf x.act.about) = true)
  demands x := x.act.num = (if x.act.name == gcCycle then leastOf else greatestOf) (gcChoices x.m x.act.name x.act.about)
  respected := { m := { facts := [perQos gcCycle "group 1" [320, 160], byDefault gcCycle 80] }, act := sets gcCycle 160 "group 1", cause := { verb := "begins" } }
  broken := { m := { facts := [perQos gcCycle "group 1" [320, 160], byDefault gcCycle 80, unmappedProfile "group 1"] }, act := sets gcCycle 160 "group 1", cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slGroupParameters.watch : Watch slGroupParameters where read := look (answeringAll "slGroupParameters" (fun s => s.isDeed "sets" gcCycle || s.isDeed "sets" slGcOnDuration || s.isDeed "sets" slGcInactivity))

def slCycle := "sl-drx-Cycle"
def slStartOffset := "sl-drx-StartOffset"
def slSlotOffset := "sl-drx-SlotOffset"
def layerTwoId (dst : String) (id : Int) : Act := known "Destination Layer-2 ID" id dst
def slotsInSubframe := "number of slots in one subframe"
/-- The offsets of this destination come from its Layer-2 ID: groupcast, broadcast, the reception of a (ProSe) Direct Link Establishment Request, or of a discovery message. -/
def offsetsById (dst : String) : Act := fact "a destination whose SL DRX offsets come from its Layer-2 ID" "" dst

/-- For groupcast and broadcast, for the unicast reception of a Direct Link Establishment Request or ProSe Direct Link Establishment Request, and for the reception of a discovery message: sl-drx-StartOffset, in ms, is the Destination Layer-2 ID modulo sl-DRX-GC-BC-Cycle in ms; sl-drx-SlotOffset, in ms, is the Destination Layer-2 ID modulo the number of slots in a subframe, divided by this number. The deed gives the slot offset in slots, the numerator of this fraction. -/
abbrev slOffsetsDerived : Rule (Answer "slOffsetsDerived") where
  sources := [⟨"38.321", "5.28.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is (offsetsById x.act.about) = true ∧ (x.m.knows "Destination Layer-2 ID" x.act.about).isSome = true ∧ (if x.act.name = slStartOffset then x.m.number gcCycle x.act.about else x.m.knows slotsInSubframe).isSome = true
  demands x := ∀ id ∈ x.m.knows "Destination Layer-2 ID" x.act.about, ∀ n ∈ (if x.act.name = slStartOffset then x.m.number gcCycle x.act.about else x.m.knows slotsInSubframe), x.act.num = some (id % n)
  respected := { m := { facts := [offsetsById "group 1", layerTwoId "group 1" 1000], values := [sets gcCycle 160 "group 1"] }, act := sets slStartOffset 40 "group 1", cause := { verb := "begins" } }
  broken := { m := { facts := [offsetsById "group 1", layerTwoId "group 1" 1000], values := [sets gcCycle 160 "group 1"] }, act := sets slStartOffset 100 "group 1", cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slOffsetsDerived.watch : Watch slOffsetsDerived where read := look (answeringAll "slOffsetsDerived" (fun s => s.isDeed "sets" slStartOffset || s.isDeed "sets" slSlotOffset))

/-- A subframe begins for the sidelink of this pair or destination: its DFN and its number. -/
def slSubframe (key : String) (dfn n : Int) : Act := reaches "beginning of a sidelink subframe" key [dfn, n]
def afterSlSlotOffset := "after sl-drx-SlotOffset"
def slCycleOf (m : Memory) (key : String) : Option Int := (m.param slCycle key) <|> m.number gcCycle key
def slOffsetOf (m : Memory) (key : String) : Option Int := (m.param slStartOffset key) <|> m.number slStartOffset key
def slOnTimer (m : Memory) (key : String) : String := if (m.param slCycle key).isSome then slOnDuration else slGcOnDuration

/-- With an SL DRX cycle, the on-duration timer (sl-drx-onDurationTimer, or sl-DRX-GC-BC-OnDurationTimer for groupcast and broadcast) starts sl-drx-SlotOffset after the beginning of each subframe where [(DFN × 10) + subframe number] modulo the cycle equals sl-drx-StartOffset, and of no other. -/
abbrev slOnDurationStarted : Rule (Answer "slOnDurationStarted") where
  sources := [⟨"38.321", "5.28.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is slDrxUsed = true ∧ (slCycleOf x.m x.act.about).any (0 < ·) = true ∧ (slOffsetOf x.m x.act.about).isSome = true
  demands x := ∀ c ∈ slCycleOf x.m x.act.about, ∀ f ∈ x.act.at 0, ∀ s ∈ x.act.at 1, x.exactly (starts (slOnTimer x.m x.act.about) x.act.about afterSlSlotOffset) (some ((f * 10 + s) % c) == slOffsetOf x.m x.act.about) = true
  respected := answer _ (slSubframe "pair 1" 16 5) [starts slOnDuration "pair 1" afterSlSlotOffset] { facts := [slDrxUsed, configured slCycle [160] "pair 1", configured slStartOffset [5] "pair 1"] }
  broken := answer _ (slSubframe "pair 1" 16 6) [starts slOnDuration "pair 1" afterSlSlotOffset] { facts := [slDrxUsed, configured slCycle [160] "pair 1", configured slStartOffset [5] "pair 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slOnDurationStarted.watch : Watch slOnDurationStarted where read := look (answeringAll "slOnDurationStarted" (fun s => s.saying == .cause && s.act.verb == "reaches" && s.act.name == "beginning of a sidelink subframe"))

def slDrxCommandCe := "Sidelink DRX Command MAC CE"
def drxCommandFor (key : String) : Act := { receivesCe slDrxCommandCe [] with about := key }

/-- When a Sidelink DRX Command MAC CE is received for a unicast pair of Source and Destination Layer-2 ID, sl-drx-onDurationTimer and sl-drx-InactivityTimer of this pair stop. -/
abbrev slDrxCommandObeyed : Rule (Answer "slDrxCommandObeyed") where
  sources := [⟨"38.321", "5.28.2"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := True
  demands x := ([slOnDuration, slInactivity].all fun t => !x.m.runs t x.act.about || !x.skips (stops t x.act.about)) = true
  respected := answer _ (drxCommandFor "pair 1") [stops slInactivity "pair 1"] { timers := [(slInactivity, "pair 1")] }
  broken := answer _ (drxCommandFor "pair 1") [] { timers := [(slInactivity, "pair 1")] } [stops slInactivity "pair 1"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slDrxCommandObeyed.watch : Watch slDrxCommandObeyed where read := look (answeringAll "slDrxCommandObeyed" (fun s => causeIs "receives the MAC CE" s && s.act.name == slDrxCommandCe))

/-! ## SL DRX: the transmitting UE (5.28.3), and the Dedicated SL-PRS pool (5.28.1) -/

/-- The transmitting UE determines the SL DRX Active Time of a UE that receives its data: this timer runs there, or will run. -/
def runsAtPeer (timer dst : String) (later : Bool) : Act := fact (if later then "with the timer running later at the receiving UE" else "with the timer running at the receiving UE") timer (dst ++ " " ++ timer)
def determinesPeerActive (dst : String) (active : Bool) : Act := considers slActiveTime (if active then "active" else "not active") dst
def peerActive (m : Memory) (dst : String) : Bool := slDrxTimers.any fun t => m.is (runsAtPeer t dst false) || m.is (runsAtPeer t dst true)

/-- A UE that transmits SL-SCH data should keep aligned with the UE that receives it on the SL DRX Active Time: it takes it as active when an on-duration, inactivity or retransmission timer of SL DRX runs at the receiving UE, or will run there at the time considered. -/
abbrev slPeerActiveTime : Rule (Answer "slPeerActiveTime") where
  sources := [⟨"38.321", "5.28.3"⟩]
  strength := .should
  actors := ["UE"]
  applies x := peerActive x.m x.act.about = true
  demands x := x.act.value = "active"
  respected := { m := { facts := [runsAtPeer slInactivity "pair 1" true] }, act := determinesPeerActive "pair 1" true, cause := { verb := "begins" } }
  broken := { m := { facts := [runsAtPeer slInactivity "pair 1" true] }, act := determinesPeerActive "pair 1" false, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slPeerActiveTime.watch : Watch slPeerActiveTime where read := look (answeringAll "slPeerActiveTime" (fun s => s.isDeed "considers" slActiveTime))

/-- A resource for the initial transmission of a groupcast is chosen while this timer of the destination runs. -/
def choosesDuring (dst timer : String) : Act := { verb := "selects a resource for the initial groupcast transmission", about := dst, name := timer }

/-- The UE may select a resource for the initial transmission of a groupcast while the destination has one of its groupcast timers, the one of the on-duration or the one of inactivity, running. -/
abbrev slGroupcastInitialMay : Rule (Answer "slGroupcastInitialMay") where
  sources := [⟨"38.321", "5.28.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := True
  demands x := x.act.name = slGcOnDuration ∨ x.act.name = slGcInactivity
  respected := { m := {}, act := choosesDuring "group 1" slGcOnDuration, cause := { verb := "begins" } }
  broken := { m := {}, act := choosesDuring "group 1" slGcRetxTimer, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slGroupcastInitialMay.watch : Watch slGroupcastInitialMay where read := look (answeringAll "slGroupcastInitialMay" (fun s => s.isDeed "selects a resource for the initial groupcast transmission"))

/-- The entity transmits an SCI for its process towards this destination. -/
def transmitsSci (p key : String) : Act := { verb := "transmits an SCI", about := p, value := key }
def atOwnSciSlot := "in the first slot after the SCI transmission"

/-- When the entity transmits an SCI that indicates a new groupcast transmission, sl-DRX-GC-InactivityTimer starts or restarts for its Destination Layer-2 ID in the first slot after the transmission of the SCI. -/
abbrev slInactivityAtSender : Rule (Answer "slInactivityAtSender") where
  sources := [⟨"38.321", "5.28.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := x.m.is slDrxUsed = true ∧ x.m.sci newData x.act.about = true ∧ x.m.sci sciGroupcast x.act.about = true
  demands x := x.fulfils (starts slGcInactivity x.act.value atOwnSciSlot) = true
  respected := { m := { facts := [slDrxUsed, sciIs newData "SL 1", sciIs sciGroupcast "SL 1"] }, act := transmitsSci "SL 1" "group 1", cause := { verb := "begins" }, did := [starts slGcInactivity "group 1" atOwnSciSlot] }
  broken := { m := { facts := [slDrxUsed, sciIs newData "SL 1", sciIs sciGroupcast "SL 1"] }, act := transmitsSci "SL 1" "group 1", cause := { verb := "begins" }, omitted := [starts slGcInactivity "group 1" atOwnSciSlot] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slInactivityAtSender.watch : Watch slInactivityAtSender where read := look (answeringAll "slInactivityAtSender" (fun s => s.isDeed "transmits an SCI"))

/-- SL resources: those of an SL grant for a new transmission towards this destination (or pair), or none at all. -/
def slNewTx (key : String) : Act := { verb := "has SL resources allocated for a new transmission", about := key }
def noSlResources : Act := { verb := "has no SL resources for a new transmission" }
def isSlOpportunity (s : Step) : Bool := causeIs (slNewTx "").verb s || causeIs noSlResources.verb s
/-- The SL-SCH resources can take this MAC CE for this pair, with its subheader, as a result of logical channel prioritization. -/
def slRoomFor {k : String} (x : Answer k) (ce key : String) : Bool := x.act == slNewTx key && x.m.is (fitsFor ce key)

/-- While an SL DRX Command indication is triggered for a unicast pair: when SL resources for a new transmission can take the Sidelink DRX Command MAC CE with its subheader as a result of logical channel prioritization, this MAC CE is generated and the indication is cancelled; else, in resource allocation mode 1, an SR is triggered. -/
abbrev slDrxCommandSent : Rule (Answer "slDrxCommandSent") where
  sources := [⟨"38.321", "5.28.3"⟩]
  strength := .must
  actors := ["MAC entity"]
  applies x := aboutsOf x.m ("pending " ++ slDrxIndication) ≠ []
  demands x := ((aboutsOf x.m ("pending " ++ slDrxIndication)).all fun k => let room := slRoomFor x slDrxCommandCe k
    x.exactly (includesFor slDrxCommandCe k) room && (!room || !x.skips (cancelsReport slDrxIndication k)) && (room || !x.m.is slModeOne || !x.skips (triggersSrFor slDrxIndication k)) && (!room || !x.does (triggersSrFor slDrxIndication k))) = true
  respected := answer _ (noSlResources) [triggersSrFor slDrxIndication "pair 1"] { facts := [slModeOne, pendingFact slDrxIndication "pair 1"] }
  broken := answer _ (slNewTx "pair 1") [includesFor slDrxCommandCe "pair 1"] { facts := [pendingFact slDrxIndication "pair 1"] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slDrxCommandSent.watch : Watch slDrxCommandSent where read := look (answeringAll "slDrxCommandSent" (isSlOpportunity))

def appliesDedicated : Act := { verb := "applies the procedure on a Dedicated SL-PRS resource pool", numbers := [1] }

/-- Sidelink DRX and the procedure of the UE on a Dedicated SL-PRS resource pool are not applied at the same time. -/
abbrev slDrxNotWithDedicated : Rule (Answer "slDrxNotWithDedicated") where
  sources := [⟨"38.321", "5.28.1"⟩]
  strength := .must
  actors := ["UE", "MAC entity"]
  applies x := x.act.num = some 1
  demands x := x.m.is slDrxUsed = false
  respected := { m := {}, act := appliesDedicated, cause := { verb := "begins" } }
  broken := { m := { facts := [slDrxUsed] }, act := appliesDedicated, cause := { verb := "begins" } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def slDrxNotWithDedicated.watch : Watch slDrxNotWithDedicated where read := look (answeringAll "slDrxNotWithDedicated" (fun s => s.isDeed "applies the procedure on a Dedicated SL-PRS resource pool"))

def slGrantSubject : Subject where
  title := "Sidelink grants on the PDCCH and their PSSCH and PSCCH durations"
  members := [⟨slDynamicGrantUsed.watch⟩, ⟨slTypeTwoCommand.watch⟩, ⟨slAckedCleared.watch⟩, ⟨psschDurationUsed.watch⟩, ⟨pscchDurationUsed.watch⟩, ⟨slIntervalSignalled.watch⟩, ⟨slMcsModeOne.watch⟩, ⟨slMcsTable.watch⟩, ⟨slProcessDerived.watch⟩, ⟨slCgOccasions.watch⟩]
  scenario := exhibit 1 slDynamicGrantUsed.respected ++ exhibit 2 slTypeTwoCommand.respected ++ exhibit 3 slAckedCleared.respected ++ exhibit 4 psschDurationUsed.respected ++ exhibit 5 pscchDurationUsed.respected ++ exhibit 6 slIntervalSignalled.respected .deed ++ exhibit 7 slMcsModeOne.respected .deed ++ exhibit 8 slMcsTable.respected .deed ++ exhibit 9 slProcessDerived.respected .deed ++ exhibit 10 slCgOccasions.respected .deed
  together := Or.inr (by decide +kernel)

def slConfiguredSubject : Subject where
  title := "Configured sidelink grants"
  members := [⟨slTypeOneConfigured.watch⟩, ⟨slReleased.watch⟩, ⟨slConfirmationSent.watch⟩, ⟨slClearedAfterConfirmation.watch⟩]
  scenario := exhibit 1 slTypeOneConfigured.respected ++ exhibit 2 slReleased.respected ++ exhibit 3 slConfirmationSent.respected ++ exhibit 4 slClearedAfterConfirmation.respected
  together := Or.inr (by decide +kernel)

def slDrxSubject : Subject where
  title := "SL DRX of a receiving UE"
  members := [⟨slDrxMonitoring.watch⟩, ⟨slRttExpired.watch⟩, ⟨slInactivityStarted.watch⟩, ⟨slRetxTimerStopped.watch⟩, ⟨slRttValue.watch⟩, ⟨slRttStarted.watch⟩, ⟨slGroupParameters.watch⟩, ⟨slOffsetsDerived.watch⟩, ⟨slOnDurationStarted.watch⟩, ⟨slDrxCommandObeyed.watch⟩]
  scenario := exhibit 1 slDrxMonitoring.respected ++ exhibit 2 slRttExpired.respected ++ exhibit 3 slInactivityStarted.respected ++ exhibit 4 slRetxTimerStopped.respected ++ exhibit 5 slRttValue.respected .deed ++ exhibit 6 slRttStarted.respected .deed ++ exhibit 7 slGroupParameters.respected .deed ++ exhibit 8 slOffsetsDerived.respected .deed ++ exhibit 9 slOnDurationStarted.respected ++ exhibit 10 slDrxCommandObeyed.respected
  together := Or.inr (by decide +kernel)

def slDrxSenderSubject : Subject where
  title := "SL DRX of a transmitting UE"
  members := [⟨slPeerActiveTime.watch⟩, ⟨slGroupcastInitialMay.watch⟩, ⟨slInactivityAtSender.watch⟩, ⟨slDrxCommandSent.watch⟩, ⟨slDrxNotWithDedicated.watch⟩]
  scenario := exhibit 1 slPeerActiveTime.respected .deed ++ exhibit 2 slGroupcastInitialMay.respected .deed ++ exhibit 3 slInactivityAtSender.respected .deed ++ exhibit 4 slDrxCommandSent.respected ++ exhibit 5 slDrxNotWithDedicated.respected .deed
  together := Or.inr (by decide +kernel)

end FiveG.Mac
