import FiveG.NrRrc.ReconfEvaluation

/-! The execution of a subsequent CPAC (38.331 5.3.5.13.8), from what it releases to what it does with the bearers after the message of the selected cell is applied.

* **Two causes**, each about the cell group whose VarConditionalReconfig has the selected entry: `cpacRuns group`, the steps before the stored message is applied; `cpacEnds group`, what the UE does once it is.
* **The bearers** are facts, `execBearer "DRB 3" fields`, which the LTM cell switch (`ReconfLtmSwitch.lean`) uses too. Fields: `execNow`, in the UE configuration before the execution; `execNext`, in the configuration of the candidate; `execReference`, in the reference configuration; `keyToUse` and `execOldKey`, the key afterwards and before; `execAm`; the flags of pdcp-Config; what happens to its RLC bearers. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)

/-! ## Words for the bearers at an execution -/

def execBearer (id : String) (fields : List (String × String)) : Act := { verb := "has at the execution the bearer", about := pack ({ name := id, fields := fields } : RrcMessage) }
def execNow := "in the configuration of the UE"
def execNext := "in the candidate configuration"
def execReference := "in the reference configuration"
def execOldKey := "keyToUse before the execution"
def execAm := "AM DRB"
/-- One of its RLC bearers is re-established, or released, by the execution; it has an SCG RLC bearer now and in the candidate configuration. -/
def execRlcAgain := "RLC entity re-established"
def execRlcGone := "RLC bearer released"
def execScgRlc := "SCG RLC bearer, now and in the candidate configuration"
def execBearers {l : List Act} (x : RrcDeed l) : List RrcMessage := (x.known.filter fun a => a.verb == (execBearer "" []).verb).map fun a => unpack a.about
/-- The bearer that the deed is about satisfies this. -/
def execIs (p : RrcMessage → Bool) : SiCase := fun x => (execBearers x).any fun b => b.name == reconfItem x && p b
def execDrb (b : RrcMessage) : Bool := b.name.startsWith "DRB"
def execSrb (b : RrcMessage) : Bool := b.name.startsWith "SRB"
def execRlc := reestablishing "RLC entity of the bearer, as 38.322, at the execution"
def execPdcp := reestablishing "PDCP entity of the bearer, as 38.323, at the execution"
def execRecovers := carriesOut "trigger of data recovery in the PDCP entity of the bearer, as 38.323"
def execDiscards := carriesOut "trigger of SDU discard in the PDCP entity of the SRB, as 38.323"
/-- The configuration of the ciphering and of the integrity protection of a bearer with the key that keyToUse names, and what lower layers hear of its pdcp-Config; `due`: the bearers that get a new key. -/
def execKeyCases (due : {l : List Act} → RrcDeed l → RrcMessage → Bool) : List (Act × SiCase) :=
  [("master", reconfFromMaster), ("secondary", reconfFromSecondary)].flatMap (fun (k, source) =>
    [(reconfCiphers source, fun x => execIs (fun b => due x b && b.says "keyToUse" k && !(execDrb b && b.has "cipheringDisabled")) x), (reconfProtects source, fun x => execIs (fun b => due x b && b.says "keyToUse" k && (execSrb b || b.has "integrityProtection")) x)]) ++
  reconfContinues.map fun (f, _) => (tellsLower (f ++ " configured"), fun x => execIs (fun b => due x b && execDrb b && b.has f) x)

/-! ## What the execution releases -/

def cpacRuns (group : String) : Act := meetsInRrc "subsequent CPAC execution for the selected cells" group
def cpacEnds (group : String) : Act := meetsInRrc "end of the subsequent CPAC execution, once the stored message is applied" group
/-- The execution is for this cell group. -/
def execOn (group : String) : SiCase := fun x => x.cause.value == group
/-- Kind for `reconfHas`: a dedicated radio configuration that the UE has for this cell group; what is for no cell group counts for the MCG. -/
def cpacHeld (group : String) : String := "dedicated radio configuration of the " ++ group
/-- What the release leaves, when the entry is of the MCG, and when it is of the SCG. -/
def cpacKept : List String :=
  ["C-RNTI of the MCG", "AS security configuration associated with the master key", "AS security configuration associated with the secondary key", "logicalChannelIdentity and logicalChannelIdentityExt of the RLC bearers", "RLC entities of the RLC bearers, with state variables, buffers and timers",
   "bh-LogicalChannelIdentity of the BH RLC channels", "RLC entities of the BH RLC channels, with state variables, buffers and timers", "VarConditionalReconfig", "VarServingSecurityCellSetID", "logged measurement configuration", "successPSCell-Config"]
def cpacKeptOfScg : List String := ["AS security configuration associated with the secondary key", "VarConditionalReconfig", "successPSCell-Config"]
def cpacDrops (group thing : String) : Act := reconfOn (releasing (cpacHeld group)) thing
/-- In a subsequent CPAC execution the UE releases its dedicated radio configuration, except what follows, which it keeps.
    With an entry of the VarConditionalReconfig of the MCG, it releases the one of both cell groups, but not: the C-RNTI of the MCG; the AS security configurations of the master key and of the secondary key; the logical channel identities of the RLC bearers and of the BH RLC channels, with their RLC entities; VarConditionalReconfig and VarServingSecurityCellSetID; the logged measurement configuration; successPSCell-Config.
    With an entry of the VarConditionalReconfig of the SCG, it releases the one of the SCG only, but not: the AS security configuration of the secondary key; VarConditionalReconfig; successPSCell-Config. -/
abbrev cpacReleases : Rule (RrcDeed [releasing (cpacHeld "MCG"), releasing (cpacHeld "SCG")]) where
  sources := [⟨"38.331", "5.3.5.13.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (cpacRuns x.cause.value) ∧ (reconfOwns x (cpacHeld "MCG") ∧ FiveG.NrIdle.kind x.deed = releasing (cpacHeld "MCG") ∨ reconfOwns x (cpacHeld "SCG") ∧ FiveG.NrIdle.kind x.deed = releasing (cpacHeld "SCG"))
  demands x := x.done = if x.cause.value == "MCG" then !cpacKept.contains (reconfItem x) else FiveG.NrIdle.kind x.deed == releasing (cpacHeld "SCG") && !cpacKeptOfScg.contains (reconfItem x)
  respected := upon (cpacRuns "MCG") (cpacDrops "MCG" "measConfig") [reconfHas (cpacHeld "MCG") "measConfig"]
  broken := upon (cpacRuns "SCG") (cpacDrops "MCG" "measConfig") [reconfHas (cpacHeld "MCG") "measConfig"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpacReleases.watch : Watch cpacReleases where read := rrcDeeds [releasing (cpacHeld "MCG"), releasing (cpacHeld "SCG")]

/-- Deed: the UE loses, by a release or a reset, this entity of the bearer with its state variables, buffers and timers. -/
def cpacLoses (entity : String) : Act := releasing (entity ++ " entity of the bearer, or its state variables, buffers or timers")
/-- When it releases the configuration for a subsequent CPAC, the UE keeps the PDCP and SDAP entities of each SRB and DRB that it has, with their state variables, buffers and timers; and their RLC entities too if the entry is of the VarConditionalReconfig of the MCG. -/
abbrev cpacKeepsEntities : Rule (RrcDeed (["RLC", "PDCP", "SDAP"].map cpacLoses)) where
  sources := [⟨"38.331", "5.3.5.13.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (cpacRuns x.cause.value) ∧ execIs (·.has execNow) (x.retag []) = true ∧ (FiveG.NrIdle.kind x.deed ≠ cpacLoses "RLC" ∨ x.cause.value = "MCG")
  demands x := x.done = false
  respected := upon (cpacRuns "MCG") (reconfOn (cpacLoses "RLC") "DRB 1") [execBearer "DRB 1" [(execNow, present)]] (done := false)
  broken := upon (cpacRuns "SCG") (reconfOn (cpacLoses "PDCP") "DRB 1") [execBearer "DRB 1" [(execNow, present)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpacKeepsEntities.watch : Watch cpacKeepsEntities where read := rrcDeeds (["RLC", "PDCP", "SDAP"].map cpacLoses)

/-- The values to start again from, for a cell group: the one of the entry, or both when this is the MCG. -/
def cpacForGroup : SiCase := fun x => reconfItem x == "SCG" || (reconfItem x == "MCG" && execOn "MCG" x)
def cpacStartCases : List (Act × SiCase) :=
  [(releasing "fields of the configuration of the bearer except srb-Identity, drb-Identity and securityConfig", execIs (·.has execNow)),
   (releasing "all common radio configurations except ServingCellConfigCommon of the PCell", execOn "MCG"), (releasing "all common radio configurations associated with the SCG", execOn "SCG"),
   (applying "default MAC Cell Group configuration of 9.2.2, for a subsequent CPAC", cpacForGroup), (applying "default values of 9.2.3 for T310, N310 and N311, for a subsequent CPAC", cpacForGroup), (applying "default value of 9.2.3 for T311 of the MCG, for a subsequent CPAC", execOn "MCG"),
   (applying "default L1 parameter values, for a subsequent CPAC", cpacForGroup)]
/-- In a subsequent CPAC execution, each of these only in its case: for each SRB and DRB that it has, the UE releases all fields of its configuration except srb-Identity, drb-Identity and securityConfig.
    With an entry of the VarConditionalReconfig of the MCG, it releases all common radio configurations except ServingCellConfigCommon of the PCell, and applies for the MCG and the SCG the default MAC Cell Group configuration of 9.2.2, the default values of 9.2.3 for T310, N310 and N311, and the default L1 parameter values; it uses the one for T311 too, for the MCG.
    With an entry of the SCG, it releases the common radio configurations of the SCG only, and applies these defaults for the SCG only, without T311. -/
abbrev cpacStartsAgain : Rule (RrcDeed (cpacStartCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.13.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (cpacRuns x.cause.value) ∧ siInCases x cpacStartCases
  demands x := x.done = siDue x cpacStartCases
  respected := upon (cpacRuns "MCG") (reconfOn (applying "default MAC Cell Group configuration of 9.2.2, for a subsequent CPAC") "SCG")
  broken := upon (cpacRuns "SCG") (reconfOn (applying "default MAC Cell Group configuration of 9.2.2, for a subsequent CPAC") "MCG")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpacStartsAgain.watch : Watch cpacStartsAgain where read := rrcDeeds (cpacStartCases.map (·.1))

/-! ## The key and the reference configuration -/

/-- The stored values: securityCellSetId in the entry of the selected cell, the one in VarServingSecurityCellSetID, and the first sk-Counter in the sk-CounterList of that security cell set. -/
def cpacSet := "securityCellSetId of the selected entry"
def cpacServing := "servingSecurityCellSetId"
def cpacFirst := "first sk-Counter of the security cell set of the selected entry"
def cpacNewSet : SiCase := fun x => (x.value cpacSet).any fun s => x.value cpacServing != some s
/-- Fact: the entry of the selected cell has scpac-ConfigComplete. -/
def cpacComplete := hasInfoIn "entry of the selected cell in VarConditionalReconfig" "scpac-ConfigComplete"
def cpacKeyCases : List (Act × SiCase) :=
  [(considering "the sk-Counter value" "the selected one", fun x => cpacNewSet x && x.value cpacFirst == some (reconfItem x)), (actsAs "5.3.5.7" "selected sk-Counter of a subsequent CPAC", cpacNewSet), (discarding "sk-Counter value of the sk-CounterList of the security cell set", fun x => cpacNewSet x && x.value cpacFirst == some (reconfItem x)),
   (carriesOut "replacement of servingSecurityCellSetId by the securityCellSetId of the selected cell", fun x => cpacNewSet x && (x.value cpacServing).isSome), (storing "securityCellSetId of the selected cell, as servingSecurityCellSetId", fun x => cpacNewSet x && (x.value cpacServing).isNone),
   (considering "scpac-ReferenceConfiguration in the VarConditionalReconfig of the MCG" "the current configuration of the UE", fun x => execOn "MCG" x && x.isNot cpacComplete), (considering "scpac-ReferenceConfiguration in the VarConditionalReconfig of the SCG" "the current configuration of the SCG", fun x => execOn "SCG" x && x.isNot cpacComplete)]
/-- In a subsequent CPAC execution, when the selected entry has a securityCellSetId and VarServingSecurityCellSetID has none or another one, and only then, the UE takes the first sk-Counter of the sk-CounterList of this security cell set as the selected one, performs the security key update of 5.3.5.7 with it and removes it from the list; it puts the securityCellSetId in VarServingSecurityCellSetID, in the place of the one there, or as a new one.
    When the selected entry has no scpac-ConfigComplete, and only then, the UE takes the scpac-ReferenceConfiguration of this VarConditionalReconfig as its current configuration, or, for the SCG, as the current configuration of the SCG. -/
abbrev cpacTakesKey : Rule (RrcDeed (cpacKeyCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.13.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (cpacRuns x.cause.value) ∧ siInCases x cpacKeyCases
  demands x := x.done = siDue x cpacKeyCases
  respected := siWithValues (upon (cpacRuns "MCG") (reconfOn (considering "the sk-Counter value" "the selected one") "12")) [(cpacSet, "2"), (cpacServing, "1"), (cpacFirst, "12")]
  broken := siWithValues (upon (cpacRuns "MCG") (actsAs "5.3.5.7" "selected sk-Counter of a subsequent CPAC")) [(cpacSet, "2"), (cpacServing, "2"), (cpacFirst, "12")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpacTakesKey.watch : Watch cpacTakesKey where read := rrcDeeds (cpacKeyCases.map (·.1))

/-! ## The bearers -/

/-- The DRB is in the candidate configuration and in the one of the UE. -/
def cpacStays (b : RrcMessage) : Bool := execDrb b && b.has execNow && b.has execNext
/-- Its key changes: another keyToUse, or the secondary key with a new sk-Counter. -/
def cpacRekeys {l : List Act} (x : RrcDeed l) (b : RrcMessage) : Bool := x.cause.value == "MCG" && cpacStays b && (b.get "keyToUse" != b.get execOldKey || (b.says execOldKey "secondary" && x.is reconfNewSkCounter))
def cpacPlain {l : List Act} (x : RrcDeed l) (b : RrcMessage) : Bool := x.cause.value == "MCG" && cpacStays b && !cpacRekeys x b
/-- SRB3 or SRB5, in the configuration of the UE and in the one of the candidate. -/
def cpacSrb {l : List Act} (x : RrcDeed l) (b : RrcMessage) : Bool := x.cause.value == "MCG" && ["SRB 3", "SRB 5"].contains b.name && b.has execNow && b.has execNext
def cpacSrbRekeys {l : List Act} (x : RrcDeed l) (b : RrcMessage) : Bool := cpacSrb x b && x.is reconfNewSkCounter
def cpacOfScg {l : List Act} (x : RrcDeed l) (b : RrcMessage) : Bool := x.cause.value == "SCG" && cpacStays b
def cpacBearerCases : List (Act × SiCase) :=
  [(execRlc, fun x => execIs (fun b => cpacOfScg x b || cpacRekeys x b || cpacSrb x b) x), (reestablishing "SCG RLC entity of the bearer, as 38.322", fun x => execIs (fun b => cpacPlain x b && b.has execScgRlc) x), (execPdcp, fun x => execIs (fun b => cpacRekeys x b || cpacSrbRekeys x b) x),
   (execRecovers, fun x => execIs (fun b => b.has execAm && (cpacOfScg x b || (cpacPlain x b && (b.has execScgRlc || b.has execRlcAgain || b.has execRlcGone)))) x), (execDiscards, fun x => execIs (fun b => cpacSrb x b && !cpacSrbRekeys x b) x)] ++ execKeyCases fun x b => cpacRekeys x b || cpacSrbRekeys x b
/-- After the end of a subsequent CPAC execution, the UE does the following for the bearers of the RadioBearerConfig of the selected configuration that it had already, and none of it otherwise.
    Entry of the VarConditionalReconfig of the SCG: for each DRB it re-establishes the RLC entity, and for an AM DRB triggers data recovery in PDCP.
    Entry of the MCG, DRB whose keyToUse changes, or that used the secondary key while a new sk-Counter was selected: it configures the PDCP entity with ciphering, unless cipheringDisabled, and, with integrityProtection, with integrity protection, both by the key that keyToUse names; tells lower layers of drb-ContinueROHC, drb-ContinueEHC-DL, drb-ContinueEHC-UL and drb-ContinueUDC where pdcp-Config has them; and re-establishes the RLC and the PDCP entity.
    Entry of the MCG, other DRB: it re-establishes the SCG RLC entity if the DRB has an SCG RLC bearer now and in the selected configuration; for an AM DRB it triggers data recovery in PDCP if an RLC entity of it is re-established or an RLC bearer of it released.
    Entry of the MCG, SRB3 or SRB5: with a new sk-Counter, it configures the PDCP entity with integrity protection and ciphering by the secondary key and re-establishes it; otherwise it triggers the discard of SDUs in it; in both cases it re-establishes the RLC entity. -/
abbrev cpacTreatsBearers : Rule (RrcDeed (cpacBearerCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.13.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (cpacEnds x.cause.value) ∧ siInCases x cpacBearerCases
  demands x := x.done = siDue x cpacBearerCases
  respected := upon (cpacEnds "MCG") (reconfOn (reconfCiphers reconfFromSecondary) "DRB 1") [reconfNewSkCounter, execBearer "DRB 1" [(execNow, present), (execNext, present), ("keyToUse", "secondary"), (execOldKey, "secondary")]]
  broken := upon (cpacEnds "MCG") (reconfOn execPdcp "DRB 1") [execBearer "DRB 1" [(execNow, present), (execNext, present), ("keyToUse", "secondary"), (execOldKey, "secondary")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpacTreatsBearers.watch : Watch cpacTreatsBearers where read := rrcDeeds (cpacBearerCases.map (·.1))

def cpacReleasesBearer := releasing "radio bearer with its logical channels, at the end of a subsequent CPAC execution"
/-- At the end of a subsequent CPAC execution, the UE releases each radio bearer, with its logical channels, that it had and that is not in the configuration of the selected candidate, nor, when this one has no scpac-ConfigComplete, in the reference configuration. It releases no other. -/
abbrev cpacReleasesOthers : Rule (RrcDeed [cpacReleasesBearer]) where
  sources := [⟨"38.331", "5.3.5.13.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after (cpacEnds x.cause.value) ∧ execIs (·.has execNow) (x.retag []) = true
  demands x := x.done = execIs (fun b => !b.has execNext && (x.is cpacComplete || !b.has execReference)) (x.retag [])
  respected := upon (cpacEnds "MCG") (reconfOn cpacReleasesBearer "DRB 2") [cpacComplete, execBearer "DRB 2" [(execNow, present), (execReference, present)]]
  broken := upon (cpacEnds "MCG") (reconfOn cpacReleasesBearer "DRB 2") [execBearer "DRB 2" [(execNow, present), (execReference, present)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def cpacReleasesOthers.watch : Watch cpacReleasesOthers where read := rrcDeeds [cpacReleasesBearer]

/-! ## The subject -/

def cpacTurn (cause : Act) (known : List Act) (cases : List (Act × SiCase)) (things : List String) (values : List (String × String) := []) : List (FiveG.Nas.Saying × Act) := reconfTurn cause known [cases] things values
/-- A UE changes its PSCell with a new key; another does it in its SCG with the same one. -/
def cpacScenario : List Event := siCourse
  [cpacTurn (cpacRuns "MCG") [reconfHas (cpacHeld "MCG") "measConfig", reconfHas (cpacHeld "MCG") "C-RNTI of the MCG", execBearer "DRB 1" [(execNow, present)]] cpacStartCases ["MCG", "SCG", "DRB 1"] ++
     [(.deed, cpacDrops "MCG" "measConfig"), (.omission, cpacDrops "MCG" "C-RNTI of the MCG"), (.omission, reconfOn (cpacLoses "PDCP") "DRB 1")] ++ cpacTurn (cpacRuns "MCG") [] cpacKeyCases ["12"] [(cpacSet, "2"), (cpacFirst, "12")] ++
     cpacTurn (cpacEnds "MCG") [reconfNewSkCounter, execBearer "DRB 2" [(execNow, present), (execNext, present), ("keyToUse", "secondary"), (execOldKey, "secondary"), ("drb-ContinueROHC", "true")], execBearer "SRB 3" [(execNow, present), (execNext, present), ("keyToUse", "secondary")], execBearer "DRB 4" [(execNow, present)]] cpacBearerCases ["DRB 2", "SRB 3"] ++
     [(.deed, reconfOn cpacReleasesBearer "DRB 4"), (.omission, reconfOn cpacReleasesBearer "DRB 2")],
   cpacTurn (cpacEnds "SCG") [execBearer "DRB 1" [(execNow, present), (execNext, present), (execAm, present), ("keyToUse", "secondary"), (execOldKey, "secondary")]] cpacBearerCases ["DRB 1"]]
def cpacSubject : Subject where
  title := "Execution of a subsequent CPAC"
  members := [⟨cpacReleases.watch⟩, ⟨cpacKeepsEntities.watch⟩, ⟨cpacStartsAgain.watch⟩, ⟨cpacTakesKey.watch⟩, ⟨cpacTreatsBearers.watch⟩, ⟨cpacReleasesOthers.watch⟩]
  scenario := cpacScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
