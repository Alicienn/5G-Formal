import FiveG.NrRrc.ReconfLtm

/-! The execution of an LTM cell switch (38.331 5.3.5.18.6).

* **Two causes**, each about the cell group on which the switch is triggered: `ltmRuns group`, up to the application of the message of the candidate; `ltmEnds group`, what the UE does at or after the end of the procedure, once this message is applied. In the turns of that message itself, `ReconfWords.lean` has the fact `reconfByLtm`.
* **The reason** is a fact, `ltmDueTo`.
* **The candidate** that lower layers indicate, or that is selected, is a fact too, `ltmTarget id fields`, with the fields of its LTM-Candidate; `ltmOverNrDc` if it comes from ltm-ConfigNRDC, `ltmForGroup` once for each cell group that its message configures, `ltmReference` if its LTM-Config has an ltm-ReferenceConfiguration, `ltmReferenceMeas` if this one has measConfig.
* **The bearers** are those of `ReconfCpac.lean`, and here every bearer has `execOldKey`, the key that it uses before. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)

def ltmRuns (group : String) : Act := meetsInRrc "LTM cell switch" group
def ltmEnds (group : String) : Act := meetsInRrc "end of the LTM cell switch, once the message of the candidate is applied" group
def ltmIn {l : List Act} (x : RrcDeed l) : Bool := x.after (ltmRuns x.cause.value)
def ltmAfter {l : List Act} (x : RrcDeed l) : Bool := x.after (ltmEnds x.cause.value)
/-- Fact: what triggers the cell switch. -/
def ltmDueTo (reason : String) : Act := fact ("in an LTM cell switch due to " ++ reason)
def ltmByLower := ltmDueTo "an indication of lower layers"
def ltmByT311 := ltmDueTo "a cell selection while T311 ran"
def ltmByL3 := ltmDueTo "execution conditions based on L3 measurements"
def ltmByL1 := ltmDueTo "execution conditions based on L1 measurements"
def ltmTarget (id : String) (fields : List (String × String)) : Act := { verb := "switches to the LTM candidate", about := pack ({ name := id, fields := fields } : RrcMessage) }
def ltmOverNrDc := "configured by ltm-ConfigNRDC"
def ltmForGroup := "cell group of the RRCReconfiguration in ltm-CandidateConfig"
def ltmReference := "ltm-ReferenceConfiguration"
def ltmReferenceMeas := "measConfig in ltm-ReferenceConfiguration"
def ltmTargetOf {l : List Act} (x : RrcDeed l) : RrcMessage := ((x.known.find? fun a => a.verb == (ltmTarget "" []).verb).map fun a => unpack a.about).getD {}
def ltmTargetHas (field : String) : SiCase := fun x => (ltmTargetOf x).has field
/-- The deed is about the candidate. -/
def ltmAbout : SiCase := fun x => (ltmTargetOf x).name == reconfItem x && reconfItem x != ""

/-! ## The selection -/

/-- Kind for `reconfHas`: a candidate whose execution conditions have triggered the cell switch. -/
def ltmTriggered := "LTM candidate that has triggered the cell switch"
def ltmByItsConditions {l : List Act} (x : RrcDeed l) : Bool := x.is ltmByL3 || x.is ltmByL1
def ltmSelects := considering "the LTM candidate configuration" "the selected cell for the LTM cell switch execution"
def ltmOthersTriggered {l : List Act} (x : RrcDeed l) : Bool := x.known.any fun a => a.verb == (reconfHas "" "").verb && a.name == ltmTriggered && a.value != reconfItem x
def ltmOtherSelected {l : List Act} (x : RrcDeed l) : Bool := x.earlier.any fun a => FiveG.NrIdle.kind a == ltmSelects && a.about != x.deed.about
/-- When execution conditions trigger the LTM cell switch, the UE selects the candidate that has triggered it; if several have, one of them, which it chooses, and no second one. -/
abbrev ltmSelectsOne : Rule (RrcDeed [ltmSelects]) where
  sources := [⟨"38.331", "5.3.5.18.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ltmIn x ∧ ltmByItsConditions x = true
  demands x := if x.done then reconfOwns x ltmTriggered = true ∧ ltmOtherSelected x = false else reconfOwns x ltmTriggered = false ∨ ltmOthersTriggered x = true
  respected := upon (ltmRuns "MCG") (reconfOn ltmSelects "2") [ltmByL1, reconfHas ltmTriggered "2", reconfHas ltmTriggered "3"]
  broken := upon (ltmRuns "MCG") (reconfOn ltmSelects "2") [ltmByL1, reconfHas ltmTriggered "2"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmSelectsOne.watch : Watch ltmSelectsOne where read := rrcDeeds [ltmSelects]

/-- When an event based on L3 measurements triggers the LTM cell switch, and only then, the UE tells lower layers so, with the identity of the selected candidate and of no other. -/
abbrev ltmTellsFulfilment : Rule (RrcDeed [tellsLower "fulfilment of an event based on L3 measurements for an LTM cell switch, with the selected target configuration ID"]) where
  sources := [⟨"38.331", "5.3.5.18.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ltmIn x
  demands x := x.done = (x.is ltmByL3 && ltmAbout (x.retag []))
  respected := upon (ltmRuns "MCG") (reconfOn (tellsLower "fulfilment of an event based on L3 measurements for an LTM cell switch, with the selected target configuration ID") "2") [ltmByL3, ltmTarget "2" []]
  broken := upon (ltmRuns "MCG") (reconfOn (tellsLower "fulfilment of an event based on L3 measurements for an LTM cell switch, with the selected target configuration ID") "2") [ltmByL1, ltmTarget "2" []]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmTellsFulfilment.watch : Watch ltmTellsFulfilment where read := rrcDeeds [tellsLower "fulfilment of an event based on L3 measurements for an LTM cell switch, with the selected target configuration ID"]

/-! ## What the cell switch releases -/

/-- Kinds for `reconfHas`: a dedicated or common radio configuration that the UE received on SRB1 inside mrdc-SecondaryCellGroup or on SRB3, which is the one of the SCG; another one. -/
def ltmHeld (group : String) : String := if group == "SCG" then "radio configuration received in mrdc-SecondaryCellGroup or on SRB3" else "radio configuration received neither in mrdc-SecondaryCellGroup nor on SRB3"
/-- What both releases leave. -/
def ltmKeptAlways : List String :=
  ["radio bearer configuration of RadioBearerConfig", "logicalChannelIdentity and logicalChannelIdentityExt of the RLC bearers", "RLC entities of the RLC bearers, with state variables, buffers and timers", "bh-LogicalChannelIdentity of the BH RLC channels", "RLC entities of the BH RLC channels, with state variables, buffers and timers",
   "VarLTM-ServingCellNoResetID of this cell group", "VarLTM-ServingCellUE-MeasuredTA-ID of this cell group", "VarLTM-ServingCellNoSecurityChange of this cell group", "ltm-Config"]
def ltmKeptOfMcg : List String := ["ltm-ConfigNRDC", "C-RNTI of the MCG", "AS security configuration associated with the master key", "logged measurement configuration", "successHO-Config"]
def ltmKeptOfScg : List String := ["AS security configuration associated with the secondary key"]
/-- The switch is on the SCG, to a candidate of ltm-ConfigNRDC. -/
def ltmScgOverNrDc : SiCase := fun x => execOn "SCG" x && ltmTargetHas ltmOverNrDc x
def ltmDrops (group thing : String) : Act := reconfOn (releasing (ltmHeld group)) thing
def ltmOfMcg {l : List Act} (x : RrcDeed l) : Bool := FiveG.NrIdle.kind x.deed == releasing (ltmHeld "MCG")
/-- In an LTM cell switch the UE releases its dedicated and common radio configurations in two parts, each only in its case, except what follows, which it keeps.
    On the MCG, or on the SCG to a candidate of ltm-ConfigNRDC: those that came neither in mrdc-SecondaryCellGroup on SRB1 nor on SRB3. On the SCG: those that came in one of these two ways.
    Both leave: the configuration of RadioBearerConfig; the logical channel identities of the RLC bearers and of the BH RLC channels, with their RLC entities; the three VarLTM variables of the serving cell of this cell group; ltm-Config. The first leaves also ltm-ConfigNRDC, the C-RNTI of the MCG, the AS security configuration of the master key, the logged measurement configuration, successHO-Config, and, in a switch on the SCG to a candidate of ltm-ConfigNRDC, ServingCellConfigCommon of the PCell. The second leaves also the AS security configuration of the secondary key. -/
abbrev ltmReleasesHeld : Rule (RrcDeed [releasing (ltmHeld "MCG"), releasing (ltmHeld "SCG")]) where
  sources := [⟨"38.331", "5.3.5.18.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ltmIn x = true ∧ reconfOwns x x.deed.name = true
  demands x := x.done = if ltmOfMcg x then (execOn "MCG" (x.retag []) || ltmScgOverNrDc (x.retag [])) && !(ltmKeptAlways ++ ltmKeptOfMcg).contains (reconfItem x) && !(ltmScgOverNrDc (x.retag []) && reconfItem x == "ServingCellConfigCommon of the PCell") else execOn "SCG" (x.retag []) && !(ltmKeptAlways ++ ltmKeptOfScg).contains (reconfItem x)
  respected := upon (ltmRuns "MCG") (ltmDrops "MCG" "measConfig") [reconfHas (ltmHeld "MCG") "measConfig", ltmTarget "2" []]
  broken := upon (ltmRuns "SCG") (ltmDrops "MCG" "ServingCellConfigCommon of the PCell") [reconfHas (ltmHeld "MCG") "ServingCellConfigCommon of the PCell", ltmTarget "2" [(ltmOverNrDc, present)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmReleasesHeld.watch : Watch ltmReleasesHeld where read := rrcDeeds [releasing (ltmHeld "MCG"), releasing (ltmHeld "SCG")]

/-- The bearer uses the key of the cell group of the switch: the master key for the MCG, the secondary key for the SCG. -/
def ltmOwnKey {l : List Act} (x : RrcDeed l) (b : RrcMessage) : Bool := b.says execOldKey (if x.cause.value == "SCG" then "secondary" else "master")
/-- Kind for `reconfHas`: an RLC bearer or a BH RLC channel of this part of the configuration, by its logical channel. -/
def ltmRlc (group : String) : String := "RLC entity of a logical channel of the " ++ group
def ltmForItsGroup : SiCase := fun x => (ltmTargetOf x).says ltmForGroup (reconfItem x)
def ltmStartCases : List (Act × SiCase) :=
  [(carriesOut "trigger of the reset of RETX_COUNT in the RLC entity, as 38.322", fun x => (reconfOwns x (ltmRlc "MCG") && (execOn "MCG" x || ltmScgOverNrDc x)) || (reconfOwns x (ltmRlc "SCG") && execOn "SCG" x)),
   (releasing "fields of the configuration of the bearer except srb-Identity and drb-Identity", fun x => execIs (fun b => b.has execNow && ltmOwnKey x b) x), (applying "default SRB configuration of 9.2.1, in an LTM cell switch", fun x => execIs (fun b => b.has execNow && ltmOwnKey x b && execSrb b) x),
   (applying "default L1 parameter values except those that SIB1 gives, in an LTM cell switch", siAlways), (applying "default values of 9.2.3 for T310, N310 and N311, in an LTM cell switch", ltmForItsGroup),
   (applying "default value of 9.2.3 for T311 of the MCG, in an LTM cell switch", fun x => (ltmTargetOf x).says ltmForGroup "MCG"), (applying "default MAC Cell Group configuration of 9.2.2, in an LTM cell switch", ltmForItsGroup)]
/-- In an LTM cell switch, each of these only in its case: the UE has the RLC entities of the logical channels of the configuration that it releases, which it keeps, set RETX_COUNT to its initial value; for each SRB and DRB that uses the master key in a switch on the MCG, or the secondary key in a switch on the SCG, it releases all fields of the configuration except srb-Identity and drb-Identity, and applies to an SRB the default SRB configuration of 9.2.1.
    It applies the default L1 parameter values except those that SIB1 gives; for each cell group that the message of the candidate configures, the default MAC Cell Group configuration of 9.2.2 and the default values of 9.2.3 for T310, N310 and N311; and, if this is so for the MCG, the one for T311. -/
abbrev ltmStartsAgain : Rule (RrcDeed (ltmStartCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.18.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ltmIn x = true ∧ siInCases x ltmStartCases
  demands x := x.done = siDue x ltmStartCases
  respected := upon (ltmRuns "MCG") (reconfOn (applying "default SRB configuration of 9.2.1, in an LTM cell switch") "SRB 1") [ltmTarget "2" [], execBearer "SRB 1" [(execNow, present), (execOldKey, "master")]]
  broken := upon (ltmRuns "MCG") (reconfOn (applying "default MAC Cell Group configuration of 9.2.2, in an LTM cell switch") "SCG") [ltmTarget "2" [(ltmForGroup, "MCG")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmStartsAgain.watch : Watch ltmStartsAgain where read := rrcDeeds (ltmStartCases.map (·.1))

/-- When it releases the configuration of a bearer in an LTM cell switch, that is for an SRB or DRB that uses the key of the cell group of the switch, the UE keeps its PDCP and SDAP entities with their state variables, buffers and timers. -/
abbrev ltmKeepsEntities : Rule (RrcDeed (["PDCP", "SDAP"].map fun e => releasing (e ++ " entity of the bearer, or its state variables, buffers or timers"))) where
  sources := [⟨"38.331", "5.3.5.18.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ltmIn x = true ∧ execIs (fun b => b.has execNow && ltmOwnKey x b) (x.retag []) = true
  demands x := x.done = false
  respected := upon (ltmRuns "MCG") (reconfOn (cpacLoses "SDAP") "DRB 1") [execBearer "DRB 1" [(execNow, present), (execOldKey, "master")]] (done := false)
  broken := upon (ltmRuns "MCG") (reconfOn (cpacLoses "SDAP") "DRB 1") [execBearer "DRB 1" [(execNow, present), (execOldKey, "master")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmKeepsEntities.watch : Watch ltmKeepsEntities where read := rrcDeeds (["PDCP", "SDAP"].map fun e => releasing (e ++ " entity of the bearer, or its state variables, buffers or timers"))

/-! ## The identities of the serving cell -/

/-- The name of a stored value as it was when the cell switch began: at its end the variables already have the values of the candidate. -/
def ltmBefore (value : String) : String := value ++ ", before the LTM cell switch"
def ltmServing (field : String) {l : List Act} (x : RrcDeed l) : Option String := x.value (if x.after (ltmEnds x.cause.value) then ltmBefore (ltmVar field x.cause.value) else ltmVar field x.cause.value)
/-- The security changes: the variable of the cell group has an identity, and the one of the candidate is another. -/
def ltmRekeys {l : List Act} (x : RrcDeed l) : Bool := (ltmServing ltmNoSecurity x).isSome && ltmServing ltmNoSecurity x != (ltmTargetOf x).get "ltm-NoSecurityChangeID"
/-- Without a change of security, the layer 2 is reset: neither the candidate nor the variable has a no-reset identity, or they have different ones. -/
def ltmResets {l : List Act} (x : RrcDeed l) : Bool := !ltmRekeys x && (((ltmTargetOf x).get "ltm-NoResetID").isNone && (ltmServing ltmNoReset x).isNone || (ltmTargetOf x).get "ltm-NoResetID" != ltmServing ltmNoReset x)
/-- The text compares two identities of which one only is there, and does not say what follows: a serving value, and none in the candidate. -/
def ltmKeyUnsaid {l : List Act} (x : RrcDeed l) : Bool := (ltmServing ltmNoSecurity x).isSome && !(ltmTargetOf x).has "ltm-NoSecurityChangeID"
def ltmUnsaid {l : List Act} (x : RrcDeed l) : Bool := ltmKeyUnsaid x || (!ltmRekeys x && (ltmServing ltmNoReset x).isSome && !(ltmTargetOf x).has "ltm-NoResetID")
/-- The stored value that is the first sk-Counter in the ltm-SK-Counters of the ltm-NoSecurityChangeID of the candidate. -/
def ltmFirstSk := "first sk-Counter of the ltm-NoSecurityChangeID of the LTM candidate"
def ltmTaChanges {l : List Act} (x : RrcDeed l) : Bool := (ltmTargetOf x).has "ltm-UE-MeasuredTA-ID" && (ltmTargetOf x).get "ltm-UE-MeasuredTA-ID" != ltmServing ltmServingTa x
/-- Kind for `reconfHas`: an RLC bearer of the cell group of the switch. -/
def ltmRlcBearer := "RLC bearer of the cell group of the LTM cell switch"
/-- Fact: this candidate is in the same LTM-Config as the one of the switch, and has this ltm-UE-MeasuredTA-ID, empty if it has none. -/
def ltmSibling (id ta : String) : Act := { verb := "has beside the LTM candidate of the switch the candidate", name := id, value := ta }
def ltmIsSibling : SiCase := fun x => x.known.any fun a => a.verb == (ltmSibling "" "").verb && a.name == reconfItem x
def ltmSiblingYes : SiCase := fun x => x.is (ltmSibling (reconfItem x) (((ltmTargetOf x).get "ltm-UE-MeasuredTA-ID").getD "none"))
def ltmTellsSwitch (how : String) : Act := tellsLower (how ++ " with UE-based TA measurements for the LTM-Candidate, upon the LTM cell switch")
def ltmPuts (field : String) : Act := carriesOut ("replacement of the value of " ++ field ++ " by the one of the LTM candidate of the switch")
def ltmIdentityCases : List (Act × SiCase) :=
  [(actsAs "5.3.5.5.3", fun x => ltmRekeys x && reconfOwns x ltmRlcBearer), (considering "the sk-Counter value of ltm-SK-Counters" "the selected one", fun x => ltmRekeys x && execOn "SCG" x && x.value ltmFirstSk == some (reconfItem x)),
   (discarding "sk-Counter value of ltm-SK-Counters", fun x => ltmRekeys x && execOn "SCG" x && x.value ltmFirstSk == some (reconfItem x)),
   (ltmPuts ltmNoSecurity, fun x => ltmRekeys x), (ltmPuts ltmNoReset, fun x => (ltmTargetOf x).has "ltm-NoResetID" && (ltmTargetOf x).get "ltm-NoResetID" != ltmServing ltmNoReset x), (ltmPuts ltmServingTa, fun x => ltmTaChanges x),
   (ltmTellsSwitch ltmTa, fun x => ltmTaChanges x && ltmIsSibling x && ltmSiblingYes x), (ltmTellsSwitch ltmNoTa, fun x => ltmTaChanges x && ltmIsSibling x && !ltmSiblingYes x)]
/-- In an LTM cell switch, with the variables of the cell group on which it is triggered, each of these only in its case:
    when ltm-ServingCellNoSecurityChangeID is in its variable and the ltm-NoSecurityChangeID of the candidate is another, the UE performs the RLC bearer release of 5.3.5.5.3 for each RLC bearer of this cell group, and puts the value of the candidate in the variable; on the SCG it takes the first sk-Counter in the ltm-SK-Counters of this ltm-NoSecurityChangeID as the selected one and removes it from there;
    when the ltm-NoResetID of the candidate is not the value of ltm-ServingCellNoResetID in its variable, it puts it there; when the candidate has an ltm-UE-MeasuredTA-ID that is not the value of ltm-ServingCellUE-MeasuredTA-ID, it puts it there, and tells lower layers, for each candidate of the same LTM configuration, that it is configured with UE-based TA measurements for it if the ltm-UE-MeasuredTA-ID of this one is equal to the new value, and that it is not otherwise. -/
abbrev ltmChangesIdentities : Rule (RrcDeed (ltmIdentityCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.18.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ltmIn x = true ∧ siInCases x ltmIdentityCases ∧ (ltmKeyUnsaid x = false ∨ FiveG.NrIdle.kind x.deed ∈ [ltmPuts ltmNoReset, ltmPuts ltmServingTa, ltmTellsSwitch ltmTa, ltmTellsSwitch ltmNoTa])
  demands x := x.done = siDue x ltmIdentityCases
  respected := siWithValues (upon (ltmRuns "MCG") (ltmPuts ltmNoReset) [ltmTarget "2" [("ltm-NoResetID", "5")]]) [(ltmVar ltmNoReset "MCG", "4")]
  broken := siWithValues (upon (ltmRuns "MCG") (reconfOn (actsAs "5.3.5.5.3") "4") [ltmTarget "2" [("ltm-NoSecurityChangeID", "5")], reconfHas ltmRlcBearer "4"]) [(ltmVar ltmNoSecurity "MCG", "5")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmChangesIdentities.watch : Watch ltmChangesIdentities where read := rrcDeeds (ltmIdentityCases.map (·.1))

/-! ## The message of the candidate -/

def ltmApplies := applying "RRCReconfiguration in ltm-CandidateConfig of the LTM candidate"
def ltmApplyCases : List (Act × SiCase) :=
  [(considering "ltm-ReferenceConfiguration of the cell group of the LTM cell switch" "the current configuration of the UE, for what the cell switch has released", fun x => !ltmTargetHas "ltm-ConfigComplete" x && ltmTargetHas ltmReference x),
   (actsAs "5.5.2" ltmReferenceMeas, fun x => !ltmTargetHas "ltm-ConfigComplete" x && ltmTargetHas ltmReferenceMeas x), (ltmApplies, ltmAbout), (actsAs "5.3.5.3" "ltm-CandidateConfig", ltmAbout)]
/-- In an LTM cell switch, when the candidate has no ltm-ConfigComplete, and only then, the UE takes ltm-ReferenceConfiguration of this cell group as its current configuration for what it has released, and, if this one has measConfig, performs the measurement configuration of 5.5.2 with it.
    It applies, as 5.3.5.3 says, the RRCReconfiguration in ltm-CandidateConfig of the candidate that lower layers indicate, if their indication triggers the switch, or otherwise of the candidate of the selected cell; and of no other candidate. -/
abbrev ltmAppliesCandidate : Rule (RrcDeed (ltmApplyCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.18.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ltmIn x = true ∧ siInCases x ltmApplyCases
  demands x := x.done = siDue x ltmApplyCases
  respected := upon (ltmRuns "MCG") (reconfOn ltmApplies "2") [ltmByLower, ltmTarget "2" []]
  broken := upon (ltmRuns "MCG") (actsAs "5.5.2" ltmReferenceMeas) [ltmByLower, ltmTarget "2" [("ltm-ConfigComplete", "true"), (ltmReference, present), (ltmReferenceMeas, present)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmAppliesCandidate.watch : Watch ltmAppliesCandidate where read := rrcDeeds (ltmApplyCases.map (·.1))

/-! ## The end of the procedure -/

/-- The bearer gets a new key, when the security changes. -/
def ltmKeyed {l : List Act} (x : RrcDeed l) (b : RrcMessage) : Bool := ltmRekeys x && b.has execNow && (x.cause.value == "MCG" || b.says execOldKey "secondary" || (execDrb b && b.get "keyToUse" != b.get execOldKey))
/-- The DRB keeps the master key in a switch on the SCG that changes the security. -/
def ltmKeepsMaster {l : List Act} (x : RrcDeed l) (b : RrcMessage) : Bool := ltmRekeys x && x.cause.value == "SCG" && execDrb b && b.has execNow && !ltmKeyed x b && b.says execOldKey "master"
/-- Kinds for `reconfHas`: a logical channel of the cell group of the switch that serves a DRB; one that serves an SRB; a BH logical channel. -/
def ltmDrbChannel := "logical channel, for a DRB, of the cell group of the LTM cell switch"
def ltmSrbChannel := "logical channel, for an SRB, of the cell group of the LTM cell switch"
def ltmBhChannel := "BH logical channel of the cell group of the LTM cell switch"
def ltmEndCases : List (Act × SiCase) :=
  [(actsAs "5.3.5.7" "update of the master key, after an LTM cell switch", fun x => ltmRekeys x && execOn "MCG" x), (actsAs "5.3.5.7" "update of the secondary key with the selected sk-Counter, after an LTM cell switch", fun x => ltmRekeys x && execOn "SCG" x),
   (execPdcp, fun x => execIs (ltmKeyed x) x), (execRecovers, fun x => execIs (fun b => b.has execAm && ((ltmKeepsMaster x b && (b.has execRlcAgain || b.has execRlcGone)) || (ltmResets x && execDrb b && b.has execNow && b.has execRlcAgain))) x),
   (reestablishing "RLC entity of the logical channel, as 38.322, at the end of an LTM cell switch", fun x => ltmResets x && (reconfOwns x ltmDrbChannel || reconfOwns x ltmBhChannel))] ++ execKeyCases ltmKeyed
/-- Once the message of the candidate is applied, the UE does the following, each only in its case.
    When ltm-ServingCellNoSecurityChangeID was in its variable and the ltm-NoSecurityChangeID of the candidate is another: it performs the security key update of 5.3.5.7, of the master key for a switch on the MCG, of the secondary key with the selected sk-Counter on the SCG. Every SRB and DRB in a switch on the MCG, and on the SCG those that used the secondary key and the DRBs whose keyToUse changes, get the new key: it configures the PDCP entity with ciphering, unless a DRB has cipheringDisabled, and with integrity protection, for a DRB only with integrityProtection, by the key that keyToUse names, tells lower layers of drb-ContinueROHC, drb-ContinueEHC-DL, drb-ContinueEHC-UL and drb-ContinueUDC of a DRB where pdcp-Config has them, and re-establishes the PDCP entity. For an AM DRB that keeps the master key in a switch on the SCG, it triggers data recovery in PDCP if one of its RLC entities is re-established or released.
    Otherwise, when neither the candidate nor the variable has a no-reset identity, or when ltm-NoResetID is not equal to ltm-ServingCellNoResetID: it re-establishes the RLC entity of each logical channel of this cell group that serves a DRB, and of each BH logical channel, and triggers data recovery in PDCP for each AM DRB with an RLC entity so re-established. -/
abbrev ltmEndsSwitch : Rule (RrcDeed (ltmEndCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.18.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ltmAfter x = true ∧ ltmUnsaid x = false ∧ siInCases x ltmEndCases
  demands x := x.done = siDue x ltmEndCases
  respected := siWithValues (upon (ltmEnds "MCG") (reconfOn (reconfCiphers reconfFromMaster) "SRB 1") [ltmTarget "2" [("ltm-NoSecurityChangeID", "5")], execBearer "SRB 1" [(execNow, present), (execOldKey, "master"), ("keyToUse", "master")]]) [(ltmBefore (ltmVar ltmNoSecurity "MCG"), "4")]
  broken := siWithValues (upon (ltmEnds "MCG") (reconfOn (reestablishing "RLC entity of the logical channel, as 38.322, at the end of an LTM cell switch") "4") [ltmTarget "2" [("ltm-NoResetID", "5")], reconfHas ltmDrbChannel "4"]) [(ltmBefore (ltmVar ltmNoReset "MCG"), "5")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmEndsSwitch.watch : Watch ltmEndsSwitch where read := rrcDeeds (ltmEndCases.map (·.1))

/-- Kind for `reconfHas`: a logical channel of the cell group of the switch before it; what it was, and what the new configuration has of it, as for a bearer. -/
def ltmReleasesBearer := releasing "radio bearer, at the end of an LTM cell switch"
def ltmReleasesChannel := releasing "logical channel, at the end of an LTM cell switch"
def ltmChannel (id : String) (fields : List (String × String)) : Act := { verb := "has at the execution the logical channel of the cell group of the switch", about := pack ({ name := id, fields := fields } : RrcMessage) }
def ltmChannels {l : List Act} (x : RrcDeed l) : List RrcMessage := (x.known.filter fun a => a.verb == (ltmChannel "" []).verb).map fun a => unpack a.about
/-- It is in no configuration that the UE now has: not in the one of the candidate, nor, without ltm-ConfigComplete, in the reference configuration. -/
def ltmGone {l : List Act} (x : RrcDeed l) (b : RrcMessage) : Bool := !b.has execNext && ((ltmTargetOf x).has "ltm-ConfigComplete" || !b.has execReference)
/-- At the end of an LTM cell switch the UE releases the radio bearers that it had before with the key of the cell group of the switch, the master key for the MCG and the secondary key for the SCG, and the logical channels of this cell group that it had before, when they are not in the configuration of the candidate, nor, if this one has no ltm-ConfigComplete, in the reference configuration. It releases no others. -/
abbrev ltmReleasesOthers : Rule (RrcDeed [ltmReleasesBearer, ltmReleasesChannel]) where
  sources := [⟨"38.331", "5.3.5.18.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ltmAfter x ∧ (if FiveG.NrIdle.kind x.deed = ltmReleasesBearer then execIs (·.has execNow) (x.retag []) = true else ((ltmChannels x).any fun c => c.name == reconfItem x) = true)
  demands x := x.done = if FiveG.NrIdle.kind x.deed == ltmReleasesBearer then execIs (fun b => b.has execNow && ltmOwnKey x b && ltmGone x b) (x.retag []) else (ltmChannels x).any fun c => c.name == reconfItem x && ltmGone x c
  respected := upon (ltmEnds "MCG") (reconfOn ltmReleasesBearer "DRB 2") [ltmTarget "2" [("ltm-ConfigComplete", "true")], execBearer "DRB 2" [(execNow, present), (execOldKey, "master"), (execReference, present)]]
  broken := upon (ltmEnds "MCG") (reconfOn ltmReleasesBearer "DRB 2") [ltmTarget "2" [], execBearer "DRB 2" [(execNow, present), (execOldKey, "secondary")]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmReleasesOthers.watch : Watch ltmReleasesOthers where read := rrcDeeds [ltmReleasesBearer, ltmReleasesChannel]

/-! ## The subjects -/

/-- A UE switches its MCG to one of two candidates that its conditions have triggered; another switches its SCG with a new key. -/
def ltmSwitchScenario : List Event := siCourse
  [reconfTurn (ltmRuns "MCG") [ltmByL3, reconfHas ltmTriggered "2", reconfHas ltmTriggered "3", ltmTarget "2" [(ltmForGroup, "MCG"), ("ltm-NoResetID", "5"), ("ltm-UE-MeasuredTA-ID", "1"), (ltmReference, present)], ltmSibling "2" "1", ltmSibling "3" "2", reconfHas (ltmHeld "MCG") "measConfig", reconfHas (ltmHeld "MCG") "ltm-Config", execBearer "SRB 1" [(execNow, present), (execOldKey, "master")], reconfHas (ltmRlc "MCG") "1"]
     [ltmStartCases, ltmIdentityCases, ltmApplyCases] ["1", "2", "3", "MCG", "SCG", "SRB 1"] [(ltmVar ltmNoReset "MCG", "4")] [reconfOn ltmSelects "2"] ++
     [(.omission, reconfOn ltmSelects "3"), (.deed, reconfOn (tellsLower "fulfilment of an event based on L3 measurements for an LTM cell switch, with the selected target configuration ID") "2"), (.deed, ltmDrops "MCG" "measConfig"), (.omission, ltmDrops "MCG" "ltm-Config"), (.omission, reconfOn (cpacLoses "PDCP") "SRB 1")],
   reconfTurn (ltmRuns "SCG") [ltmByLower, ltmTarget "2" [(ltmForGroup, "SCG"), (ltmOverNrDc, present), ("ltm-ConfigComplete", "true"), ("ltm-NoSecurityChangeID", "2")], reconfHas ltmRlcBearer "4"] [ltmIdentityCases, ltmApplyCases] ["2", "4", "12"] [(ltmVar ltmNoSecurity "SCG", "1"), (ltmFirstSk, "12")]]
def ltmSwitchSubject : Subject where
  title := "Execution of an LTM cell switch"
  members := [⟨ltmSelectsOne.watch⟩, ⟨ltmTellsFulfilment.watch⟩, ⟨ltmReleasesHeld.watch⟩, ⟨ltmStartsAgain.watch⟩, ⟨ltmKeepsEntities.watch⟩, ⟨ltmChangesIdentities.watch⟩, ⟨ltmAppliesCandidate.watch⟩]
  scenario := ltmSwitchScenario
  together := Or.inr (by decide +kernel)

/-- The UEs deal with their bearers: one with a new master key, one in its SCG with a new secondary key, one without a new key and with a reset. -/
def ltmEndScenario : List Event := siCourse
  [reconfTurn (ltmEnds "MCG") [ltmTarget "2" [("ltm-NoSecurityChangeID", "5"), ("ltm-ConfigComplete", "true")], execBearer "SRB 1" [(execNow, present), (execNext, present), (execOldKey, "master"), ("keyToUse", "master")], execBearer "DRB 2" [(execNow, present), (execOldKey, "master"), ("keyToUse", "master")], ltmChannel "4" [(execNext, present)]] [ltmEndCases] ["SRB 1", "DRB 2"] [(ltmBefore (ltmVar ltmNoSecurity "MCG"), "4")] ++
     [(.deed, reconfOn ltmReleasesBearer "DRB 2"), (.omission, reconfOn ltmReleasesBearer "SRB 1"), (.omission, reconfOn ltmReleasesChannel "4")],
   reconfTurn (ltmEnds "SCG") [ltmTarget "2" [("ltm-NoSecurityChangeID", "5")], execBearer "DRB 1" [(execNow, present), (execOldKey, "master"), ("keyToUse", "master"), (execAm, present), (execRlcGone, present)]] [ltmEndCases] ["DRB 1"] [(ltmBefore (ltmVar ltmNoSecurity "SCG"), "4")],
   reconfTurn (ltmEnds "MCG") [ltmTarget "2" [], reconfHas ltmDrbChannel "4", reconfHas ltmSrbChannel "1", execBearer "DRB 1" [(execNow, present), (execOldKey, "master"), ("keyToUse", "master"), (execAm, present), (execRlcAgain, present)]] [ltmEndCases] ["DRB 1", "1", "4"]]
def ltmEndSubject : Subject where
  title := "The end of an LTM cell switch"
  members := [⟨ltmEndsSwitch.watch⟩, ⟨ltmReleasesOthers.watch⟩]
  scenario := ltmEndScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
