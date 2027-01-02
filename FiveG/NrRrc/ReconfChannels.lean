import FiveG.NrRrc.ReconfCellGroup

/-! The channels, the MAC entity, the SpCell, the SCells and NCR-Fwd in a CellGroupConfig (38.331 5.3.5.5.3 to 5.3.5.5.14).

A field of one channel, SCell or TAG has its identity as value, as `ReconfWords.lean` says; the radio bearer that an RLC bearer serves is `servedRadioBearer of 4`, with the value "SRB 1" or "DRB 3". What the UE has before the message is said with `reconfHas`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops)

/-- The cell group that the message configures has this thing already; with fullConfig nothing counts. -/
def reconfHasHere (kind : String → String) : SiCase := fun x => !reconfFull x && reconfOwns x (kind (reconfGroup x.message))
def reconfListed (field : String) : SiCase := fun x => x.message.says field (reconfItem x)

/-! ## RLC bearers, BH RLC channels and Uu Relay RLC channels -/

/-- The three kinds of channel: the name, the clause that releases it, the lists to release, the list to add or modify, the kind for `reconfHas`. -/
def reconfChannelKinds : List (String × String × List String × String × (String → String)) :=
  [("RLC bearer", "5.3.5.5.3", ["rlc-BearerToReleaseList", "rlc-BearerToReleaseListExt"], "rlc-BearerToAddModList", reconfRlcBearer), ("BH RLC channel", "5.3.5.5.10", ["bh-RLC-ChannelToReleaseList"], "bh-RLC-ChannelToAddModList", reconfBhChannel),
   ("Uu Relay RLC channel", "5.3.5.5.12", ["uu-RelayRLC-ChannelToReleaseList"], "uu-RelayRLC-ChannelToAddModList", reconfUuChannel)]
def reconfDropsRlc (channel : String) : Act := releasing ("RLC entities, as 38.322 5.1.3 says, of the " ++ channel)
def reconfDropsChannel (channel : String) : Act := releasing ("logical channel of the " ++ channel)
/-- The channel is to be released: a list has it and the cell group has it, or the release of the SCG or an LTM cell switch has led to its clause. -/
def reconfChannelGoes (clause : String) (lists : List String) (kind : String → String) : SiCase := fun x =>
  (reconfGroupHeeds x && lists.any (fun f => reconfListed f x) && reconfOwns x (kind (reconfGroup x.message))) || x.didEarlier (reconfOn (actsAs clause) (reconfItem x))
def reconfChannelGoCases : List (Act × SiCase) :=
  reconfChannelKinds.flatMap fun (n, clause, lists, _, kind) => [(reconfDropsRlc n, reconfChannelGoes clause lists kind), (reconfDropsChannel n, reconfChannelGoes clause lists kind)]
/-- For each RLC bearer in rlc-BearerToReleaseList or rlc-BearerToReleaseListExt that this cell group has, and for each one that the release of the SCG or an LTM cell switch releases, the UE releases the RLC entities, as 38.322 says, and the logical channel. An IAB-node does the same for each BH RLC channel in bh-RLC-ChannelToReleaseList that this cell group has or that the release of the SCG releases, and an L2 U2N Relay UE in single hop, an L2 Last U2N Relay UE or an N3C relay UE for each Uu Relay RLC channel in uu-RelayRLC-ChannelToReleaseList that this cell group has. A message without fullConfig makes it release no other. -/
abbrev reconfReleasesChannels : Rule (RrcDeed (reconfChannelGoCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.5.3"⟩, ⟨"38.331", "5.3.5.5.10"⟩, ⟨"38.331", "5.3.5.5.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (reconfChannelGoCases.any (fun c => FiveG.NrIdle.kind x.deed == c.1 && c.2 (x.retag [])) = true ∨ (reconfGroupHeeds x = true ∧ reconfFull x = false)) ∧ siInCases x reconfChannelGoCases
  demands x := x.done = siDue x reconfChannelGoCases
  respected := reconfAt [("masterCellGroup", present), ("rlc-BearerToReleaseList", "4")] (reconfOn (reconfDropsRlc "RLC bearer") "4") [reconfHas (reconfRlcBearer "MCG") "4"]
  broken := reconfAt [("masterCellGroup", present), ("rlc-BearerToReleaseList", "4")] (reconfOn (reconfDropsChannel "RLC bearer") "5") [reconfHas (reconfRlcBearer "MCG") "5"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfReleasesChannels.watch : Watch reconfReleasesChannels where read := rrcDeeds (reconfChannelGoCases.map (·.1))

/-- Kinds for `reconfHas`: the RLC bearer serves a DAPS bearer; it serves an SRB. -/
def reconfOfDaps := "RLC bearer that serves a DAPS bearer"
def reconfOfSrb := "RLC bearer that serves an SRB"
/-- The RLC bearer stays as it is for the source, and the UE changes the one of the target. -/
def reconfForTarget (n : String) : SiCase := fun x => n == "RLC bearer" && (reconfOwns x reconfOfDaps || x.message.says "daps-Config" (x.message.get (resumeEntryOf "servedRadioBearer" (reconfItem x)) |>.getD "-") || (reconfDaps x && reconfOwns x reconfOfSrb))
def reconfNewOfSrb : SiCase := fun x => (x.message.get (resumeEntryOf "servedRadioBearer" (reconfItem x))).any fun b => b.startsWith "SRB"
def reconfChannelAddCases : List (Act × SiCase) :=
  reconfChannelKinds.flatMap fun (n, _, _, list, kind) =>
    let old : SiCase := fun x => reconfListed list x && reconfHasHere kind x
    let new : SiCase := fun x => reconfListed list x && !reconfHasHere kind x
    let byDefault (f : String) : SiCase := fun x => n == "RLC bearer" && reconfNewOfSrb x && !reconfListed f x
    [(carriesOut ("reconfiguration by rlc-Config of the RLC entities, for the target cell group, of the " ++ n), fun x => old x && reconfForTarget n x && reconfListed "rlc-Config" x),
     (carriesOut ("reconfiguration by mac-LogicalChannelConfig of the logical channel, for the target cell group, of the " ++ n), fun x => old x && reconfForTarget n x && reconfListed "mac-LogicalChannelConfig" x),
     (reestablishing ("RLC entity of the " ++ n), fun x => old x && !reconfForTarget n x && reconfListed "reestablishRLC" x),
     (carriesOut ("reconfiguration by rlc-Config of the RLC entities of the " ++ n), fun x => old x && !reconfForTarget n x && reconfListed "rlc-Config" x),
     (carriesOut ("reconfiguration by mac-LogicalChannelConfig of the logical channel of the " ++ n), fun x => old x && !reconfForTarget n x && reconfListed "mac-LogicalChannelConfig" x),
     (establishing ("RLC entity, by the default configuration of 9.2 for the SRB, of the " ++ n), fun x => new x && byDefault "rlc-Config" x), (establishing ("RLC entity, by rlc-Config, of the " ++ n), fun x => new x && !byDefault "rlc-Config" x),
     (establishing ("logical channel in MAC, by the default configuration of 9.2 for the SRB, of the " ++ n), fun x => new x && byDefault "mac-LogicalChannelConfig" x), (establishing ("logical channel in MAC, by mac-LogicalChannelConfig, of the " ++ n), fun x => new x && !byDefault "mac-LogicalChannelConfig" x),
     (carriesOut ("association of the logical channel with the PDCP entity of the radio bearer served, for the " ++ n), fun x => n == "RLC bearer" && (new x || (old x && !reconfForTarget n x && reconfListed "servedMBS-RadioBearer" x)))]

/-- For each RLC bearer in rlc-BearerToAddModList the UE does one of these, for each BH RLC channel in bh-RLC-ChannelToAddModList an IAB-node does, and for each Uu Relay RLC channel in uu-RelayRLC-ChannelToAddModList an L2 U2N Relay UE in single hop, an L2 Last U2N Relay UE or an N3C relay UE; and nothing of it for another one.
    One that the cell group has: it re-establishes the RLC entity if reestablishRLC is there, reconfigures the RLC entities by rlc-Config and the logical channel by mac-LogicalChannelConfig, where these are there, and for an RLC bearer with servedMBS-RadioBearer associates the logical channel with that PDCP entity. If instead the RLC bearer serves a DAPS bearer, or an SRB while a DAPS bearer is configured, it only makes the two reconfigurations, for the target cell group.
    One that the cell group does not have, as with fullConfig: it establishes an RLC entity by rlc-Config and a logical channel in MAC by mac-LogicalChannelConfig; for an RLC bearer that serves an SRB, each of these follows the default configuration of 9.2 when its field is not there; and it associates the logical channel of an RLC bearer with the PDCP entity of the radio bearer that it serves.
    With a DAPS bearer configured, the re-establishment for another bearer may wait for the Random Access to the target: the rule does not ask for it at once. -/
abbrev reconfAddsChannels : Rule (RrcDeed (reconfChannelAddCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.5.4"⟩, ⟨"38.331", "5.3.5.5.11"⟩, ⟨"38.331", "5.3.5.5.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfGroupHeeds x ∧ (x.done = true ∨ reconfDaps x = false ∨ x.deed.verb ≠ "re-establishes") ∧ siInCases x reconfChannelAddCases
  demands x := x.done = siDue x reconfChannelAddCases
  respected := reconfAt [("masterCellGroup", present), ("rlc-BearerToAddModList", "1"), ("servedRadioBearer of 1", "SRB 1")] (reconfOn (establishing "RLC entity, by the default configuration of 9.2 for the SRB, of the RLC bearer") "1")
  broken := reconfAt [("masterCellGroup", present), ("rlc-BearerToAddModList", "4"), ("reestablishRLC", "4")] (reconfOn (reestablishing "RLC entity of the RLC bearer") "4") [reconfHas (reconfRlcBearer "MCG") "4"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfAddsChannels.watch : Watch reconfAddsChannels where read := rrcDeeds (reconfChannelAddCases.map (·.1))

/-! ## The MAC entity -/

def reconfTag (group : String) : String := "TAG of the " ++ group
def reconfMacCases : List (Act × SiCase) :=
  let here := siField "mac-CellGroupConfig"
  [(establishing "SCG MAC entity", fun x => here x && reconfGroup x.message == "SCG" && x.isNot reconfScgMac),
   (carriesOut "reconfiguration of the MAC main configuration, but the TAG lists, for the target cell group", fun x => here x && reconfDaps x), (carriesOut "reconfiguration of the MAC main configuration, but the TAG lists, of the cell group", fun x => here x && !reconfDaps x),
   (releasing "TAG", fun x => here x && reconfListed "tag-ToReleaseList" x && reconfHasHere reconfTag x), (establishing "TAG with its timeAlignmentTimer", fun x => here x && reconfListed "tag-ToAddModList" x && !reconfHasHere reconfTag x),
   (carriesOut "reconfiguration of the TAG with its timeAlignmentTimer", fun x => here x && reconfListed "tag-ToAddModList" x && reconfHasHere reconfTag x)]
/-- With mac-CellGroupConfig, the UE creates an SCG MAC entity if the message is for the SCG and it has none; reconfigures the MAC main configuration of the cell group, or, if a DAPS bearer is configured, the one for the target cell group, without the lists of TAGs; releases each TAG of tag-ToReleaseList that it has; and for each TAG of tag-ToAddModList, adds it with the timeAlignmentTimer received if it does not have it, or reconfigures it with that timer if it does. It does this for no other TAG, and nothing of it without mac-CellGroupConfig. What fullConfig releases besides is left to 5.3.5.11. -/
abbrev reconfSetsMac : Rule (RrcDeed (reconfMacCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.5.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfGroupHeeds x ∧ (reconfFull x = false ∨ siDue x reconfMacCases = true) ∧ siInCases x reconfMacCases
  demands x := x.done = siDue x reconfMacCases
  respected := reconfAt [("masterCellGroup", present), ("mac-CellGroupConfig", present), ("tag-ToAddModList", "1")] (reconfOn (establishing "TAG with its timeAlignmentTimer") "1")
  broken := reconfAt [("masterCellGroup", present), ("mac-CellGroupConfig", present), ("tag-ToReleaseList", "1")] (reconfOn (establishing "TAG with its timeAlignmentTimer") "1")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfSetsMac.watch : Watch reconfSetsMac where read := rrcDeeds (reconfMacCases.map (·.1))

/-! ## Radio link failure timers, and the SpCell -/

def reconfRlf := "rlf-TimersAndConstants"
def reconfRlfKnown : SiCase := fun x => !reconfFull x && x.is (configuredWith reconfRlf (reconfGroup x.message))
/-- An L2 U2N Remote UE without MP only uses T311. -/
def reconfOnlyT311 : SiCase := fun x => x.is remoteUe && x.isNot mpConfigured
/-- The values of SIB1 serve: the message releases the field, or neither the message nor the configuration has it. -/
def reconfRlfFromSib1 : SiCase := fun x => x.message.says reconfRlf releaseValue || (!x.message.has reconfRlf && !reconfRlfKnown x)
def reconfRlfSetup : SiCase := fun x => x.message.has reconfRlf && !x.message.says reconfRlf releaseValue
def reconfResetsCounters := carriesOut "reset of the counters N310 and N311"
/-- Fact: the spCellConfigDedicated received reconfigures a reference signal used for radio link monitoring. -/
def reconfNewRlmSignals := fact "with a reference signal for radio link monitoring reconfigured by the spCellConfigDedicated received"
def reconfDedicated : SiCase := fun x => !reconfOnlyT311 x && x.message.has "spCellConfigDedicated"
def reconfResetsRlm : SiCase := fun x => (!reconfOnlyT311 x && reconfRlfSetup x && !reconfDaps x) || (reconfDedicated x && x.is reconfNewRlmSignals)
def reconfSpCellParts : List (Act × SiCase) :=
  [(applying "T311 as in rlf-TimersAndConstants", fun x => reconfOnlyT311 x && reconfRlfSetup x), (applying "T311 as in ue-TimersAndConstants of SIB1", fun x => reconfOnlyT311 x && reconfRlfFromSib1 x),
   (applying "T301, T310, T311, N310 and N311, for the target cell group, as in ue-TimersAndConstants of SIB1", fun x => !reconfOnlyT311 x && reconfRlfFromSib1 x && reconfDaps x), (applying "T301, T310, T311, N310 and N311 as in ue-TimersAndConstants of SIB1", fun x => !reconfOnlyT311 x && reconfRlfFromSib1 x && !reconfDaps x),
   (applying "timers and constants, for the target cell group, of rlf-TimersAndConstants", fun x => !reconfOnlyT311 x && reconfRlfSetup x && reconfDaps x), (applying "timers and constants of rlf-TimersAndConstants", fun x => !reconfOnlyT311 x && reconfRlfSetup x && !reconfDaps x),
   (stops t310, fun x => reconfResetsRlm x && reconfSyncTimer t310 x), (stops t312, fun x => reconfResetsRlm x && reconfSyncTimer t312 x), (reconfResetsCounters, reconfResetsRlm), (applying "spCellConfigDedicated", reconfDedicated),
   (considering "the active uplink bandwidth part" "the one of firstActiveUplinkBWP-Id", fun x => reconfDedicated x && x.message.has "firstActiveUplinkBWP-Id"),
   (considering "the bandwidth part for radio link monitoring, beam failure detection and measurements" "the one of firstActiveDownlinkBWP-Id", fun x => reconfDedicated x && x.message.has "firstActiveDownlinkBWP-Id" && x.is reconfScgStateOutside),
   (considering "the active downlink bandwidth part" "the one of firstActiveDownlinkBWP-Id", fun x => reconfDedicated x && x.message.has "firstActiveDownlinkBWP-Id" && x.isNot reconfScgStateOutside)]
def reconfSpCellCases : List (Act × SiCase) := reconfSpCellParts.map fun (d, c) => (d, fun x => x.message.has "spCellConfig" && c x)
/-- With spCellConfig, and not without it, the UE sets the timers and constants for radio link failure and configures the SpCell.
    An L2 U2N Remote UE without MP uses for T311 the value of rlf-TimersAndConstants when this is set to setup; when it is set to release, or is in neither the message nor the configuration of the cell group, the value of SIB1. Any other UE configures the timers and constants of that field when it is set to setup, and then, unless a DAPS bearer is configured, stops T310 and T312 of the cell group, if they run, and resets N310 and N311; in the same two other cases it uses T301, T310, T311, N310 and N311 of SIB1. With a DAPS bearer, these values are for the target cell group.
    With spCellConfigDedicated it configures the SpCell by it, takes the bandwidth part of firstActiveUplinkBWP-Id, if it is there, as the active one of the uplink, and that of firstActiveDownlinkBWP-Id, if it is there, as the active one of the downlink, or, when the message is in another that says the SCG to be deactivated, as the one for radio link monitoring, beam failure detection and measurements. When it reconfigures a reference signal for radio link monitoring, the UE stops T310 and T312 of this SpCell, if they run, and resets N310 and N311. The text leaves open whether an L2 U2N Remote UE without MP uses spCellConfigDedicated: so does the rule. -/
abbrev reconfSetsSpCell : Rule (RrcDeed (reconfSpCellCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.5.6"⟩, ⟨"38.331", "5.3.5.5.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfGroupHeeds x ∧ (reconfOnlyT311 (x.retag []) = false ∨ x.message.has "spCellConfigDedicated" = false) ∧ reconfJudged x reconfSpCellCases [stops t310, stops t312]
  demands x := x.done = siDue x reconfSpCellCases
  respected := reconfAt [("masterCellGroup", present), ("spCellConfig", present), (reconfRlf, setupValue)] reconfResetsCounters
  broken := reconfAt [("masterCellGroup", present), ("spCellConfig", present), (reconfRlf, setupValue)] (stops t310) [timerRuns t310] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfSetsSpCell.watch : Watch reconfSetsSpCell where read := rrcDeeds (reconfSpCellCases.map (·.1))

/-- The UE ends the radio link monitoring of the SCG, as 5.3.5.13b says: the SCG is deactivated, and bfd-and-RLM is not configured to true after the message. -/
def reconfScgUnwatched : SiCase := fun x => reconfScgOff x && !(if x.message.has "bfd-and-RLM" then x.message.says "bfd-and-RLM" "true" else x.is reconfBfdAndRlm)
/-- What makes the UE stop the timer of the deed, T310 or T312 of a cell group, on a message. For the cell group that the message configures: a reconfiguration with sync, which with a DAPS bearer stops T312 only; rlf-TimersAndConstants set to setup without a DAPS bearer, for a UE that uses these timers; a new reference signal for radio link monitoring. For the SCG: its release, and its deactivation without bfd-and-RLM. -/
def reconfRlfTimerStops : SiCase := fun x =>
  (reconfTimerGroup x == reconfGroup x.message && ((x.message.has generalWithSync && (x.isDeed (stops t312) || !reconfDaps x)) || (reconfRlfSetup x && !reconfOnlyT311 x && !reconfDaps x) || x.is reconfNewRlmSignals)) ||
  (reconfTimerGroup x == "SCG" && (reconfScgGoes x || reconfScgUnwatched x))
/-- RRCReconfiguration makes the UE stop T310 of a cell group only in these cases: for the cell group that it configures, a reconfiguration with sync or rlf-TimersAndConstants set to setup, both only without a DAPS bearer, and a new reference signal for radio link monitoring in spCellConfigDedicated; for the SCG, its release, and its deactivation while bfd-and-RLM is not configured to true. What fullConfig releases is left to 5.3.5.11. -/
abbrev reconfStopsT310OnlyThen : Rule (RrcDeed [stops t310]) where
  sources := [⟨"38.331", "5.3.5.5.2"⟩, ⟨"38.331", "5.3.5.5.6"⟩, ⟨"38.331", "5.3.5.5.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ reconfFull x = false ∧ reconfRlfTimerStops (x.retag []) = false
  demands x := x.done = false
  respected := reconfAt [("masterCellGroup", present), ("sCellToAddModList", "1")] (stops t310) [timerRuns t310] (done := false)
  broken := reconfAt [("masterCellGroup", present), ("sCellToAddModList", "1")] (stops t310) [timerRuns t310]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfStopsT310OnlyThen.watch : Watch reconfStopsT310OnlyThen where read := rrcDeeds [stops t310]

/-- Permissions of a serving cell or cell group, each with the field that gives it. -/
def reconfEvaluation (field cell : String) : Act := reconfOn (carriesOut ("evaluation allowed by " ++ field)) cell
def reconfEvaluations : List String := ["lowMobilityEvaluationConnected", "goodServingCellEvaluationRLM", "goodServingCellEvaluationBFD"]
def reconfEvaluationDeeds : List Act := reconfEvaluations.map fun f => carriesOut ("evaluation allowed by " ++ f)
/-- The configuration of this cell group or serving cell has the field that allows the evaluation. -/
def reconfMayEvaluate {l : List Act} (x : RrcDeed l) : Bool := reconfEvaluations.any fun f => FiveG.NrIdle.kind x.deed == carriesOut ("evaluation allowed by " ++ f) && x.is (configuredWith f (reconfItem x))
/-- A UE may evaluate the low mobility criterion of 5.7.13.1 for a cell group whose SpCellConfig has lowMobilityEvaluationConnected, and the good serving cell quality criterion of 5.7.13.2 for a SpCell whose SpCellConfig has goodServingCellEvaluationRLM, and for a serving cell whose SpCellConfig or SCellConfig has goodServingCellEvaluationBFD. -/
abbrev reconfMayRelaxMonitoring : Rule (RrcDeed reconfEvaluationDeeds) where
  sources := [⟨"38.331", "5.3.5.5.7"⟩, ⟨"38.331", "5.3.5.5.9"⟩]
  strength := .may
  actors := ["UE"]
  applies x := reconfMayEvaluate x
  demands x := x.done = true
  respected := upon (meetsInRrc "measurement occasion") (reconfEvaluation "goodServingCellEvaluationBFD" "SCell 1") [configuredWith "goodServingCellEvaluationBFD" "SCell 1"]
  broken := upon (meetsInRrc "measurement occasion") (reconfEvaluation "goodServingCellEvaluationBFD" "SCell 1") [configuredWith "goodServingCellEvaluationBFD" "SCell 1"] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfMayRelaxMonitoring.watch : Watch reconfMayRelaxMonitoring where read := rrcDeeds reconfEvaluationDeeds

/-- A UE does not evaluate one of these criteria for a cell group or serving cell whose configuration lacks the field that allows it. -/
abbrev reconfRelaxesNoOther : Rule (RrcDeed reconfEvaluationDeeds) where
  sources := [⟨"38.331", "5.3.5.5.7"⟩, ⟨"38.331", "5.3.5.5.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.deed.verb = "carries out" ∧ reconfMayEvaluate x = false
  demands x := x.done = false
  respected := upon (meetsInRrc "measurement occasion") (reconfEvaluation "lowMobilityEvaluationConnected" "MCG") [] (done := false)
  broken := upon (meetsInRrc "measurement occasion") (reconfEvaluation "goodServingCellEvaluationRLM" "MCG") [configuredWith "goodServingCellEvaluationBFD" "MCG"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfRelaxesNoOther.watch : Watch reconfRelaxesNoOther where read := rrcDeeds reconfEvaluationDeeds

theorem reconfMayRelaxMonitoring_apart_reconfRelaxesNoOther : Apart reconfMayRelaxMonitoring reconfRelaxesNoOther := ⟨fun _ h k => Bool.noConfusion (h.symm.trans k.2)⟩

/-! ## SCells -/

def reconfSetsActive := asksLower "consider the SCell to be in activated state"
def reconfSetsInactive := asksLower "consider the SCell to be in deactivated state"
/-- Kind for `reconfHas`: this SCell is in cellsTriggeredList, in VarMeasReportList, of a measId for whose measurement SCells are not applicable. -/
def reconfTriggered := "SCell in cellsTriggeredList of a measurement that SCells are not applicable for"
/-- The messages on which an SCell that stays takes a state again: one with reconfigurationWithSync, RRCResume, or one in an RRCReconfiguration or RRCConnectionReconfiguration that activates a deactivated SCG. -/
def reconfStateAgain : SiCase := fun x => x.message.has generalWithSync || x.got rrcResume || (reconfWayIn [reconfScgOnSrb1, reconfScgInTransfer, reconfEutraSrb1, reconfEutraMobility, reconfEutraInTransfer] x && x.is reconfScgDeactivated && !reconfScgOff x)
def reconfSCellCases : List (Act × SiCase) :=
  let listed := reconfListed "sCellToAddModList"
  let old := reconfHasHere reconfSCell
  [(releasing "SCell", fun x => reconfListed "sCellToReleaseList" x && old x), (establishing "SCell, by sCellConfigCommon and sCellConfigDedicated", fun x => listed x && !old x), (carriesOut "modification of the SCell by sCellConfigDedicated", fun x => listed x && old x && reconfListed "sCellConfigDedicated" x),
   (reconfSetsActive, fun x => listed x && (!old x || reconfStateAgain x) && reconfListed "sCellState" x), (reconfSetsInactive, fun x => listed x && (!old x || reconfStateAgain x) && !reconfListed "sCellState" x),
   (discarding "SCell in cellsTriggeredList of each measurement that SCells are not applicable for", fun x => listed x && !old x && reconfOwns x reconfTriggered)]
/-- The UE releases each SCell of sCellToReleaseList that it has. It adds each SCell of sCellToAddModList that it does not have, by sCellConfigCommon and sCellConfigDedicated, and removes it from the cellsTriggeredList of each measId for whose measurement SCells are not applicable; it modifies by sCellConfigDedicated each one that it has. It configures lower layers to take the SCell as activated if sCellState is there, else as deactivated: for each SCell that it adds, and for each one that it has only on a message with reconfigurationWithSync, on RRCResume, or on a message in an RRCReconfiguration or RRCConnectionReconfiguration that activates a deactivated SCG. It does nothing of this for another SCell. With fullConfig it has no SCell any more: each one listed is added. The rule leaves open the state of an SCell that stays when RRCResume or RRCConnectionResume brings a message without sync that activates the SCG: the list of the text does not have this case. -/
abbrev reconfSetsSCells : Rule (RrcDeed (reconfSCellCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.5.8"⟩, ⟨"38.331", "5.3.5.5.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfGroupHeeds x ∧ (reconfFull x = false ∨ siDue x reconfSCellCases = true) ∧ (x.deed.verb ≠ reconfSetsActive.verb ∨ ([reconfScgInResume, reconfEutraResume].contains (reconfWay x) && x.is reconfScgDeactivated && !x.message.has generalWithSync) = false) ∧ siInCases x reconfSCellCases
  demands x := x.done = siDue x reconfSCellCases
  respected := reconfAt [("masterCellGroup", present), ("sCellToAddModList", "2")] (reconfOn reconfSetsInactive "2")
  broken := reconfAt [("masterCellGroup", present), ("sCellToAddModList", "2")] (reconfOn reconfSetsInactive "2") [reconfHas (reconfSCell "MCG") "2"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfSetsSCells.watch : Watch reconfSetsSCells where read := rrcDeeds (reconfSCellCases.map (·.1))

def reconfCsiLogList := "csi-LoggedMeasurementConfigToAddModList"
/-- When csi-MeasConfig in the spCellConfigDedicated of the SpCell, or in the sCellConfigDedicated of an SCell that is added or modified, has csi-LoggedMeasurementConfigToAddModList, the UE logs measurements for network-side data collection as 5.5c says; not on a configuration without that list. -/
abbrev reconfLogsCsi : Rule (RrcDeed [actsAs "5.5c"]) where
  sources := [⟨"38.331", "5.3.5.5.7"⟩, ⟨"38.331", "5.3.5.5.9"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfGroupHeeds x ∧ (x.message.has reconfCsiLogList = false ∨ reconfDedicated (x.retag []) = true ∨ (x.message.has "sCellToAddModList" ∧ x.message.has "sCellConfigDedicated"))
  demands x := x.done = x.message.has reconfCsiLogList
  respected := reconfAt [("masterCellGroup", present), ("spCellConfig", present), ("spCellConfigDedicated", present), (reconfCsiLogList, "1")] (actsAs "5.5c")
  broken := reconfAt [("masterCellGroup", present), ("spCellConfig", present), ("spCellConfigDedicated", present)] (actsAs "5.5c")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfLogsCsi.watch : Watch reconfLogsCsi where read := rrcDeeds [actsAs "5.5c"]

/-! ## NCR-Fwd -/

def reconfForwards := tellsFwd "forward in accordance with the configured periodic forwarding resource sets"
def reconfFwdCases : List (Act × SiCase) :=
  [(reconfForwards, fun x => x.message.says "ncr-FwdConfig" setupValue && (x.message.has "periodicFwdRsrcSetToAddModList")), (releasing "ncr-FwdConfig", fun x => x.message.says "ncr-FwdConfig" releaseValue), (ceaseForwarding, fun x => x.message.says "ncr-FwdConfig" releaseValue)]
/-- When ncr-FwdConfig is set to setup and has a periodic forwarding resource configuration, an NCR-MT tells NCR-Fwd to forward in accordance with the periodic resource sets configured; when it is set to release, it releases ncr-FwdConfig and tells NCR-Fwd to cease forwarding. It does neither in another case. -/
abbrev reconfSetsForwarding : Rule (RrcDeed (reconfFwdCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.5.14"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfGroupHeeds x ∧ x.is ncrMt ∧ (reconfFull x = false ∨ siDue x reconfFwdCases = true) ∧ siInCases x reconfFwdCases
  demands x := x.done = siDue x reconfFwdCases
  respected := reconfAt [("masterCellGroup", present), ("ncr-FwdConfig", setupValue), ("periodicFwdRsrcSetToAddModList", "1")] reconfForwards [ncrMt]
  broken := reconfAt [("masterCellGroup", present), ("ncr-FwdConfig", releaseValue)] ceaseForwarding [ncrMt] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reconfSetsForwarding.watch : Watch reconfSetsForwarding where read := rrcDeeds (reconfFwdCases.map (·.1))

/-! ## The subjects -/

/-- A UE gets a new RLC bearer for SRB1, changes another, releases a third, and gets a TAG; an IAB-node releases a BH RLC channel with its SCG. -/
def reconfChannelsScenario : List Event :=
  let m (f : List (String × String)) := receivesRrc (reconfMsg (("masterCellGroup", present) :: f))
  siCourse [reconfTurn (m [("rlc-BearerToReleaseList", "5"), ("rlc-BearerToAddModList", "1"), ("servedRadioBearer of 1", "SRB 1"), ("rlc-BearerToAddModList", "4"), ("reestablishRLC", "4"), ("rlc-Config", "4"), ("mac-CellGroupConfig", present), ("tag-ToAddModList", "1")])
      [asSecurityOn, reconfHas (reconfRlcBearer "MCG") "4", reconfHas (reconfRlcBearer "MCG") "5"] [reconfChannelGoCases, reconfChannelAddCases, reconfMacCases] ["1", "4", "5"],
    reconfTurn (receivesRrc (reconfMsg [("mrdc-SecondaryCellGroupConfig", releaseValue)])) [asSecurityOn, iabMt, reconfHas (reconfBhChannel "SCG") "7"] [reconfChannelGoCases] ["7"] [] [reconfReleasesScg "NR", reconfOn (actsAs "5.3.5.5.10") "7"]]
def reconfChannelsSubject : Subject where
  title := "Channels and MAC entity of a cell group"
  members := [⟨reconfReleasesChannels.watch⟩, ⟨reconfAddsChannels.watch⟩, ⟨reconfSetsMac.watch⟩]
  scenario := reconfChannelsScenario
  together := Or.inr (by decide +kernel)

/-- A UE gets new timers and a bandwidth part while T310 runs; then SCells, one of them kept; then it evaluates the quality of a serving cell where it may; an NCR-MT ends the forwarding. -/
def reconfServingScenario : List Event :=
  let m (f : List (String × String)) := receivesRrc (reconfMsg (("masterCellGroup", present) :: f))
  siCourse [reconfTurn (m [("spCellConfig", present), (reconfRlf, setupValue), ("spCellConfigDedicated", present), ("firstActiveDownlinkBWP-Id", "1"), (reconfCsiLogList, "1")]) [asSecurityOn, timerRuns t310] [reconfSpCellCases] ++ [(.deed, actsAs "5.5c")] ++
      reconfTurn (m [("sCellToAddModList", "1"), ("sCellConfigDedicated", "1"), ("sCellToAddModList", "2"), ("sCellState", "2"), ("sCellToReleaseList", "3")]) [reconfHas (reconfSCell "MCG") "1", reconfHas (reconfSCell "MCG") "3", configuredWith "goodServingCellEvaluationBFD" "SCell 1"] [reconfSCellCases, [(stops t310, fun _ => false)]] ["1", "2", "3"] ++
      uponCause (meetsInRrc "measurement occasion") [reconfEvaluation "goodServingCellEvaluationBFD" "SCell 1"] [reconfEvaluation "goodServingCellEvaluationBFD" "SCell 2"],
    reconfTurn (m [("ncr-FwdConfig", releaseValue)]) [asSecurityOn, ncrMt] [reconfFwdCases]]
def reconfServingSubject : Subject where
  title := "SpCell, SCells and NCR-Fwd"
  members := [⟨reconfSetsSpCell.watch⟩, ⟨reconfStopsT310OnlyThen.watch⟩, ⟨reconfMayRelaxMonitoring.watch⟩, ⟨reconfRelaxesNoOther.watch⟩, ⟨reconfSetsSCells.watch⟩, ⟨reconfLogsCsi.watch⟩, ⟨reconfSetsForwarding.watch⟩]
  scenario := reconfServingScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
