import FiveG.NrRrc.ReconfFull
import FiveG.NrRrc.ReconfNetwork

/-! The conditional reconfiguration: what the UE stores (38.331 5.3.5.13.1 to 5.3.5.13.3, 5.3.5.13.6, 5.3.5.13.7). The evaluation and the execution are in `ReconfEvaluation.lean`, the subsequent CPAC in `ReconfCpac.lean`.

* **The fields** of conditionalReconfiguration stand beside those of the message. An entry of condReconfigToAddModList is named by its condReconfigId, and its parts are fields named after it: `("condReconfigToAddModList", "2")`, `("condExecutionCond of 2", "3")`, once for each measId.
* **The variable** VarConditionalReconfig is the one of the cell group that the message configures (`rcfGroup`): of the SCG on SRB3, in nr-SCG and in EN-DC, of the MCG otherwise. Its deeds and its entries name the cell group: `reconfHas (condEntry "MCG") "2"`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)

def condAdds := "condReconfigToAddModList"
def condHeeds {l : List Act} (x : RrcDeed l) : Bool := reconfHeeds x && x.message.has "conditionalReconfiguration"
/-- Kinds for `reconfHas`: an entry of the VarConditionalReconfig of this cell group; a condition of condExecutionCondToAddModList in an entry, "5 of 2"; an entry of sk-CounterConfigToAddModList, by its securityCellSetId. -/
def condEntry (group : String) : String := "entry of the VarConditionalReconfig of the " ++ group
def condLater (group : String) : String := "condition of condExecutionCondToAddModList in the VarConditionalReconfig of the " ++ group
def condSkList (group : String) : String := "sk-CounterList of a security cell set in the VarConditionalReconfig of the " ++ group
def condHasReference (group : String) : Act := hasInfoIn ("VarConditionalReconfig of the " ++ group) "scpac-ReferenceConfiguration"
/-- The same deeds for the two variables: each is due only for the variable of the cell group of the message. -/
def condForBoth (cases : String → List (Act × SiCase)) : List (Act × SiCase) := ["MCG", "SCG"].flatMap fun g => (cases g).map fun (d, c) => (d, fun x => rcfGroup x == g && c x)

/-! ## What the fields start -/

def condServing := "servingSecurityCellSetId in VarServingSecurityCellSetID"
def condStartCases : List (Act × SiCase) :=
  [(actsAs "5.3.5.13.2", siField "condReconfigToRemoveList"), (actsAs "5.3.5.13.3", siField condAdds), (actsAs "5.3.5.13.6", siField "scpac-ReferenceConfiguration"), (actsAs "5.3.5.13.7", siField "sk-CounterConfiguration"),
   (carriesOut ("replacement of the value of " ++ condServing), fun x => x.is reconfServingSecuritySet && x.message.says "servingSecurityCellSetId" (reconfItem x)), (storing condServing, fun x => x.isNot reconfServingSecuritySet && x.message.says "servingSecurityCellSetId" (reconfItem x))]
/-- On a conditionalReconfiguration the UE performs, for each of these fields and only with it: for condReconfigToRemoveList the removal of 5.3.5.13.2, for condReconfigToAddModList the addition or modification of 5.3.5.13.3, for scpac-ReferenceConfiguration 5.3.5.13.6, for sk-CounterConfiguration 5.3.5.13.7. It puts the servingSecurityCellSetId received in VarServingSecurityCellSetID: in the place of the one that is there, or as a new one if there is none. -/
abbrev condStarts : Rule (RrcDeed (condStartCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.13.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := condHeeds x ∧ rcfJudged x condStartCases []
  demands x := x.done = siDue x condStartCases
  respected := reconfAt [("conditionalReconfiguration", present), ("servingSecurityCellSetId", "4")] (reconfOn (storing condServing) "4")
  broken := reconfAt [("conditionalReconfiguration", present), (condAdds, "2")] (actsAs "5.3.5.13.2")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condStarts.watch : Watch condStarts where read := rrcDeeds (condStartCases.map (·.1))

/-- Deed: the UE performs the procedures of clause 5.5 on the measConfig of one cell group, with the VarConditionalReconfig of a cell group, which the deed is about. -/
def condMeasures (measConfig owner : String) : Act := reconfOn { verb := "performs the measurement procedures of 5.5 with a VarConditionalReconfig", name := "for the measConfig of the " ++ measConfig, value := measConfig } owner
/-- In NR-DC, with a VarConditionalReconfig for each cell group, the UE performs the procedures of 5.5 on the measConfig of a cell group with the VarConditionalReconfig of the same cell group, and not with the other. -/
abbrev condMeasuresItsOwn : Rule (RrcDeed [FiveG.NrIdle.kind (condMeasures "MCG" ""), FiveG.NrIdle.kind (condMeasures "SCG" "")]) where
  sources := [⟨"38.331", "5.3.5.13.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfInNrDc x
  demands x := x.done = (reconfItem x == x.deed.value)
  respected := upon (meetsInRrc "measurement results") (condMeasures "SCG" "SCG") [generalNrScg]
  broken := upon (meetsInRrc "measurement results") (condMeasures "SCG" "MCG") [generalNrScg]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condMeasuresItsOwn.watch : Watch condMeasuresItsOwn where read := rrcDeeds [FiveG.NrIdle.kind (condMeasures "MCG" ""), FiveG.NrIdle.kind (condMeasures "SCG" "")]

/-! ## The entries of VarConditionalReconfig -/

def condListed (list : String) : SiCase := fun x => (x.message.all list).contains (reconfItem x)
/-- The deed is on "5 of 2": the condition for the entry 5 in this list of the entry 2, which the message changes and which the UE has. -/
def condInner (group list : String) : SiCase := fun x => (x.message.all condAdds).any fun e => x.is (reconfHas (condEntry group) e) && (x.message.all (resumeEntryOf list e)).any fun c => resumeEntryOf c e == reconfItem x
def condEntryCases : List (Act × SiCase) := condForBoth fun g =>
  [(discarding (condEntry g), fun x => condListed "condReconfigToRemoveList" x && reconfOwns x (condEntry g)), (carriesOut ("addition of an " ++ condEntry g), fun x => condListed condAdds x && !reconfOwns x (condEntry g)),
   (carriesOut ("replacement of a " ++ condLater g), fun x => condInner g "condExecutionCondToAddModList" x && reconfOwns x (condLater g)), (carriesOut ("addition of a " ++ condLater g), fun x => condInner g "condExecutionCondToAddModList" x && !reconfOwns x (condLater g)),
   (discarding (condLater g), fun x => condInner g "condExecutionCondToReleaseList" x && reconfOwns x (condLater g))]
/-- Other deeds of the same turn that may remove entries: the clean-up after the execution of one of them, the release of the SCG. -/
def condClearsElsewhere {l : List Act} (x : RrcDeed l) : Bool := x.is reconfByCond || x.earlier.any fun a => a.name == "5.3.5.4" || a.name == "5.3.5.10"
/-- Each cell group has its own VarConditionalReconfig: the one of the SCG is for a message on SRB3 or inside another message, which is the only way in EN-DC, and the one of the MCG for any other message, as without an SCG and in NE-DC. In the one of the cell group that the message configures, and not in the one of the other, the UE removes the entry of each condReconfigId of condReconfigToRemoveList that is there, and adds an entry for each condReconfigId of condReconfigToAddModList that is not there.
    For an entry that is there, it takes each condReconfigId of condExecutionCondToAddModList in subsequentCondReconfig: it replaces the condition that the entry has for this identity, or adds one if it has none; and it removes the condition of each condReconfigId of condExecutionCondToReleaseList that is there. Each of these only in its case. -/
abbrev condKeepsEntries : Rule (RrcDeed (condEntryCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.13.1"⟩, ⟨"38.331", "5.3.5.13.2"⟩, ⟨"38.331", "5.3.5.13.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := condHeeds x ∧ (siDue x condEntryCases = true ∨ condClearsElsewhere x = false) ∧ rcfJudged x condEntryCases []
  demands x := x.done = siDue x condEntryCases
  respected := reconfAt [("conditionalReconfiguration", present), (condAdds, "2")] (reconfOn (carriesOut ("addition of an " ++ condEntry "SCG")) "2") (way := reconfSrb3)
  broken := reconfAt [("conditionalReconfiguration", present), (condAdds, "2")] (reconfOn (carriesOut ("addition of an " ++ condEntry "MCG")) "2") [reconfHas (condEntry "MCG") "2"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condKeepsEntries.watch : Watch condKeepsEntries where read := rrcDeeds (condEntryCases.map (·.1))

/-- The parts of an entry that the message replaces. -/
def condParts : List String := ["condExecutionCond", "condExecutionCondSCG", "condExecutionCondPSCell", "securityCellSetId", "condRRCReconfig"]
def condReplacement (group : String) : String := "replacement of a part of an " ++ condEntry group
/-- Deed: the UE replaces this part of the entry by these values. -/
def condReplaces (group id part : String) (values : List String) : Act := rcfAct (condReplacement group) id (values.map (part, ·))
/-- For an entry of condReconfigToAddModList whose condReconfigId is in the VarConditionalReconfig of the cell group that the message configures, the UE replaces there, by the value received, each of these parts that the entry has: condExecutionCond, condExecutionCondSCG, condExecutionCondPSCell, securityCellSetId and condRRCReconfig. It replaces no other part, in no other entry, and by no other value. -/
abbrev condReplacesParts : Rule (RrcDeed [rcfKind (condReplacement "MCG"), rcfKind (condReplacement "SCG")]) where
  sources := [⟨"38.331", "5.3.5.13.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := condHeeds x
  demands x := let e := rcfEntry x; x.done = (x.deed.name == condReplacement (rcfGroup x) && (x.message.all condAdds).contains e.name && x.is (reconfHas (condEntry (rcfGroup x)) e.name) && condParts.any fun p => x.message.has (resumeEntryOf p e.name) && e.fields == (x.message.all (resumeEntryOf p e.name)).map (p, ·))
  respected := reconfAt [("conditionalReconfiguration", present), (condAdds, "2"), ("condExecutionCond of 2", "3"), ("condExecutionCond of 2", "4")] (condReplaces "MCG" "2" "condExecutionCond" ["3", "4"]) [reconfHas (condEntry "MCG") "2"]
  broken := reconfAt [("conditionalReconfiguration", present), (condAdds, "2"), ("securityCellSetId of 2", "3")] (condReplaces "MCG" "2" "securityCellSetId" ["4"]) [reconfHas (condEntry "MCG") "2"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condReplacesParts.watch : Watch condReplacesParts where read := rrcDeeds [rcfKind (condReplacement "MCG"), rcfKind (condReplacement "SCG")]

/-- After it has added or changed the entries of condReconfigToAddModList, the UE performs the evaluation of 5.3.5.13.4. -/
abbrev condThenEvaluates : Rule (RrcDeed [actsAs "5.3.5.13.4"]) where
  sources := [⟨"38.331", "5.3.5.13.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := condHeeds x ∧ x.message.has condAdds
  demands x := x.done = true
  respected := reconfAt [("conditionalReconfiguration", present), (condAdds, "2")] (actsAs "5.3.5.13.4")
  broken := reconfAt [("conditionalReconfiguration", present), (condAdds, "2")] (actsAs "5.3.5.13.4") (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condThenEvaluates.watch : Watch condThenEvaluates where read := rrcDeeds [actsAs "5.3.5.13.4"]

/-! ## The reference configuration and the sk-Counters -/

def condReference (group : String) : String := "scpac-ReferenceConfiguration in the VarConditionalReconfig of the " ++ group
def condOtherCases : List (Act × SiCase) := condForBoth fun g =>
  [(carriesOut ("replacement of " ++ condReference g), fun x => resumeSetTo "scpac-ReferenceConfiguration" setupValue x && x.is (condHasReference g)), (storing (condReference g), fun x => resumeSetTo "scpac-ReferenceConfiguration" setupValue x && x.isNot (condHasReference g)),
   (discarding (condReference g), resumeSetOtherwise "scpac-ReferenceConfiguration" setupValue), (carriesOut ("replacement of an " ++ condSkList g), fun x => condListed "sk-CounterConfigToAddModList" x && reconfOwns x (condSkList g)),
   (carriesOut ("addition of an " ++ condSkList g), fun x => condListed "sk-CounterConfigToAddModList" x && !reconfOwns x (condSkList g)), (discarding (condSkList g), fun x => condListed "sk-CounterConfigToReleaseList" x && reconfOwns x (condSkList g))]
/-- In the VarConditionalReconfig of the cell group that the message configures, each only in its case: with scpac-ReferenceConfiguration set to setup, the UE replaces the one that is there or, if there is none, stores the one received; set to release, it removes it. For each securityCellSetId of sk-CounterConfigToAddModList, it replaces the sk-CounterList by the one received if there is an entry for it, and adds an entry if there is none; it removes the entry of each securityCellSetId of sk-CounterConfigToReleaseList that is there. -/
abbrev condKeepsOthers : Rule (RrcDeed (condOtherCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.13.6"⟩, ⟨"38.331", "5.3.5.13.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := condHeeds x ∧ (siDue x condOtherCases = true ∨ condClearsElsewhere x = false) ∧ rcfJudged x condOtherCases []
  demands x := x.done = siDue x condOtherCases
  respected := reconfAt [("conditionalReconfiguration", present), ("sk-CounterConfiguration", present), ("sk-CounterConfigToAddModList", "1")] (reconfOn (carriesOut ("addition of an " ++ condSkList "MCG")) "1")
  broken := reconfAt [("conditionalReconfiguration", present), ("scpac-ReferenceConfiguration", releaseValue)] (storing (condReference "MCG"))
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condKeepsOthers.watch : Watch condKeepsOthers where read := rrcDeeds (condOtherCases.map (·.1))

/-! ## What the network provides -/

/-- The messages that carry a conditionalReconfiguration. -/
def condSendings : List Act := [submission rrcReconfiguration, submission "RRCConnectionReconfiguration"]
/-- The parts of the message in condRRCReconfig that matter here: reconfigurationWithSync in masterCellGroup, and in secondaryCellGroup, of itself or of its nr-SCG, each with the target cell. -/
def condMcgCell := "cell of the sync of the MCG"
def condScgCell := "cell of the sync of the SCG"
/-- Fact: the UE already has the entry of this condReconfigId. -/
def condUeHas (id : String) : Act := networkSees "entry of condReconfigList that the UE has" |>.of (letters id)
/-- The network gives the configuration of the target SpCell of each candidate that it adds in condRRCReconfig. An entry for a candidate PCell with a candidate PSCell, which has condExecutionCondPSCell, contains one MCG configuration and one SCG configuration: there is an entry for each candidate PSCell of the same PCell. -/
abbrev condNetworkProvides : Rule (RrcDeed condSendings) where
  sources := [⟨"38.331", "5.3.5.13.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ x.sent.has condAdds
  demands x := ((x.sent.all condAdds).all fun e => (x.is (condUeHas e) || (x.sent.has (resumeEntryOf "condRRCReconfig" e) && (x.sent.has (resumeEntryOf condMcgCell e) || x.sent.has (resumeEntryOf condScgCell e)))) && (!x.sent.has (resumeEntryOf "condExecutionCondPSCell" e) || !x.sent.has (resumeEntryOf "condRRCReconfig" e) || ((x.sent.all (resumeEntryOf condMcgCell e)).length == 1 && (x.sent.all (resumeEntryOf condScgCell e)).length == 1))) = true
  respected := reconfSent [("conditionalReconfiguration", "CHO"), (condAdds, "1"), ("condRRCReconfig of 1", present), ("condExecutionCondPSCell of 1", "4"), ("cell of the sync of the MCG of 1", "a"), ("cell of the sync of the SCG of 1", "b")] [inConnected]
  broken := reconfSent [("conditionalReconfiguration", "CHO"), (condAdds, "1"), ("condRRCReconfig of 1", present), ("condExecutionCondPSCell of 1", "4"), ("cell of the sync of the MCG of 1", "a"), ("cell of the sync of the SCG of 1", "b"), ("cell of the sync of the SCG of 1", "c")] [inConnected]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condNetworkProvides.watch : Watch condNetworkProvides where read := rrcDeeds condSendings

/-- The message has an entry for a candidate PCell alone, and one for the same PCell with a candidate PSCell. -/
def condHasComplement (m : RrcMessage) : Bool := (m.all condAdds).any fun a => m.has (resumeEntryOf condMcgCell a) && !m.has (resumeEntryOf "condExecutionCondPSCell" a) &&
  (m.all condAdds).any fun b => m.has (resumeEntryOf "condExecutionCondPSCell" b) && m.get (resumeEntryOf condMcgCell b) == m.get (resumeEntryOf condMcgCell a)
/-- Beside the entries for a candidate PCell with its candidate PSCells, the network may give one for the same PCell alone, with an execution condition for the PCell only. -/
abbrev condNetworkMayComplement : Rule (RrcDeed condSendings) where
  sources := [⟨"38.331", "5.3.5.13.1"⟩]
  strength := .may
  actors := ["network"]
  applies x := x.is inConnected ∧ condHasComplement x.sent
  demands x := x.done = true
  respected := reconfSent [("conditionalReconfiguration", "CHO"), (condAdds, "1"), (condAdds, "2"), ("condRRCReconfig of 1", present), ("condRRCReconfig of 2", present), ("condExecutionCondPSCell of 1", "4"), ("cell of the sync of the MCG of 1", "a"), ("cell of the sync of the SCG of 1", "b"), ("cell of the sync of the MCG of 2", "a")] [inConnected]
  broken := reconfSent [("conditionalReconfiguration", "CHO"), (condAdds, "1"), (condAdds, "2"), ("condRRCReconfig of 1", present), ("condRRCReconfig of 2", present), ("condExecutionCondPSCell of 1", "4"), ("cell of the sync of the MCG of 1", "a"), ("cell of the sync of the SCG of 1", "b"), ("cell of the sync of the MCG of 2", "a")] [inConnected] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def condNetworkMayComplement.watch : Watch condNetworkMayComplement where read := rrcDeeds condSendings

/-! ## The subjects -/

/-- A UE removes an entry, adds one and changes another with its conditions; on SRB3 it gets a reference configuration for its SCG. -/
def condConfigScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("conditionalReconfiguration", present), ("condReconfigToRemoveList", "1"), (condAdds, "2"), (condAdds, "3"), ("condExecutionCond of 2", "7"), ("condExecutionCondToAddModList of 2", "3"), ("servingSecurityCellSetId", "4")]))
     [asSecurityOn, generalNrScg, reconfHas (condEntry "MCG") "1", reconfHas (condEntry "MCG") "2"] [condStartCases, condEntryCases] ["1", "2", "3", "4", "3 of 2"] ++
     [(.deed, condReplaces "MCG" "2" "condExecutionCond" ["7"]), (.deed, actsAs "5.3.5.13.4")] ++ uponCause (meetsInRrc "measurement results") [condMeasures "MCG" "MCG"] [condMeasures "MCG" "SCG"],
   reconfTurn (receivesRrc (reconfMsg [("conditionalReconfiguration", present), ("scpac-ReferenceConfiguration", setupValue), ("sk-CounterConfiguration", present), ("sk-CounterConfigToAddModList", "1")]) reconfSrb3) [asSecurityOn] [condOtherCases] ["1"]]
def condConfigSubject : Subject where
  title := "Storing conditional reconfigurations"
  members := [⟨condStarts.watch⟩, ⟨condMeasuresItsOwn.watch⟩, ⟨condKeepsEntries.watch⟩, ⟨condReplacesParts.watch⟩, ⟨condThenEvaluates.watch⟩, ⟨condKeepsOthers.watch⟩]
  scenario := condConfigScenario
  together := Or.inr (by decide +kernel)

/-- The network gives a candidate PCell with two candidate PSCells, and alone. -/
def condNetworkScenario : List Event :=
  FiveG.Nas.story 1 "gNB" (aNetwork ++ knowing [inConnected] ++ uponCause (meetsInRrc "need to change the connection")
    [submitsRrc (reconfMsg (("conditionalReconfiguration", "CHO") :: ["1", "2", "3"].flatMap fun e => [(condAdds, e), (resumeEntryOf "condRRCReconfig" e, present), (resumeEntryOf condMcgCell e, "a")] ++ if e == "3" then [] else [(resumeEntryOf "condExecutionCondPSCell" e, "4"), (resumeEntryOf condScgCell e, "b" ++ e)]))] ++ settling)
def condNetworkSubject : Subject where
  title := "What the network provides for a conditional reconfiguration"
  members := [⟨condNetworkProvides.watch⟩, ⟨condNetworkMayComplement.watch⟩]
  scenario := condNetworkScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
