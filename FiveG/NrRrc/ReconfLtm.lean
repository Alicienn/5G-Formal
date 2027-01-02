import FiveG.NrRrc.ReconfCpac

/-! The LTM configuration (38.331 5.3.5.18.1, 5.3.5.18.1a, 5.3.5.18.2, 5.3.5.18.3, 5.3.5.18.7, 5.3.5.18.9, 5.3.5.18.10) and the evaluation of the conditions on L3 measurements (5.3.5.18.8). The cell switch itself is in `ReconfLtmSwitch.lean`.

* **Two cell groups.** A UE may have an LTM configuration for the MCG and one for the SCG, each with variables of its own. Every deed names its cell group: in its words, or as the value of `actsAs`.
* **The fields** of ltm-Config stand beside those of the message, and configure the cell group of the message (`rcfGroup`). Those of ltm-ConfigurationSCG in ltm-ConfigNRDC, which configure the SCG, are named after it: `"ltm-ServingCellNoResetID of ltm-ConfigNRDC"`.
* **A candidate** is named by its ltm-CandidateId, and its fields after it: `("ltm-UE-MeasuredTA-ID of 3", "1")`. -/
namespace FiveG.NrRrc
open FiveG.Nas (Act fact letters word starts stops expires)
open FiveG.Gtpu (pack unpack)

def ltmOfNrDc (field : String) : String := resumeEntryOf field "ltm-ConfigNRDC"
/-- The message sets up an LTM configuration for this cell group by ltm-Config; by ltm-ConfigNRDC. -/
def ltmByConfig (group : String) : SiCase := fun x => x.message.says "ltm-Config" setupValue && rcfGroup x == group
def ltmByNrDc (group : String) : SiCase := fun x => group == "SCG" && rcfGroup x == "MCG" && x.message.says "ltm-ConfigNRDC" setupValue && x.message.has "ltm-ConfigurationSCG"
/-- The values of a field of LTM-Config for this cell group. -/
def ltmAll {l : List Act} (x : RrcDeed l) (group field : String) : List String :=
  (if ltmByConfig group (x.retag []) then x.message.all field else []) ++ if ltmByNrDc group (x.retag []) then x.message.all (ltmOfNrDc field) else []
def ltmHas (group field : String) : SiCase := fun x => !(ltmAll x group field).isEmpty
def ltmSays (group field : String) : SiCase := fun x => (ltmAll x group field).contains (reconfItem x)
def ltmForBoth (cases : String → List (Act × SiCase)) : List (Act × SiCase) := cases "MCG" ++ cases "SCG"

/-! ## The values of the serving cell -/

/-- The stored value of a variable of this cell group: of VarLTM-ServingCellNoResetID, VarLTM-ServingCellUE-MeasuredTA-ID, and the identity in VarLTM-ServingCellNoSecurityChange. -/
def ltmVar (field group : String) : String := field ++ " in the variable of the " ++ group
def ltmNoReset := "ltm-ServingCellNoResetID"
def ltmServingTa := "ltm-ServingCellUE-MeasuredTA-ID"
/-- The field of LTM-Config.
Differs: FiveG.Mac.servingNoSecurityChange, the words of the MAC rules, whose file this one does not import -/
def ltmNoSecurity := "ltm-ServingCellNoSecurityChangeID"
def ltmReplaces (field group : String) : Act := carriesOut ("replacement of " ++ ltmVar field group)
def ltmConfigCases : List (Act × SiCase) := ltmForBoth fun g =>
  ([ltmNoReset, ltmServingTa, ltmNoSecurity].flatMap fun f => [(ltmReplaces f g, fun x => ltmSays g f x && (x.value (ltmVar f g)).isSome), (storing (ltmVar f g), fun x => ltmSays g f x && (x.value (ltmVar f g)).isNone)]) ++
  [(actsAs "5.3.5.18.2" g, ltmHas g "ltm-CandidateToReleaseList"), (actsAs "5.3.5.18.3" g, ltmHas g "ltm-CandidateToAddModList"), (actsAs "5.3.5.18.1a" ("LTM-Config of the " ++ g), ltmHas g "ltm-ServingCellExecutionCondition"),
   (carriesOut ("reconfiguration by the other fields of LTM-Config, for the " ++ g), fun x => ltmByConfig g x || ltmByNrDc g x)]
/-- An LTM-Config is for the MCG when it is the ltm-Config of a message on SRB1, and for the SCG when it is the one of a message on SRB3 or inside another message, or the ltm-ConfigurationSCG of ltm-ConfigNRDC. The UE treats each one for its own cell group, with the variables of this cell group only, and does each of these only in its case:
    it puts the received ltm-ServingCellNoResetID, ltm-ServingCellUE-MeasuredTA-ID and ltm-ServingCellNoSecurityChangeID in the variable of that name, in the place of the value there, or as a new one if there is none; it performs the release of candidates of 5.3.5.18.2 with ltm-CandidateToReleaseList, their addition or modification of 5.3.5.18.3 with ltm-CandidateToAddModList, and the modification of the execution conditions of 5.3.5.18.1a with ltm-ServingCellExecutionCondition; and it reconfigures itself by all other fields. -/
abbrev ltmConfigures : Rule (RrcDeed (ltmConfigCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.18.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ rcfJudged x ltmConfigCases []
  demands x := x.done = siDue x ltmConfigCases
  respected := reconfAt [("ltm-Config", setupValue), (ltmNoReset, "4")] (reconfOn (storing (ltmVar ltmNoReset "SCG")) "4") (way := reconfSrb3)
  broken := reconfAt [("ltm-Config", setupValue), (ltmNoReset, "4")] (reconfOn (storing (ltmVar ltmNoReset "SCG")) "4")
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmConfigures.watch : Watch ltmConfigures where read := rrcDeeds (ltmConfigCases.map (·.1))

/-! ## The candidates -/

/-- Kind for `reconfHas`: an LTM candidate configuration for this cell group. -/
def ltmCandidate (group : String) : String := "LTM-Candidate of the " ++ group
def ltmNewServingTa {l : List Act} (x : RrcDeed l) (group : String) : Option String := ((ltmAll x group ltmServingTa).head?).or (x.value (ltmVar ltmServingTa group))
/-- The field of the candidate that the deed is about. -/
def ltmTaOf {l : List Act} (x : RrcDeed l) (group : String) : Option String := (ltmAll x group (resumeEntryOf "ltm-UE-MeasuredTA-ID" (reconfItem x))).head?
def ltmTaYes (group : String) : SiCase := fun x => (ltmTaOf x group).isSome && ltmTaOf x group == ltmNewServingTa x group
def ltmTellsTa (how group : String) : Act := tellsLower (how ++ " with UE-based TA measurements for the LTM-Candidate of the " ++ group)
def ltmTa := "configured"
def ltmNoTa := "not configured"
def ltmCandidateCases : List (Act × SiCase) := ltmForBoth fun g =>
  [(discarding (ltmCandidate g), fun x => ltmSays g "ltm-CandidateToReleaseList" x && reconfOwns x (ltmCandidate g)), (carriesOut ("reconfiguration of an " ++ ltmCandidate g), fun x => ltmSays g "ltm-CandidateToAddModList" x && reconfOwns x (ltmCandidate g)),
   (carriesOut ("addition of an " ++ ltmCandidate g), fun x => ltmSays g "ltm-CandidateToAddModList" x && !reconfOwns x (ltmCandidate g)),
   (ltmTellsTa ltmTa g, fun x => ltmSays g "ltm-CandidateToAddModList" x && ltmTaYes g x), (ltmTellsTa ltmNoTa g, fun x => ltmSays g "ltm-CandidateToAddModList" x && !ltmTaYes g x)]
/-- For the cell group that the LTM-Config is for, each of these only in its case: the UE removes the LTM-Candidate of each ltm-CandidateId of ltm-CandidateToReleaseList that it has; for each one of ltm-CandidateToAddModList, it reconfigures the LTM-Candidate that it has with this identity, or adds the one received if it has none.
    For each candidate added or reconfigured it tells lower layers that it is configured with UE-based TA measurements for it, if its ltm-UE-MeasuredTA-ID is there and is equal to ltm-ServingCellUE-MeasuredTA-ID in the variable, and that it is not configured with them otherwise. The value in the variable is the one that the same message brings, if it has one. -/
abbrev ltmKeepsCandidates : Rule (RrcDeed (ltmCandidateCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.18.2"⟩, ⟨"38.331", "5.3.5.18.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ rcfJudged x ltmCandidateCases []
  demands x := x.done = siDue x ltmCandidateCases
  respected := reconfAt [("ltm-Config", setupValue), ("ltm-CandidateToAddModList", "3")] (reconfOn (carriesOut ("addition of an " ++ ltmCandidate "MCG")) "3")
  broken := siWithValues (reconfAt [("ltm-Config", setupValue), ("ltm-CandidateToAddModList", "3"), ("ltm-UE-MeasuredTA-ID of 3", "1")] (reconfOn (ltmTellsTa ltmTa "MCG") "3")) [(ltmVar ltmServingTa "MCG", "2")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmKeepsCandidates.watch : Watch ltmKeepsCandidates where read := rrcDeeds (ltmCandidateCases.map (·.1))

/-! ## The execution conditions -/

/-- The modification of the execution conditions is called: for which reason. -/
def ltmByConditions : SiCase := fun x => x.earlier.any fun a => a.name == "5.3.5.18.1a"
def ltmInSwitch : SiCase := fun x => x.didEarlier (actsAs "5.3.5.18.1a") && x.is reconfByLtm
def ltmInConfig : SiCase := fun x => x.didEarlier (actsAs "5.3.5.18.1a" "LTM-Config of the MCG") || x.didEarlier (actsAs "5.3.5.18.1a" "LTM-Config of the SCG")
/-- Facts: the UE evaluates the conditions on measurements of this layer; the candidate that the cell switch goes to has ltm-ExecutionCondition set to setup, and in it the condition of this identity with l1-Conditions or l3-Conditions. -/
def ltmEvaluating (layer : String) : Act := fact ("evaluating LTM cell switch conditions based on " ++ layer ++ " measurements")
def ltmTargetHasConditions := hasInfoIn "LTM-Candidate of the cell switch" "ltm-ExecutionCondition set to setup"
def ltmTargetCondition (part id : String) : Act := reconfHas (part ++ " in ltm-ExecutionCondition of the LTM-Candidate of the cell switch") id
def ltmStoresTarget : SiCase := fun x => ltmInSwitch x && x.is ltmTargetHasConditions
def ltmStoresServing : SiCase := fun x => !ltmStoresTarget x && ltmInConfig x && ["MCG", "SCG"].any fun g => (ltmAll x g "ltm-ServingCellExecutionCondition").contains setupValue
/-- The condition that the deed is about is in the new list, with this part. -/
def ltmListed (part : String) : SiCase := fun x => (ltmStoresTarget x && x.is (ltmTargetCondition part (reconfItem x))) || (ltmStoresServing x && ["MCG", "SCG"].any fun g => (ltmAll x g (part ++ " of ltm-ServingCellExecutionCondition")).contains (reconfItem x))
def ltmEvaluates := actsAs "5.3.5.18.8"
def ltmStopsL1 := asksLower "stop the evaluation of LTM cell switch conditions based on L1 measurements, for all candidates"
def ltmStartsL1 := asksLower "start the evaluation of LTM cell switch conditions based on L1 measurements, by this condition"
def ltmConditionCases : List (Act × SiCase) :=
  [(discarding "entries of VarLTM-ExecutionConditionList", fun x => ltmByConditions x && x.is reconfLtmConditions), (ltmStopsL1, fun x => ltmByConditions x && x.is (ltmEvaluating "L1")),
   (carriesOut "stop of the evaluation of LTM cell switch conditions based on L3 measurements, for all candidates", fun x => ltmByConditions x && x.is (ltmEvaluating "L3")),
   (storing "ltm-ExecutionCondition, in VarLTM-ExecutionConditionList", ltmStoresTarget), (storing "ltm-ServingCellExecutionCondition, in VarLTM-ExecutionConditionList", ltmStoresServing),
   (ltmEvaluates, ltmListed "l3-Conditions"), (ltmStartsL1, fun x => !ltmListed "l3-Conditions" x && ltmListed "l1-Conditions" x)]
/-- In the modification of the LTM execution conditions, and only there, the UE clears VarLTM-ExecutionConditionList, and stops the evaluation of conditions that it is doing: the one on L1 measurements by a request to lower layers, the one on L3 measurements by itself.
    It then stores in the variable ltm-ExecutionCondition of the candidate, if a reconfiguration with sync for an LTM cell switch to it is the reason and this field is set to setup; or ltm-ServingCellExecutionCondition, if an LTM configuration is the reason and this field is set to setup; otherwise nothing. For each condition then in the variable, it performs the evaluation of 5.3.5.18.8 if l3-Conditions is there, or else, if l1-Conditions is, asks lower layers to start the evaluation on L1 measurements. -/
abbrev ltmSetsConditions : Rule (RrcDeed (ltmConditionCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.18.1a"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siInCases x ltmConditionCases
  demands x := x.done = siDue x ltmConditionCases
  respected := reconfAt [("ltm-Config", setupValue), ("ltm-ServingCellExecutionCondition", setupValue), ("l3-Conditions of ltm-ServingCellExecutionCondition", "3")] (reconfOn ltmEvaluates "3") (earlier := [actsAs "5.3.5.18.1a" "LTM-Config of the MCG"])
  broken := reconfAt [("ltm-Config", setupValue), ("ltm-ServingCellExecutionCondition", releaseValue)] (storing "ltm-ServingCellExecutionCondition, in VarLTM-ExecutionConditionList") (earlier := [actsAs "5.3.5.18.1a" "LTM-Config of the MCG"])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmSetsConditions.watch : Watch ltmSetsConditions where read := rrcDeeds (ltmConditionCases.map (·.1))

/-! ## The release -/

/-- The release is called for this cell group: by its name, or by the message that sets its configuration to release, or, in another procedure, for both. -/
def ltmReleased (group : String) : SiCase := fun x => x.didEarlier (reconfOn ltmRelease group) ||
  (x.didEarlier ltmRelease && if x.got rrcReconfiguration then (rcfGroup x == group && x.message.says "ltm-Config" releaseValue) || (group == "SCG" && x.message.says "ltm-ConfigNRDC" releaseValue) else true)
/-- Facts: the UE has an ltm-Config for this cell group; an ltm-ConfigNRDC. -/
def ltmConfigured (group : String) : Act := configuredWith "ltm-Config" group
def ltmNrDcConfigured := configuredWith "ltm-ConfigNRDC"
/-- Fact: the variable of this cell group has sk-Counters. -/
def ltmHasSk := hasInfoIn "VarLTM-ServingCellNoSecurityChange" "ltm-SK-Counters"
def ltmClears (variable_ group : String) : Act := discarding (variable_ ++ " of the " ++ group)
def ltmReleaseCases : List (Act × SiCase) := (ltmForBoth fun g =>
  [(ltmClears "entry of VarLTM-ServingCellNoResetID" g, fun x => ltmReleased g x && (x.value (ltmVar ltmNoReset g)).isSome), (ltmClears "entry of VarLTM-ServingCellUE-MeasuredTA-ID" g, fun x => ltmReleased g x && (x.value (ltmVar ltmServingTa g)).isSome),
   (ltmClears "entries of VarLTM-ServingCellNoSecurityChange" g, fun x => ltmReleased g x && ((x.value (ltmVar ltmNoSecurity g)).isSome || (g == "SCG" && x.is ltmHasSk)))]) ++
  [(releasing "ltm-Config of the SCG", fun x => ltmReleased "SCG" x && x.is (ltmConfigured "SCG")), (releasing "ltm-ConfigNRDC", fun x => ltmReleased "SCG" x && x.isNot (ltmConfigured "SCG") && x.is ltmNrDcConfigured),
   (actsAs "5.3.5.18.1a" "release of the LTM configuration", ltmReleased "MCG"), (releasing "ltm-Config of the MCG", fun x => ltmReleased "MCG" x && x.is (ltmConfigured "MCG"))]
/-- In the LTM configuration release, for the cell group that it is called for and not for the other, the UE removes what it has in VarLTM-ServingCellNoResetID, VarLTM-ServingCellUE-MeasuredTA-ID and VarLTM-ServingCellNoSecurityChange. For the SCG it releases the ltm-Config of the SCG, or, if there is none, the ltm-ConfigNRDC if it has one. For the MCG it performs the modification of the execution conditions of 5.3.5.18.1a and releases the ltm-Config of the MCG. -/
abbrev ltmReleases : Rule (RrcDeed (ltmReleaseCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.18.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := siInCases x ltmReleaseCases
  demands x := x.done = siDue x ltmReleaseCases
  respected := reconfAt [("ltm-Config", releaseValue)] (releasing "ltm-Config of the MCG") [ltmConfigured "MCG"] (earlier := [ltmRelease])
  broken := reconfAt [("ltm-Config", releaseValue)] (releasing "ltm-Config of the MCG") [ltmConfigured "MCG"] (way := reconfSrb3) (earlier := [ltmRelease])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmReleases.watch : Watch ltmReleases where read := rrcDeeds (ltmReleaseCases.map (·.1))

/-! ## The sk-Counters -/

/-- Kind for `reconfHas`: an entry of ltm-SK-Counters, by its ltm-NoSecurityChangeID. -/
def ltmSkEntry := "entry of ltm-SK-Counters in VarLTM-ServingCellNoSecurityChange"
def ltmSkListed (field : String) : SiCase := fun x => x.message.says "ltm-ConfigNRDC" setupValue && x.message.says field (reconfItem x)
def ltmSkCases : List (Act × SiCase) :=
  [(carriesOut "replacement of the sk-CounterList of the ltm-NoSecurityChangeID", fun x => ltmSkListed "ltm-SK-CounterConfigToAddModList" x && reconfOwns x ltmSkEntry), (carriesOut ("addition of an " ++ ltmSkEntry), fun x => ltmSkListed "ltm-SK-CounterConfigToAddModList" x && !reconfOwns x ltmSkEntry),
   (discarding ltmSkEntry, fun x => ltmSkListed "ltm-SK-CounterConfigToReleaseList" x && reconfOwns x ltmSkEntry)]
/-- In VarLTM-ServingCellNoSecurityChange, for each ltm-NoSecurityChangeID of ltm-SK-CounterConfigToAddModList, the UE replaces the sk-CounterList by the one received if ltm-SK-Counters has an entry for it, and adds an entry if it has none; it removes the entry of each ltm-NoSecurityChangeID of ltm-SK-CounterConfigToReleaseList that is there. Each of these only in its case. -/
abbrev ltmKeepsSkCounters : Rule (RrcDeed (ltmSkCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.18.9"⟩, ⟨"38.331", "5.3.5.18.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := reconfHeeds x ∧ rcfJudged x ltmSkCases []
  demands x := x.done = siDue x ltmSkCases
  respected := reconfAt [("ltm-ConfigNRDC", setupValue), ("ltm-SK-CounterConfigToAddModList", "2")] (reconfOn (carriesOut ("addition of an " ++ ltmSkEntry)) "2")
  broken := reconfAt [("ltm-ConfigNRDC", setupValue), ("ltm-SK-CounterConfigToAddModList", "2")] (reconfOn (discarding ltmSkEntry) "2") [reconfHas ltmSkEntry "2"]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmKeepsSkCounters.watch : Watch ltmKeepsSkCounters where read := rrcDeeds (ltmSkCases.map (·.1))

/-! ## The evaluation on L3 measurements -/

def ltmMeasures := meetsInRrc "evaluation of the LTM cell switch conditions based on L3 measurements"
/-- Fact: VarLTM-ExecutionConditionList has this entry, for this ltm-CandidateId, with these measIds in its l3-Conditions. -/
def ltmEntry (candidate : String) (measIds : List String) : Act := { verb := "stores the LTM execution condition", about := pack ({ name := candidate, fields := measIds.map ("l3-Conditions", ·) } : RrcMessage) }
def ltmEntries {l : List Act} (x : RrcDeed l) : List RrcMessage := (x.known.filter fun a => a.verb == (ltmEntry "" []).verb).map fun a => unpack a.about
/-- The event of a measId for a candidate; what the UE sees of it is a fact `condSeen`, for the cell of ltm-CandidatePCI, with the field `ltmNoMeas` if the VarMeasConfig of the measConfig of the MCG does not have the measId. -/
def ltmEvent (measId candidate : String) : String := resumeEntryOf ("LTM " ++ measId) candidate
def ltmNoMeas := "not in the VarMeasConfig of the MCG"
def ltmTakes (how : String) : Act := considering "the event of the measId, for the LTM candidate" how
def ltmSees (which : String) : SiCase := fun x => (ltmEntries x).any fun e => (e.all "l3-Conditions").any fun m => ltmEvent m e.name == reconfItem x &&
  (condEvents x).any fun v => v.name == reconfItem x && !v.has ltmNoMeas && ["condEventA3", "condEventA5"].any (v.says "condEventId") && condMet v which true
def ltmEventCases : List (Act × SiCase) := [(ltmTakes condYes, ltmSees "entry"), (ltmTakes condNo, ltmSees "leaving")]
/-- For each measId in the l3-Conditions of an entry of VarLTM-ExecutionConditionList that the VarMeasConfig of the measConfig of the MCG has too, with condEventA3 or condEventA5, the UE takes the event as fulfilled for the ltm-CandidateId when the cell of ltm-CandidatePCI meets its entry condition in all measurements after layer 3 filtering taken during timeToTrigger, and as not fulfilled when it meets the leaving condition in the same way. It takes it as one or the other in no other case. -/
abbrev ltmJudgesEvents : Rule (RrcDeed (ltmEventCases.map (·.1))) where
  sources := [⟨"38.331", "5.3.5.18.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after ltmMeasures ∧ siInCases x ltmEventCases
  demands x := x.done = siDue x ltmEventCases
  respected := upon ltmMeasures (reconfOn (ltmTakes condYes) (ltmEvent "5" "3")) [ltmEntry "3" ["5"], condSeen (ltmEvent "5" "3") [("condEventId", "condEventA3")] [("timeToTrigger", 100), ("entry", 100)]]
  broken := upon ltmMeasures (reconfOn (ltmTakes condYes) (ltmEvent "5" "3")) [ltmEntry "3" ["5"], condSeen (ltmEvent "5" "3") [("condEventId", "condEventA3")] [("timeToTrigger", 100), ("entry", 80)]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmJudgesEvents.watch : Watch ltmJudgesEvents where read := rrcDeeds (ltmEventCases.map (·.1))

/-- Kind for `reconfHas`: an event that the UE took as fulfilled before. -/
def ltmWasFulfilled := "fulfilled event of a measId for an LTM candidate"
def ltmFulfilled {l : List Act} (x : RrcDeed l) (event : String) : Bool := (x.is (reconfHas ltmWasFulfilled event) || x.didEarlier (reconfOn (ltmTakes condYes) event)) && !x.didEarlier (reconfOn (ltmTakes condNo) event)
/-- When the events of all measIds for an ltm-CandidateId are fulfilled, and only then, the UE performs the LTM cell switch of 5.3.5.18.6 for this candidate. -/
abbrev ltmTriggersSwitch : Rule (RrcDeed [actsAs "5.3.5.18.6"]) where
  sources := [⟨"38.331", "5.3.5.18.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.after ltmMeasures ∧ ((ltmEntries x).any fun e => e.name == reconfItem x) = true
  demands x := x.done = ((ltmEntries x).any fun e => e.name == reconfItem x && e.has "l3-Conditions" && (e.all "l3-Conditions").all fun m => ltmFulfilled x (ltmEvent m e.name))
  respected := siAfterDeeds (upon ltmMeasures (reconfOn (actsAs "5.3.5.18.6") "3") [ltmEntry "3" ["5", "6"], reconfHas ltmWasFulfilled (ltmEvent "5" "3")]) [reconfOn (ltmTakes condYes) (ltmEvent "6" "3")]
  broken := upon ltmMeasures (reconfOn (actsAs "5.3.5.18.6") "3") [ltmEntry "3" ["5", "6"], reconfHas ltmWasFulfilled (ltmEvent "5" "3")]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmTriggersSwitch.watch : Watch ltmTriggersSwitch where read := rrcDeeds [actsAs "5.3.5.18.6"]

/-! ## What the network configures -/

/-- The messages that carry an LTM configuration. -/
def ltmSendings : List Act := [submission rrcReconfiguration, submission "DLInformationTransferMRDC"]
/-- Fields of an LTM-Config: a candidate configuration in it contains an MCG configuration, or an SCG configuration. -/
def ltmWithMcg := "MCG configuration in ltm-CandidateConfig"
def ltmWithScg := "SCG configuration in ltm-CandidateConfig"
/-- In an ltm-Config for LTM on the SCG, which is the one of a message on SRB3 or inside another message on SRB1, the network puts no MCG configuration and no ltm-ServingCellNoSecurityChangeID. The LTM configuration in ltm-ConfigNRDC, which a message on SRB1 has for LTM on the SCG, contains the MCG configuration when it adds candidates. -/
abbrev ltmNetworkLimits : Rule (RrcDeed ltmSendings) where
  sources := [⟨"38.331", "5.3.5.18.1"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.done = true ∧ ((reconfSets x.sent "ltm-Config" && x.sent.says reconfLtmFor "SCG") || (reconfSets x.sent "ltm-ConfigNRDC" && x.sent.has (ltmOfNrDc "ltm-CandidateToAddModList"))) = true
  demands x := (!(reconfSets x.sent "ltm-Config" && x.sent.says reconfLtmFor "SCG") || (!x.sent.has ltmWithMcg && !x.sent.has ltmNoSecurity)) && (!(reconfSets x.sent "ltm-ConfigNRDC" && x.sent.has (ltmOfNrDc "ltm-CandidateToAddModList")) || x.sent.has (ltmOfNrDc ltmWithMcg)) = true
  respected := reconfSent [("ltm-ConfigNRDC", setupValue), ("ltm-CandidateToAddModList of ltm-ConfigNRDC", "1"), (ltmOfNrDc ltmWithMcg, present)] []
  broken := reconfSent [("ltm-Config", setupValue), (reconfLtmFor, "SCG"), (ltmNoSecurity, "1")] []
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmNetworkLimits.watch : Watch ltmNetworkLimits where read := rrcDeeds ltmSendings

/-- What the network may put in an LTM configuration: for the MCG, an SCG configuration and ltm-ServingCellNoSecurityChangeID; in ltm-ConfigNRDC, the latter. -/
def ltmOptional (m : RrcMessage) : Bool := (reconfSets m "ltm-Config" && m.says reconfLtmFor "MCG" && (m.has ltmWithScg || m.has ltmNoSecurity)) || (reconfSets m "ltm-ConfigNRDC" && m.has (ltmOfNrDc ltmNoSecurity))
/-- Two LTM configurations at a time: one for the MCG by ltm-Config, and one for the SCG, by ltm-Config or by ltm-ConfigNRDC, in this message or given before. -/
def ltmGiven (what : String) : Act := networkSees ("UE configured with " ++ what)
def ltmTwo {l : List Act} (x : RrcDeed l) : Bool := x.is (networkSees "UE in NR-DC") && ((reconfSets x.sent "ltm-Config" && x.sent.says reconfLtmFor "MCG") || x.is (ltmGiven "ltm-Config for the MCG")) &&
  ((reconfSets x.sent "ltm-Config" && x.sent.says reconfLtmFor "SCG") != reconfSets x.sent "ltm-ConfigNRDC" || (reconfSets x.sent "ltm-Config" && (x.is (ltmGiven "ltm-Config for the SCG") || x.is (ltmGiven "ltm-ConfigNRDC"))))
/-- The network may put an SCG configuration, ltm-ServingCellNoSecurityChangeID, or both, in an ltm-Config for LTM on the MCG, and ltm-ServingCellNoSecurityChangeID in ltm-ConfigNRDC. It may configure a UE in NR-DC at the same time with an ltm-Config for LTM on the MCG and, for LTM on the SCG, an ltm-Config or an ltm-ConfigNRDC. -/
abbrev ltmNetworkMay : Rule (RrcDeed ltmSendings) where
  sources := [⟨"38.331", "5.3.5.18.1"⟩]
  strength := .may
  actors := ["network"]
  applies x := (ltmOptional x.sent || ltmTwo x) = true
  demands x := x.done = true
  respected := reconfSent [("ltm-Config", setupValue), (reconfLtmFor, "MCG"), (ltmWithScg, present)] []
  broken := reconfSent [("ltm-Config", setupValue), (reconfLtmFor, "MCG"), (ltmNoSecurity, "1")] [] (done := false)
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ltmNetworkMay.watch : Watch ltmNetworkMay where read := rrcDeeds ltmSendings

def ltmNetworkLimits_with_ltmNetworkMay : Agree ltmNetworkLimits ltmNetworkMay :=
  ⟨reconfSent [("ltm-ConfigNRDC", setupValue), (ltmOfNrDc "ltm-CandidateToAddModList", "1"), (ltmOfNrDc ltmWithMcg, present), (ltmOfNrDc ltmNoSecurity, "2")] [], by decide +kernel⟩

/-! ## The subjects -/

/-- A UE gets two candidates for its MCG with execution conditions; another gets the LTM configuration of its SCG with sk-Counters; a third loses the one of its MCG. -/
def ltmConfigScenario : List Event := siCourse
  [reconfTurn (receivesRrc (reconfMsg [("ltm-Config", setupValue), (ltmNoReset, "4"), (ltmServingTa, "1"), ("ltm-CandidateToReleaseList", "1"), ("ltm-CandidateToAddModList", "2"), ("ltm-CandidateToAddModList", "3"), ("ltm-UE-MeasuredTA-ID of 3", "1"), ("ltm-ServingCellExecutionCondition", setupValue), ("l3-Conditions of ltm-ServingCellExecutionCondition", "2"), ("l1-Conditions of ltm-ServingCellExecutionCondition", "3")]))
     [asSecurityOn, reconfHas (ltmCandidate "MCG") "1", reconfHas (ltmCandidate "MCG") "2", ltmEvaluating "L3"] [ltmConfigCases, ltmCandidateCases] ["1", "2", "3", "4"] [(ltmVar ltmNoReset "MCG", "5")] ++
     reconfPlayed (receivesRrc (reconfMsg [("ltm-Config", setupValue), ("ltm-ServingCellExecutionCondition", setupValue), ("l3-Conditions of ltm-ServingCellExecutionCondition", "2"), ("l1-Conditions of ltm-ServingCellExecutionCondition", "3")])) [asSecurityOn, ltmEvaluating "L3"] ltmConditionCases ["2", "3"] [] [actsAs "5.3.5.18.1a" "LTM-Config of the MCG"] {},
   reconfTurn (receivesRrc (reconfMsg [("ltm-ConfigNRDC", setupValue), ("ltm-ConfigurationSCG", present), (ltmOfNrDc ltmNoSecurity, "2"), ("ltm-SK-CounterConfigToAddModList", "2"), ("ltm-SK-CounterConfigToReleaseList", "3")])) [asSecurityOn, reconfHas ltmSkEntry "3"] [ltmConfigCases, ltmSkCases] ["2", "3"],
   reconfTurn (receivesRrc (reconfMsg [("ltm-Config", releaseValue)])) [asSecurityOn, ltmConfigured "MCG", ltmConfigured "SCG"] [ltmReleaseCases] [] [(ltmVar ltmNoReset "MCG", "5"), (ltmVar ltmNoReset "SCG", "5")] [ltmRelease]]
def ltmConfigSubject : Subject where
  title := "The LTM configuration"
  members := [⟨ltmConfigures.watch⟩, ⟨ltmKeepsCandidates.watch⟩, ⟨ltmSetsConditions.watch⟩, ⟨ltmReleases.watch⟩, ⟨ltmKeepsSkCounters.watch⟩]
  scenario := ltmConfigScenario
  together := Or.inr (by decide +kernel)

/-- A UE finds the conditions of one of its two candidates fulfilled. -/
def ltmEvaluationScenario : List Event := siCourse
  [siPlain ltmMeasures [ltmEntry "2" ["5"], ltmEntry "3" ["6"], condSeen (ltmEvent "5" "2") [("condEventId", "condEventA3")] [("timeToTrigger", 100), ("entry", 120)], condSeen (ltmEvent "6" "3") [("condEventId", "condEventA5")] [("timeToTrigger", 100), ("leaving", 120)]]
     [reconfOn (ltmTakes condYes) (ltmEvent "5" "2"), reconfOn (ltmTakes condNo) (ltmEvent "6" "3"), reconfOn (actsAs "5.3.5.18.6") "2"] [reconfOn (ltmTakes condYes) (ltmEvent "6" "3"), reconfOn (actsAs "5.3.5.18.6") "3"]]
def ltmEvaluationSubject : Subject where
  title := "Evaluation of the LTM execution conditions"
  members := [⟨ltmJudgesEvents.watch⟩, ⟨ltmTriggersSwitch.watch⟩]
  scenario := ltmEvaluationScenario
  together := Or.inr (by decide +kernel)

/-- The network configures LTM on both cell groups of a UE in NR-DC. -/
def ltmNetworkScenario : List Event :=
  FiveG.Nas.story 1 "gNB" (aNetwork ++ knowing [networkSees "UE in NR-DC"] ++ uponCause (meetsInRrc "need to change the connection")
    [submitsRrc (reconfMsg [("ltm-Config", setupValue), (reconfLtmFor, "MCG"), ("ltm-CandidateToAddModList", "1"), ("ltm-ConfigNRDC", setupValue), (ltmOfNrDc "ltm-CandidateToAddModList", "1"), (ltmOfNrDc ltmWithMcg, present)])] ++ settling)
def ltmNetworkSubject : Subject where
  title := "What the network puts in an LTM configuration"
  members := [⟨ltmNetworkLimits.watch⟩, ⟨ltmNetworkMay.watch⟩]
  scenario := ltmNetworkScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrRrc
