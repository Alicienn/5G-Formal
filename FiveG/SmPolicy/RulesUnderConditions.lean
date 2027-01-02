import FiveG.SmPolicy.EnforcementWords

/-! PCC rules with times of activation and deactivation, PCC rules that share resources or priority, and PCC rules bound to the default QoS flow (29.512 4.2.6.2.7 to 4.2.6.2.10). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt entriesOf)
open FiveG.CommonData

/-! ## Conditioned PCC rules -/

/-- What the PCF may do, and when. -/
def rulesMayBeDeferredTable : List CommonDuty := [
  ⟨"controls at what time the state of a PCC rule changes", [[]]⟩,
  ⟨"sets, modifies or deletes the deferred times of an installed PCC rule", [[]]⟩,
  ⟨"uses the time zone of the UE to construct the deferred times", [["the time zone of the UE is available"]]⟩]

/-- The PCF may control at what time the state of a PCC rule changes, and may change an installed or active PCC rule by setting, changing or deleting its time of activation or deactivation. It may use the time zone of the UE, if it has it, to make these times. (`rulesMayBeDeferredTable`) -/
abbrev rulesMayBeDeferred : Rule (PolicyDeed "rules may be deferred") where
  sources := [⟨"29.512", "4.2.6.2.7"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled rulesMayBeDeferredTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "controls at what time the state of a PCC rule changes", told := [], done := true }
  broken := { nfType := "PCF", deed := "uses the time zone of the UE to construct the deferred times", told := [("the time zone of the UE is available", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rulesMayBeDeferred.watch : Watch rulesMayBeDeferred where read := policyDeeds "rules may be deferred"

/-- What a value has, and when. -/
def deferredRuleHasItsConditionTable : List PolicyContent := [
  ⟨"PccRule", ["the PCF defers the activation or deactivation of the PCC rule", (notSo "the reference was supplied before")], [(["refCondData"], "")]⟩,
  ⟨"ConditionData", ["it is the condition of a PCC rule or a session rule with a deferred time", (notSo "the attributes were supplied before")], [(["activationTime"], ""), (["deactivationTime"], "")]⟩]
example : contentsExist deferredRuleHasItsConditionTable = true := by decide +kernel

/-- A PCC rule with a deferred time refers in `refCondData` to its condition data, and this data has an activation time, a deactivation time or both. To set such a time for a rule that has none, the PCF gives the rule this reference too. (`deferredRuleHasItsConditionTable`) -/
abbrev deferredRuleHasItsCondition : Rule (CommonValue "deferred rule has its condition") where
  sources := [⟨"29.512", "4.2.6.2.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn deferredRuleHasItsConditionTable x).isEmpty
  demands x := hasContents deferredRuleHasItsConditionTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refCondData\":\"k1\"}", told := [("the PCF defers the activation or deactivation of the PCC rule", true), ("the reference was supplied before", false)] }
  broken := { type := "ConditionData", value := readJson "{\"condId\":\"k1\"}", told := [("it is the condition of a PCC rule or a session rule with a deferred time", true), ("the attributes were supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deferredRuleHasItsCondition.watch : Watch deferredRuleHasItsCondition where read := valuesInMessages policyBook "deferred rule has its condition"

/-- The state of a rule at a time, when it has a time of activation, of deactivation, or both, in seconds: that of the last of these times to come; before the first of them, the contrary of what this one brings. `none` without a time, or when both are the same. -/
def stateAt (activation deactivation : Option Nat) (now : Nat) : Option String := match activation, deactivation with
  | some a, none => some (if a ≤ now then "active" else "inactive")
  | none, some d => some (if d ≤ now then "inactive" else "active")
  | some a, some d => if a < d then some (if a ≤ now && now < d then "active" else "inactive") else if d < a then some (if d ≤ now && now < a then "inactive" else "active") else none
  | none, none => none
example : [stateAt (some 10) none 9, stateAt (some 10) none 10, stateAt none (some 10) 9, stateAt none (some 10) 11, stateAt (some 10) (some 20) 5, stateAt (some 10) (some 20) 15, stateAt (some 10) (some 20) 25, stateAt (some 20) (some 10) 5, stateAt (some 20) (some 10) 15, stateAt (some 20) (some 10) 25, stateAt (some 10) (some 10) 15]
  = [some "inactive", some "active", some "active", some "inactive", some "inactive", some "active", some "inactive", some "active", some "inactive", some "active", none] := by decide +kernel
/-- The state that a deferred rule has to be in, from the times that the SMF knows. -/
def dueState {a : String} (x : PolicyDeed a) : Option String := ((x.knows "time now").head?.bind numberOf).bind fun now => stateAt ((x.knows "activationTime").head?.bind numberOf) ((x.knows "deactivationTime").head?.bind numberOf) now

/-- The SMF holds a conditioned PCC rule in the state that its times call for (`stateAt`). With an activation time alone, it is inactive until then and active from then on, at once if this time is past. With a deactivation time alone, it is active until then and inactive from then on. With both, the two changes come one after the other in the order of their times: active only between them when the activation comes first, inactive only between them when the deactivation comes first; when both are past, the later one counts. Equal times are an error and have no state. `about`: active or inactive; `done`: whether the rule is in this state; the times are in seconds. -/
abbrev deferredRuleHasItsState : Rule (PolicyDeed "deferred rule has its state") where
  sources := [⟨"29.512", "4.2.6.2.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.deed == "holds the conditioned PCC rule in this state" && ["active", "inactive"].contains x.about && (dueState x).isSome
  demands x := x.done == (dueState x == some x.about)
  respected := { nfType := "SMF", deed := "holds the conditioned PCC rule in this state", about := "active", told := [], known := [("time now", "150"), ("activationTime", "100"), ("deactivationTime", "200")], done := true }
  broken := { nfType := "SMF", deed := "holds the conditioned PCC rule in this state", about := "active", told := [], known := [("time now", "250"), ("activationTime", "100"), ("deactivationTime", "200")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deferredRuleHasItsState.watch : Watch deferredRuleHasItsState where read := policyDeeds "deferred rule has its state"

/-- What a value has, and when. -/
def deferredTimesAreDeletedWithTheirReferenceTable : List PolicyContent := [
  ⟨"PccRule", ["the PCF deletes the deferred times of the PCC rule"], [(["refCondData"], "null")]⟩]
example : contentsExist deferredTimesAreDeletedWithTheirReferenceTable = true := by decide +kernel

/-- To take the deferred times of a PCC rule away, the PCF sets its `refCondData` to null. (`deferredTimesAreDeletedWithTheirReferenceTable`) -/
abbrev deferredTimesAreDeletedWithTheirReference : Rule (CommonValue "deferred times are deleted with their reference") where
  sources := [⟨"29.512", "4.2.6.2.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn deferredTimesAreDeletedWithTheirReferenceTable x).isEmpty
  demands x := hasContents deferredTimesAreDeletedWithTheirReferenceTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refCondData\":null}", told := [("the PCF deletes the deferred times of the PCC rule", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [("the PCF deletes the deferred times of the PCC rule", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deferredTimesAreDeletedWithTheirReference.watch : Watch deferredTimesAreDeletedWithTheirReference where read := valuesInMessages policyBook "deferred times are deleted with their reference"

/-- What the PCF may do, and when. -/
def deferredTimesMayBeChangedInTwoWaysTable : List CommonDuty := [
  ⟨"replaces the condition data of the PCC rule by a reference to other condition data", [["the PCF modifies the deferred times of the PCC rule"]]⟩,
  ⟨"updates the condition data to which the PCC rule refers", [["the PCF modifies the deferred times of the PCC rule"]]⟩,
  ⟨"deletes the condition data to which the PCC rule referred", [["the PCF deletes the deferred times of the PCC rule", (notSo "another PCC rule refers to the condition data")]]⟩]

/-- To change deferred times, the PCF may give the rule a reference to other condition data, which it provides if it did not before, or may update the condition data to which the rule refers: add a time, change one, or delete one of the two. After the deletion of the times of a rule, it may delete the condition data too, if no other PCC rule refers to it. (`deferredTimesMayBeChangedInTwoWaysTable`) -/
abbrev deferredTimesMayBeChangedInTwoWays : Rule (PolicyDeed "deferred times may be changed in two ways") where
  sources := [⟨"29.512", "4.2.6.2.7"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled deferredTimesMayBeChangedInTwoWaysTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "replaces the condition data of the PCC rule by a reference to other condition data", told := [("the PCF modifies the deferred times of the PCC rule", true)], done := true }
  broken := { nfType := "PCF", deed := "deletes the condition data to which the PCC rule referred", told := [("the PCF deletes the deferred times of the PCC rule", true), ("another PCC rule refers to the condition data", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deferredTimesMayBeChangedInTwoWays.watch : Watch deferredTimesMayBeChangedInTwoWays where read := policyDeeds "deferred times may be changed in two ways"

/-- What the PCF does not do, and when. -/
def sharedConditionIsNotDeletedTable : List CommonDuty := [
  ⟨"deletes the condition data to which the PCC rule referred", [["another PCC rule refers to the condition data"]]⟩]

/-- The PCF does not delete condition data, when it takes the deferred times of a PCC rule away, while another PCC rule refers to this data. (`sharedConditionIsNotDeletedTable`) -/
abbrev sharedConditionIsNotDeleted : Rule (PolicyDeed "shared condition is not deleted") where
  sources := [⟨"29.512", "4.2.6.2.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sharedConditionIsNotDeletedTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "deletes the condition data to which the PCC rule referred", told := [("another PCC rule refers to the condition data", true)], done := false }
  broken := { nfType := "PCF", deed := "deletes the condition data to which the PCC rule referred", told := [("another PCC rule refers to the condition data", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedConditionIsNotDeleted.watch : Watch sharedConditionIsNotDeleted where read := policyDeeds "shared condition is not deleted"

/-- What the SMF does not do, and when. -/
def deferredRulesAreOnTheDefaultFlowTable : List CommonDuty := [
  ⟨"binds the PCC rule to this QoS flow", [["the PCC rule has condition data with a deferred time", (notSo "the QoS flow is associated with a default QoS rule that allows all uplink packets")]]⟩,
  ⟨"applies a change of the QoS profile or QoS rule that starts signalling to the access network or the UE", [["the PCC rule has condition data with a deferred time"]]⟩]

/-- A PCC rule with a deferred time is bound only to a QoS flow of a default QoS rule that allows all uplink packets, and no change of the QoS profile or of the QoS rule that would start signalling to the access network or the UE is applied in it. (`deferredRulesAreOnTheDefaultFlowTable`) -/
abbrev deferredRulesAreOnTheDefaultFlow : Rule (PolicyDeed "deferred rules are on the default flow") where
  sources := [⟨"29.512", "4.2.6.2.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled deferredRulesAreOnTheDefaultFlowTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "binds the PCC rule to this QoS flow", told := [("the PCC rule has condition data with a deferred time", true), ("the QoS flow is associated with a default QoS rule that allows all uplink packets", false)], done := false }
  broken := { nfType := "SMF", deed := "applies a change of the QoS profile or QoS rule that starts signalling to the access network or the UE", told := [("the PCC rule has condition data with a deferred time", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deferredRulesAreOnTheDefaultFlow.watch : Watch deferredRulesAreOnTheDefaultFlow where read := policyDeeds "deferred rules are on the default flow"

/-! ## Sharing of resources -/

/-- What the PCF or the SMF may do, and when. -/
def sharingMayBeAskedForTable : List CommonDuty := [
  ⟨"indicates that resources should be reserved in common for a set of PCC rules", [[(feature "ResShare")]]⟩,
  ⟨"uses the highest maximum bit rate of the PCC rules that share resources for the QoS flow", [[(feature "ResShare"), "the PCC rules are bound to the same QoS flow and have the same value of a sharing key"]]⟩,
  ⟨"adjusts the sharing of the remaining PCC rules", [[(feature "ResShare"), "the PCF changed a sharing key of a PCC rule that shares resources"]]⟩]

/-- With the feature ResShare, the PCF may indicate that the SMF should reserve resources in common for a set of PCC rules. The SMF may use the highest maximum bit rate of these rules for the QoS flow, and may adjust the sharing of the remaining rules when a sharing key changes. (`sharingMayBeAskedForTable`) -/
abbrev sharingMayBeAskedFor : Rule (PolicyDeed "sharing may be asked for") where
  sources := [⟨"29.512", "4.2.6.2.8"⟩]
  strength := .may
  actors := ["PCF", "SMF"]
  applies x := x.isNf ["PCF", "SMF"] && x.isCalled sharingMayBeAskedForTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "indicates that resources should be reserved in common for a set of PCC rules", told := [(feature "ResShare", true)], done := true }
  broken := { nfType := "PCF", deed := "adjusts the sharing of the remaining PCC rules", told := [(feature "ResShare", true), ("the PCF changed a sharing key of a PCC rule that shares resources", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharingMayBeAskedFor.watch : Watch sharingMayBeAskedFor where read := policyDeeds "sharing may be asked for"

/-- What the PCF does not do, and when. -/
def sharingNeedsItsFeatureTable : List CommonDuty := [
  ⟨"indicates that resources should be reserved in common for a set of PCC rules", [[(notSo (feature "ResShare"))]]⟩]

/-- The sharing of resources is asked for only when the feature ResShare is in use. (`sharingNeedsItsFeatureTable`) -/
abbrev sharingNeedsItsFeature : Rule (PolicyDeed "sharing needs its feature") where
  sources := [⟨"29.512", "4.2.6.2.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sharingNeedsItsFeatureTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "indicates that resources should be reserved in common for a set of PCC rules", told := [(feature "ResShare", false)], done := false }
  broken := { nfType := "PCF", deed := "indicates that resources should be reserved in common for a set of PCC rules", told := [(feature "ResShare", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharingNeedsItsFeature.watch : Watch sharingNeedsItsFeature where read := policyDeeds "sharing needs its feature"

/-- What a value has, and when. -/
def sharingHasItsKeyTable : List PolicyContent := [
  ⟨"QosData", [(feature "ResShare"), "the PCF indicates that its PCC rules may share resources", (notSo "the sharing key was supplied before")], [(["sharingKeyDl"], ""), (["sharingKeyUl"], "")]⟩]
example : contentsExist sharingHasItsKeyTable = true := by decide +kernel

/-- To indicate that a PCC rule may share resources with others of its QoS flow, the PCF gives `sharingKeyDl`, `sharingKeyUl` or both in the QoS data to which the rule refers. (`sharingHasItsKeyTable`) -/
abbrev sharingHasItsKey : Rule (CommonValue "sharing has its key") where
  sources := [⟨"29.512", "4.2.6.2.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn sharingHasItsKeyTable x).isEmpty
  demands x := hasContents sharingHasItsKeyTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"sharingKeyDl\":\"x\"}", told := [(feature "ResShare", true), ("the PCF indicates that its PCC rules may share resources", true), ("the sharing key was supplied before", false)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\"}", told := [(feature "ResShare", true), ("the PCF indicates that its PCC rules may share resources", true), ("the sharing key was supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharingHasItsKey.watch : Watch sharingHasItsKey where read := valuesInMessages policyBook "sharing has its key"

/-- What the SMF does, and when. -/
def equalKeysShareResourcesTable : List CommonDuty := [
  ⟨"applies resource sharing to the PCC rules", [[(feature "ResShare"), "at least two PCC rules bound to the same QoS flow have the same sharingKeyDl or sharingKeyUl"]]⟩,
  ⟨"polices the PCC rule by its own maximum bit rate", [[(feature "ResShare"), "the PCC rules are bound to the same QoS flow and have the same value of a sharing key"]]⟩]

/-- The SMF applies resource sharing when at least two PCC rules bound to the same QoS flow have the same value in `sharingKeyDl` or in `sharingKeyUl`. Each PCC rule stays under the policing of its own maximum bit rate. (`equalKeysShareResourcesTable`) -/
abbrev equalKeysShareResources : Rule (PolicyDeed "equal keys share resources") where
  sources := [⟨"29.512", "4.2.6.2.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled equalKeysShareResourcesTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "applies resource sharing to the PCC rules", told := [(feature "ResShare", true), ("at least two PCC rules bound to the same QoS flow have the same sharingKeyDl or sharingKeyUl", true)], done := true }
  broken := { nfType := "SMF", deed := "polices the PCC rule by its own maximum bit rate", told := [(feature "ResShare", true), ("the PCC rules are bound to the same QoS flow and have the same value of a sharing key", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def equalKeysShareResources.watch : Watch equalKeysShareResources where read := policyDeeds "equal keys share resources"

/-- The numbers that the node knows under this name. -/
def numbersOf {a : String} (x : PolicyDeed a) (name : String) : List Nat := (x.knows name).filterMap numberOf
/-- The greatest of the numbers, 0 for none. -/
def greatest (l : List Nat) : Nat := l.foldl max 0

/-- For PCC rules bound to the same QoS flow with the same sharing key, the SMF takes the highest of their guaranteed bit rates as the input for the common rate of the flow. It does this for each direction apart, so that the two rates may come from different rules. `about`: uplink or downlink; `guaranteed bit rate of a PCC rule` and `input for the common rate`, in this direction and in one unit. -/
abbrev sharedRateIsTheHighest : Rule (PolicyDeed "shared rate is the highest") where
  sources := [⟨"29.512", "4.2.6.2.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.deed == "computes the common guaranteed bit rate of the PCC rules" && x.holds [feature "ResShare", "the PCC rules are bound to the same QoS flow and have the same value of a sharing key"] && !(numbersOf x "guaranteed bit rate of a PCC rule").isEmpty
  demands x := x.done && numbersOf x "input for the common rate" == [greatest (numbersOf x "guaranteed bit rate of a PCC rule")]
  respected := { nfType := "SMF", deed := "computes the common guaranteed bit rate of the PCC rules", about := "uplink", told := [(feature "ResShare", true), ("the PCC rules are bound to the same QoS flow and have the same value of a sharing key", true)], known := [("guaranteed bit rate of a PCC rule", "100"), ("guaranteed bit rate of a PCC rule", "300"), ("input for the common rate", "300")], done := true }
  broken := { nfType := "SMF", deed := "computes the common guaranteed bit rate of the PCC rules", about := "downlink", told := [(feature "ResShare", true), ("the PCC rules are bound to the same QoS flow and have the same value of a sharing key", true)], known := [("guaranteed bit rate of a PCC rule", "100"), ("guaranteed bit rate of a PCC rule", "300"), ("input for the common rate", "400")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedRateIsTheHighest.watch : Watch sharedRateIsTheHighest where read := policyDeeds "shared rate is the highest"

/-! ## Sharing of priority -/

/-- What the PCF may do, and when. -/
def suggestedPreemptionMayCountTable : List CommonDuty := [
  ⟨"takes the suggested pre-emption capability and vulnerability into account", [["the AF indicated that priority sharing is allowed for the service", "the AF provided suggested pre-emption values"]]⟩]

/-- When the PCF determines the pre-emption capability and vulnerability of a PCC rule for a service of an AF that allows priority sharing, it may take the values suggested by the AF into account. (`suggestedPreemptionMayCountTable`) -/
abbrev suggestedPreemptionMayCount : Rule (PolicyDeed "suggested preemption may count") where
  sources := [⟨"29.512", "4.2.6.2.9"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled suggestedPreemptionMayCountTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "takes the suggested pre-emption capability and vulnerability into account", told := [("the AF indicated that priority sharing is allowed for the service", true), ("the AF provided suggested pre-emption values", true)], done := true }
  broken := { nfType := "PCF", deed := "takes the suggested pre-emption capability and vulnerability into account", told := [("the AF indicated that priority sharing is allowed for the service", true), ("the AF provided suggested pre-emption values", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def suggestedPreemptionMayCount.watch : Watch suggestedPreemptionMayCount where read := policyDeeds "suggested preemption may count"

/-- The ARP that PCC rules share: the lowest priority level, pre-emption capability if one of them has it, pre-emption vulnerability if all of them have it. -/
def sharedArp (l : List Json) : Nat × String × String :=
  ((l.filterMap fun j => numberOf (textIn j "priorityLevel")).foldl min 15, (if l.any (textIn · "preemptCap" == "MAY_PREEMPT") then "MAY_PREEMPT" else "NOT_PREEMPT"), if l.all (textIn · "preemptVuln" == "PREEMPTABLE") then "PREEMPTABLE" else "NOT_PREEMPTABLE")
def arpParts (j : Json) : Option (Nat × String × String) := (numberOf (textIn j "priorityLevel")).map (·, textIn j "preemptCap", textIn j "preemptVuln")

/-- For PCC rules of the same PDU session with the same 5QI and priority sharing enabled, the PCF derives one ARP (`sharedArp`): the lowest of their priority levels, pre-emption capability if any of them has it, pre-emption vulnerability only if all of them have it. It does this again when the 5QI or the ARP of one of them changes, and provisions the rules with the result. `ARP of a PCC rule`: each one as first derived; `shared ARP`: the one given. -/
abbrev sharedPriorityIsDerived : Rule (PolicyDeed "shared priority is derived") where
  sources := [⟨"29.512", "4.2.6.2.9"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.deed == "gives the PCC rules that share priority their ARP" && x.holds ["the PCC rules are of the same PDU session, have the same 5QI and have priority sharing enabled"] && !(x.knows "ARP of a PCC rule").isEmpty
  demands x := x.done && (x.knows "shared ARP").any fun s => arpParts (readJson s) == some (sharedArp ((x.knows "ARP of a PCC rule").map readJson))
  respected := { nfType := "PCF", deed := "gives the PCC rules that share priority their ARP", told := [("the PCC rules are of the same PDU session, have the same 5QI and have priority sharing enabled", true)], known := [("ARP of a PCC rule", "{\"priorityLevel\":5,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}"), ("ARP of a PCC rule", "{\"priorityLevel\":9,\"preemptCap\":\"MAY_PREEMPT\",\"preemptVuln\":\"NOT_PREEMPTABLE\"}"), ("shared ARP", "{\"priorityLevel\":5,\"preemptCap\":\"MAY_PREEMPT\",\"preemptVuln\":\"NOT_PREEMPTABLE\"}")], done := true }
  broken := { nfType := "PCF", deed := "gives the PCC rules that share priority their ARP", told := [("the PCC rules are of the same PDU session, have the same 5QI and have priority sharing enabled", true)], known := [("ARP of a PCC rule", "{\"priorityLevel\":5,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}"), ("ARP of a PCC rule", "{\"priorityLevel\":9,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}"), ("shared ARP", "{\"priorityLevel\":9,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedPriorityIsDerived.watch : Watch sharedPriorityIsDerived where read := policyDeeds "shared priority is derived"

/-- What the PCF does, and when. -/
def failedReservationsAreCheckedTable : List CommonDuty := [
  ⟨"checks whether pre-emption control applies", [["the SMF reported that the PCC rule failed because resources could not be reserved", "the PCF supports the feature MCPTT-Preemption"]]⟩,
  ⟨"checks the pre-emption capability of the derived PCC rule", [["the SMF reported that the PCC rule failed because resources could not be reserved", "the PCF supports the feature MCPTT-Preemption", "pre-emption control applies"]]⟩,
  ⟨"stores the derived ARP and the priority sharing indicator of the PCC rules", [["the AF indicated that priority sharing is allowed for the service"]]⟩]

/-- When the SMF reports that the provisioning or the modification of a PCC rule failed because resources could not be reserved, a PCF with the feature MCPTT-Preemption checks whether pre-emption control applies by what the AF gave for it, and if it does, checks the PCC rule as derived before the sharing of priority. It stores the ARP and the priority sharing indicator of the derived rules for this later use. (`failedReservationsAreCheckedTable`) -/
abbrev failedReservationsAreChecked : Rule (PolicyDeed "failed reservations are checked") where
  sources := [⟨"29.512", "4.2.6.2.9"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled failedReservationsAreCheckedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "checks whether pre-emption control applies", told := [("the SMF reported that the PCC rule failed because resources could not be reserved", true), ("the PCF supports the feature MCPTT-Preemption", true)], done := true }
  broken := { nfType := "PCF", deed := "stores the derived ARP and the priority sharing indicator of the PCC rules", told := [("the AF indicated that priority sharing is allowed for the service", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedReservationsAreChecked.watch : Watch failedReservationsAreChecked where read := policyDeeds "failed reservations are checked"

/-- An active PCC rule that applied priority sharing, as the PCF knows it: its name, its priority level, whether it has the pre-emption vulnerability, and whether it matches the condition that the AF gave for pre-emption control.
From: 29.512 4.2.6.2.9 -/
structure SharingRule where
  name : String
  level : Nat
  vulnerable : Bool
  matched : Bool
def readSharingRule (s : String) : SharingRule := let j := readJson s; ⟨textIn j "name", (numberOf (textIn j "level")).getD 0, textIn j "vulnerable" == "true", textIn j "matches" == "true"⟩
/-- The PCC rules one of which is removed for a failed rule with this priority level. Only vulnerable rules count. If some have a higher level, which is a lower priority: those with the highest level, or those of them that match the condition of the AF when there are several. If none has, but some have the same level: those of them that match the condition. -/
def chosenForRemoval (l : List SharingRule) (level : Nat) : List String :=
  let open_ := l.filter (·.vulnerable); let above := open_.filter fun r => level < r.level; let last := above.filter fun r => r.level == greatest (above.map (·.level))
  (if last.length == 1 then last else if !last.isEmpty then last.filter (·.matched) else open_.filter fun r => r.level == level && r.matched).map (·.name)
example : let r (n : String) (l : Nat) (v m : Bool) : SharingRule := ⟨n, l, v, m⟩
  [chosenForRemoval [r "a" 9 true false, r "b" 3 true false] 5, chosenForRemoval [r "a" 9 true false, r "b" 7 true true] 5, chosenForRemoval [r "a" 9 true false, r "b" 9 true true] 5, chosenForRemoval [r "a" 5 true true, r "b" 2 true true] 5, chosenForRemoval [r "a" 9 false true, r "b" 2 true true] 5]
    = [["a"], ["a"], ["b"], ["a"], []] := by decide +kernel
/-- What the PCF has to remove for the failed rule, from what it knows. -/
def removalFor {a : String} (x : PolicyDeed a) : List String := chosenForRemoval ((x.knows "active PCC rule that shares priority").map readSharingRule) ((x.knows "priority level of the failed PCC rule").head?.bind numberOf |>.getD 0)

/-- When pre-emption control applies to a failed PCC rule that has the pre-emption capability, the PCF looks at the active PCC rules that applied priority sharing and have the pre-emption vulnerability (`chosenForRemoval`). If one has a higher priority level than the failed rule, which is a lower priority, it removes this one; if several have, the one with the highest level; if several have this same highest level, the one that matches the pre-emption control information of the AF. If none has a higher level but some have the same, it removes the one that matches. It removes no other for this purpose. `about`: the rule; `done`: whether it is removed. -/
abbrev preemptionTakesTheRightRule : Rule (PolicyDeed "preemption takes the right rule") where
  sources := [⟨"29.512", "4.2.6.2.9"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.holds ["the SMF reported that the PCC rule failed because resources could not be reserved", "the PCF supports the feature MCPTT-Preemption", "pre-emption control applies"] && x.holds ["the derived PCC rule has the pre-emption capability"] && x.deed == "removes this PCC rule to make room for the failed one" && !(x.knows "priority level of the failed PCC rule").isEmpty && ((removalFor x).length ≤ 1 || !(removalFor x).contains x.about)
  demands x := x.done == (removalFor x).contains x.about
  respected := { nfType := "PCF", deed := "removes this PCC rule to make room for the failed one", about := "r1", told := [("the SMF reported that the PCC rule failed because resources could not be reserved", true), ("the PCF supports the feature MCPTT-Preemption", true), ("pre-emption control applies", true), ("the derived PCC rule has the pre-emption capability", true)], known := [("active PCC rule that shares priority", "{\"name\":\"r1\",\"level\":9,\"vulnerable\":true,\"matches\":false}"), ("active PCC rule that shares priority", "{\"name\":\"r2\",\"level\":7,\"vulnerable\":true,\"matches\":false}"), ("priority level of the failed PCC rule", "5")], done := true }
  broken := { nfType := "PCF", deed := "removes this PCC rule to make room for the failed one", about := "r2", told := [("the SMF reported that the PCC rule failed because resources could not be reserved", true), ("the PCF supports the feature MCPTT-Preemption", true), ("pre-emption control applies", true), ("the derived PCC rule has the pre-emption capability", true)], known := [("active PCC rule that shares priority", "{\"name\":\"r1\",\"level\":9,\"vulnerable\":true,\"matches\":false}"), ("active PCC rule that shares priority", "{\"name\":\"r2\",\"level\":7,\"vulnerable\":true,\"matches\":false}"), ("priority level of the failed PCC rule", "5")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def preemptionTakesTheRightRule.watch : Watch preemptionTakesTheRightRule where read := policyDeeds "preemption takes the right rule"

/-- When pre-emption control applies to a failed PCC rule, the PCF tells the AF that the resource allocation failed if this rule has no pre-emption capability, if no active PCC rule that shares priority has the pre-emption vulnerability, or if none of those that have it is to be removed by the priority levels and the condition of the AF. -/
abbrev failureWithoutPreemptionGoesToTheAf : Rule (PolicyDeed "failure without preemption goes to the af") where
  sources := [⟨"29.512", "4.2.6.2.9"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.holds ["the SMF reported that the PCC rule failed because resources could not be reserved", "the PCF supports the feature MCPTT-Preemption", "pre-emption control applies"] && x.deed == "tells the AF that the resource allocation failed for the PCC rule" && !(x.knows "priority level of the failed PCC rule").isEmpty && (x.told.contains ("the derived PCC rule has the pre-emption capability", false) || (x.holds ["the derived PCC rule has the pre-emption capability"] && (removalFor x).isEmpty))
  demands x := x.done
  respected := { nfType := "PCF", deed := "tells the AF that the resource allocation failed for the PCC rule", told := [("the SMF reported that the PCC rule failed because resources could not be reserved", true), ("the PCF supports the feature MCPTT-Preemption", true), ("pre-emption control applies", true), ("the derived PCC rule has the pre-emption capability", false)], known := [("active PCC rule that shares priority", "{\"name\":\"r1\",\"level\":9,\"vulnerable\":true,\"matches\":false}"), ("active PCC rule that shares priority", "{\"name\":\"r2\",\"level\":7,\"vulnerable\":true,\"matches\":false}"), ("priority level of the failed PCC rule", "5")], done := true }
  broken := { nfType := "PCF", deed := "tells the AF that the resource allocation failed for the PCC rule", told := [("the SMF reported that the PCC rule failed because resources could not be reserved", true), ("the PCF supports the feature MCPTT-Preemption", true), ("pre-emption control applies", true), ("the derived PCC rule has the pre-emption capability", true)], known := [("active PCC rule that shares priority", "{\"name\":\"r1\",\"level\":9,\"vulnerable\":false,\"matches\":false}"), ("priority level of the failed PCC rule", "5")], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failureWithoutPreemptionGoesToTheAf.watch : Watch failureWithoutPreemptionGoesToTheAf where read := policyDeeds "failure without preemption goes to the af"

/-- What the PCF does, and when. -/
def failedRuleIsTriedAgainTable : List CommonDuty := [
  ⟨"tries the provisioning or modification of the failed PCC rule again", [["the SMF reported that the PCC rule failed because resources could not be reserved", "the PCF supports the feature MCPTT-Preemption", "pre-emption control applies", "the derived PCC rule has the pre-emption capability", "the PCF removed a PCC rule with a higher priority level for it"]]⟩]

/-- After the PCF removed a PCC rule of a higher priority level than that of the failed rule, it tries the provisioning or the modification of the failed rule again. (`failedRuleIsTriedAgainTable`) -/
abbrev failedRuleIsTriedAgain : Rule (PolicyDeed "failed rule is tried again") where
  sources := [⟨"29.512", "4.2.6.2.9"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled failedRuleIsTriedAgainTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "tries the provisioning or modification of the failed PCC rule again", told := [("the SMF reported that the PCC rule failed because resources could not be reserved", true), ("the PCF supports the feature MCPTT-Preemption", true), ("pre-emption control applies", true), ("the derived PCC rule has the pre-emption capability", true), ("the PCF removed a PCC rule with a higher priority level for it", true)], done := true }
  broken := { nfType := "PCF", deed := "tries the provisioning or modification of the failed PCC rule again", told := [("the SMF reported that the PCC rule failed because resources could not be reserved", true), ("the PCF supports the feature MCPTT-Preemption", true), ("pre-emption control applies", true), ("the derived PCC rule has the pre-emption capability", true), ("the PCF removed a PCC rule with a higher priority level for it", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def failedRuleIsTriedAgain.watch : Watch failedRuleIsTriedAgain where read := policyDeeds "failed rule is tried again"

/-! ## PCC rules bound to the default QoS flow -/

/-- What the PCF may do, and when. -/
def bindingToTheDefaultMayBeAskedForTable : List CommonDuty := [
  ⟨"indicates that a PCC rule is bound to the default QoS flow", [[]]⟩]

/-- The PCF may indicate that a PCC rule is bound to the default QoS flow and stays there. (`bindingToTheDefaultMayBeAskedForTable`) -/
abbrev bindingToTheDefaultMayBeAskedFor : Rule (PolicyDeed "binding to the default may be asked for") where
  sources := [⟨"29.512", "4.2.6.2.10"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled bindingToTheDefaultMayBeAskedForTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "indicates that a PCC rule is bound to the default QoS flow", told := [], done := true }
  broken := { nfType := "PCF", deed := "indicates that a PCC rule is bound to the default QoS flow", told := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindingToTheDefaultMayBeAskedFor.watch : Watch bindingToTheDefaultMayBeAskedFor where read := policyDeeds "binding to the default may be asked for"

/-- What a value has, and when. -/
def bindingToTheDefaultIsSaidTable : List PolicyContent := [
  ⟨"QosData", ["the PCF has the PCC rule bound to the default QoS flow", (notSo "defQosFlowIndication was supplied before as true")], [(["defQosFlowIndication"], "true")]⟩,
  ⟨"QosData", ["the PCF ends the binding of the PCC rule to the default QoS flow"], [(["defQosFlowIndication"], "false")]⟩]
example : contentsExist bindingToTheDefaultIsSaidTable = true := by decide +kernel

/-- To have a PCC rule bound to the default QoS flow, from the start or later, the PCF sets `defQosFlowIndication` to true in its QoS data; to end this binding, it sets it to false. (`bindingToTheDefaultIsSaidTable`) -/
abbrev bindingToTheDefaultIsSaid : Rule (CommonValue "binding to the default is said") where
  sources := [⟨"29.512", "4.2.6.2.10"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn bindingToTheDefaultIsSaidTable x).isEmpty
  demands x := hasContents bindingToTheDefaultIsSaidTable x
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"defQosFlowIndication\":true}", told := [("the PCF has the PCC rule bound to the default QoS flow", true), ("defQosFlowIndication was supplied before as true", false)] }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\"}", told := [("the PCF ends the binding of the PCC rule to the default QoS flow", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def bindingToTheDefaultIsSaid.watch : Watch bindingToTheDefaultIsSaid where read := valuesInMessages policyBook "binding to the default is said"

/-- What the SMF does, and when. -/
def defaultBindingIsFollowedTable : List CommonDuty := [
  ⟨"binds the PCC rule to the default QoS flow", [["defQosFlowIndication is true in the QoS data of the PCC rule"]]⟩,
  ⟨"evaluates the full QoS information of the QoS data", [["the PCC rule was bound to the default QoS flow by defQosFlowIndication", "the PCF sets defQosFlowIndication to false"]]⟩,
  ⟨"follows the enforcement of 29.512 4.2.6.2.3 for the PCC rule", [["the PCC rule was bound to the default QoS flow by defQosFlowIndication", "the PCF sets defQosFlowIndication to false"]]⟩]

/-- With `defQosFlowIndication` true, the SMF binds the PCC rule to the default QoS flow, until the rule is removed or the PCF sets the attribute to false. In this last case it evaluates the full QoS information of the QoS data and follows the enforcement of authorized QoS of 4.2.6.2.3. (`defaultBindingIsFollowedTable`) -/
abbrev defaultBindingIsFollowed : Rule (PolicyDeed "default binding is followed") where
  sources := [⟨"29.512", "4.2.6.2.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled defaultBindingIsFollowedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "binds the PCC rule to the default QoS flow", told := [("defQosFlowIndication is true in the QoS data of the PCC rule", true)], done := true }
  broken := { nfType := "SMF", deed := "follows the enforcement of 29.512 4.2.6.2.3 for the PCC rule", told := [("the PCC rule was bound to the default QoS flow by defQosFlowIndication", true), ("the PCF sets defQosFlowIndication to false", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultBindingIsFollowed.watch : Watch defaultBindingIsFollowed where read := policyDeeds "default binding is followed"

/-- What the SMF does not do, and when. -/
def defaultBindingIgnoresTheRestTable : List CommonDuty := [
  ⟨"uses the other attributes of the QoS data for the PCC rule", [["defQosFlowIndication is true in the QoS data of the PCC rule"]]⟩,
  ⟨"ends the binding of the PCC rule to the default QoS flow", [["defQosFlowIndication is true in the QoS data of the PCC rule", (notSo "the PCC rule is removed")]]⟩]

/-- With `defQosFlowIndication` true, the SMF does not use the other attributes of the QoS data, such as the 5QI, the ARP, the notification control, the priority level, the averaging window and the maximum burst volume, and does not end the binding while the rule is there and the attribute is true. (`defaultBindingIgnoresTheRestTable`) -/
abbrev defaultBindingIgnoresTheRest : Rule (PolicyDeed "default binding ignores the rest") where
  sources := [⟨"29.512", "4.2.6.2.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled defaultBindingIgnoresTheRestTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "uses the other attributes of the QoS data for the PCC rule", told := [("defQosFlowIndication is true in the QoS data of the PCC rule", true)], done := false }
  broken := { nfType := "SMF", deed := "ends the binding of the PCC rule to the default QoS flow", told := [("defQosFlowIndication is true in the QoS data of the PCC rule", true), ("the PCC rule is removed", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultBindingIgnoresTheRest.watch : Watch defaultBindingIgnoresTheRest where read := policyDeeds "default binding ignores the rest"

end FiveG.SmPolicy
