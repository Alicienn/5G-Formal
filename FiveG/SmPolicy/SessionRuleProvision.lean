import FiveG.SmPolicy.EnforcementWords

/-! Session rules with their conditions, the authorized default QoS, and the provision of policy control request triggers (29.512 4.2.6.3, 4.2.6.4). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt entriesOf)
open FiveG.CommonData

/-! ## Operations on session rules -/

/-- Each session rule on which the PCF acts is in `sessRules` of the decision under its identity as the key: as a SessionRule when it is installed or modified, as null when it is removed. -/
abbrev handledSessionRulesAreInTheirMap : Rule (CommonValue "handled session rules are in their map") where
  sources := [⟨"29.512", "4.2.6.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && !(x.knows "session rule to install or modify" ++ x.knows "session rule to remove").isEmpty
  demands x := (x.knows "session rule to install or modify").all (fun r => (entryOf x.value "sessRules" (plainText (readJson r))).any fun e => textIn e "sessRuleId" == plainText (readJson r)) && (x.knows "session rule to remove").all fun r => (entryOf x.value "sessRules" (plainText (readJson r))).any (· matches .null)
  respected := { type := "SmPolicyDecision", value := readJson "{\"sessRules\":{\"s1\":{\"sessRuleId\":\"s1\"},\"s2\":null}}", told := [], known := [("session rule to install or modify", "\"s1\""), ("session rule to remove", "\"s2\"")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"sessRules\":{\"s1\":{\"sessRuleId\":\"s1\"}}}", told := [], known := [("session rule to remove", "\"s1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handledSessionRulesAreInTheirMap.watch : Watch handledSessionRulesAreInTheirMap where read := valuesInMessages policyBook "handled session rules are in their map"

/-- What a value has, and when. -/
def newSessionRuleHasItsLimitsTable : List PolicyContent := [
  ⟨"SessionRule", ["it installs a new session rule", "the PCF received subsSessAmbr"], [(["authSessAmbr"], "")]⟩,
  ⟨"SessionRule", ["it installs a new session rule", "the PCF received subsDefQos"], [(["authDefQos"], "")]⟩,
  ⟨"AuthorizedDefaultQos", ["it installs a new session rule"], [(["5qi"], "")]⟩,
  ⟨"AuthorizedDefaultQos", ["it installs a new session rule"], [(["arp"], "")]⟩]
example : contentsExist newSessionRuleHasItsLimitsTable = true := by decide +kernel

/-- A new session rule has the authorized session AMBR if the PCF received `subsSessAmbr` before, and the authorized default QoS if it received `subsDefQos` before. A new authorized default QoS has its 5QI and its ARP. (`newSessionRuleHasItsLimitsTable`) -/
abbrev newSessionRuleHasItsLimits : Rule (CommonValue "new session rule has its limits") where
  sources := [⟨"29.512", "4.2.6.3.1"⟩, ⟨"29.512", "4.2.6.3.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn newSessionRuleHasItsLimitsTable x).isEmpty
  demands x := hasContents newSessionRuleHasItsLimitsTable x
  respected := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"20 Mbps\"},\"authDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}}}", told := [("it installs a new session rule", true), ("the PCF received subsSessAmbr", true)] }
  broken := { type := "AuthorizedDefaultQos", value := readJson "{}", told := [("it installs a new session rule", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSessionRuleHasItsLimits.watch : Watch newSessionRuleHasItsLimits where read := valuesInMessages policyBook "new session rule has its limits"

/-- What a value may have, and when. -/
def newSessionRuleMayHaveMoreTable : List PolicyContent := [
  ⟨"SessionRule", ["it installs a new session rule", "the PCF decides so for the session rule: usage monitoring"], [(["refUmData"], "")]⟩,
  ⟨"SessionRule", ["it installs a new session rule", (feature "ATSSS"), "the PCF decides so for the session rule: usage monitoring for non-3GPP access"], [(["refUmN3gData"], "")]⟩,
  ⟨"SessionRule", ["it installs a new session rule", "the PCF decides so for the session rule: condition"], [(["refCondData"], "")]⟩]
example : contentsExist newSessionRuleMayHaveMoreTable = true := by decide +kernel

/-- A new session rule may refer to usage monitoring data, with the feature ATSSS also to usage monitoring data for non-3GPP access, and to condition data. (`newSessionRuleMayHaveMoreTable`) -/
abbrev newSessionRuleMayHaveMore : Rule (CommonValue "new session rule may have more") where
  sources := [⟨"29.512", "4.2.6.3.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn newSessionRuleMayHaveMoreTable x).isEmpty
  demands x := hasContents newSessionRuleMayHaveMoreTable x
  respected := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\",\"refUmData\":[\"u1\"]}", told := [("it installs a new session rule", true), ("the PCF decides so for the session rule: usage monitoring", true)] }
  broken := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\"}", told := [("it installs a new session rule", true), ("the PCF decides so for the session rule: condition", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newSessionRuleMayHaveMore.watch : Watch newSessionRuleMayHaveMore where read := valuesInMessages policyBook "new session rule may have more"

/-- A session rule refers to one usage monitoring data in `refUmData`, one in `refUmN3gData` and one condition data. -/
abbrev sessionRuleReferencesAreSingle : Rule (CommonValue "session rule references are single") where
  sources := [⟨"29.512", "4.2.6.3.1"⟩, ⟨"29.512", "4.2.6.3.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SessionRule" && ["refUmData", "refUmN3gData", "refCondData"].any x.value.has
  demands x := ["refUmData", "refUmN3gData", "refCondData"].all fun n => countIn x.value n ≤ 1
  respected := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\",\"refUmData\":[\"u1\"],\"refCondData\":\"k1\"}", told := [] }
  broken := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\",\"refUmData\":[\"u1\",\"u2\"]}", told := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRuleReferencesAreSingle.watch : Watch sessionRuleReferencesAreSingle where read := valuesInMessages policyBook "session rule references are single"

/-- When attributes of a session rule or of its authorized default QoS change, the decision has the rule with these attributes and their new values; when only the decision data or the condition data to which session rules refer change, the decision has this data in its map. `change to a session rule or its data`: the map, the key and the changed parts. -/
abbrev changedSessionRulesAreDescribed : Rule (CommonValue "changed session rules are described") where
  sources := [⟨"29.512", "4.2.6.3.1"⟩, ⟨"29.512", "4.2.6.3.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && !(x.knows "change to a session rule or its data").isEmpty
  demands x := (x.knows "change to a session rule or its data").all (addsEntry x.value)
  respected := { type := "SmPolicyDecision", value := readJson "{\"sessRules\":{\"s1\":{\"sessRuleId\":\"s1\",\"authDefQos\":{\"5qi\":8}}}}", told := [(inNotice, true)], known := [("change to a session rule or its data", "{\"map\":\"sessRules\",\"key\":\"s1\",\"value\":{\"authDefQos\":{\"5qi\":8}}}")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"umDecs\":{\"u1\":{\"umId\":\"u1\"}}}", told := [(inNotice, true)], known := [("change to a session rule or its data", "{\"map\":\"umDecs\",\"key\":\"u1\",\"value\":{\"timeThreshold\":60}}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changedSessionRulesAreDescribed.watch : Watch changedSessionRulesAreDescribed where read := valuesInMessages policyBook "changed session rules are described"

/-- What the SMF does, and when. -/
def sessionAttributesLeftOutStayValidTable : List CommonDuty := [
  ⟨"keeps the attribute of the session rule as it was supplied", [["a modification of the session rule leaves the attribute out"]]⟩]

/-- An attribute that was supplied before for a session rule or its authorized default QoS and is not in the modified rule stays valid in the SMF. (`sessionAttributesLeftOutStayValidTable`) -/
abbrev sessionAttributesLeftOutStayValid : Rule (PolicyDeed "session attributes left out stay valid") where
  sources := [⟨"29.512", "4.2.6.3.1"⟩, ⟨"29.512", "4.2.6.3.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled sessionAttributesLeftOutStayValidTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "keeps the attribute of the session rule as it was supplied", told := [("a modification of the session rule leaves the attribute out", true)], done := true }
  broken := { nfType := "SMF", deed := "keeps the attribute of the session rule as it was supplied", told := [("a modification of the session rule leaves the attribute out", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionAttributesLeftOutStayValid.watch : Watch sessionAttributesLeftOutStayValid where read := policyDeeds "session attributes left out stay valid"

/-- What the PCF may do, and when. -/
def sessionRulesMayBeHandledTogetherTable : List CommonDuty := [
  ⟨"combines several operations on session rules in one message", [[]]⟩,
  ⟨"performs operations on session rules", [[]]⟩]

/-- The PCF may act on session rules, and may put several operations on session rules in one message. (`sessionRulesMayBeHandledTogetherTable`) -/
abbrev sessionRulesMayBeHandledTogether : Rule (PolicyDeed "session rules may be handled together") where
  sources := [⟨"29.512", "4.2.6.3.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sessionRulesMayBeHandledTogetherTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "combines several operations on session rules in one message", told := [], done := true }
  broken := { nfType := "PCF", deed := "performs operations on session rules", told := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRulesMayBeHandledTogether.watch : Watch sessionRulesMayBeHandledTogether where read := policyDeeds "session rules may be handled together"

/-- What the PCF does, and when. -/
def oneSessionRuleIsEnforcedTable : List CommonDuty := [
  ⟨"makes sure that exactly one session rule is enforced in the SMF at any time", [[]]⟩]

/-- Whatever the PCF provisions, one session rule and only one is enforced in the SMF at any time; the PCF makes sure of it. (`oneSessionRuleIsEnforcedTable`) -/
abbrev oneSessionRuleIsEnforced : Rule (PolicyDeed "one session rule is enforced") where
  sources := [⟨"29.512", "4.2.6.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled oneSessionRuleIsEnforcedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "makes sure that exactly one session rule is enforced in the SMF at any time", told := [], done := true }
  broken := { nfType := "PCF", deed := "makes sure that exactly one session rule is enforced in the SMF at any time", told := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneSessionRuleIsEnforced.watch : Watch oneSessionRuleIsEnforced where read := policyDeeds "one session rule is enforced"

/-! ## Conditions of session rules -/

/-- What the PCF may do, and when. -/
def sessionRulesMayBeConditionedTable : List CommonDuty := [
  ⟨"puts a condition on a session rule", [[]]⟩,
  ⟨"sets, modifies or deletes the condition of an installed session rule", [[]]⟩,
  ⟨"replaces the condition data of the session rule by a reference to other condition data", [["the PCF modifies the condition of the session rule"]]⟩,
  ⟨"updates the condition data to which the session rule refers", [["the PCF modifies the condition of the session rule"]]⟩,
  ⟨"deletes the condition data to which the session rule referred", [["the PCF deletes the condition of the session rule", (notSo "another session rule refers to the condition data")]]⟩,
  ⟨"uses the time zone of the UE to construct the activation time", [["the time zone of the UE is available"]]⟩]

/-- The PCF may put conditions on session rules, and may set, change or delete the conditions of a session rule that is installed: for a change, by a reference to other condition data, or by an update of the condition data to which the rule refers. After taking the condition of a rule away, it may delete the condition data if no other session rule refers to it. It may use the time zone of the UE for the activation time. (`sessionRulesMayBeConditionedTable`) -/
abbrev sessionRulesMayBeConditioned : Rule (PolicyDeed "session rules may be conditioned") where
  sources := [⟨"29.512", "4.2.6.3.2.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sessionRulesMayBeConditionedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "puts a condition on a session rule", told := [], done := true }
  broken := { nfType := "PCF", deed := "uses the time zone of the UE to construct the activation time", told := [("the time zone of the UE is available", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRulesMayBeConditioned.watch : Watch sessionRulesMayBeConditioned where read := policyDeeds "session rules may be conditioned"

/-- What the PCF does not do, and when. -/
def sharedSessionConditionIsNotDeletedTable : List CommonDuty := [
  ⟨"deletes the condition data to which the session rule referred", [["another session rule refers to the condition data"]]⟩]

/-- The PCF does not delete condition data, when it takes the condition of a session rule away, while another session rule refers to this data. (`sharedSessionConditionIsNotDeletedTable`) -/
abbrev sharedSessionConditionIsNotDeleted : Rule (PolicyDeed "shared session condition is not deleted") where
  sources := [⟨"29.512", "4.2.6.3.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sharedSessionConditionIsNotDeletedTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "deletes the condition data to which the session rule referred", told := [("another session rule refers to the condition data", true)], done := false }
  broken := { nfType := "PCF", deed := "deletes the condition data to which the session rule referred", told := [("another session rule refers to the condition data", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sharedSessionConditionIsNotDeleted.watch : Watch sharedSessionConditionIsNotDeleted where read := policyDeeds "shared session condition is not deleted"

/-- What a value has, and when. -/
def conditionedSessionRuleHasItsReferenceTable : List PolicyContent := [
  ⟨"SessionRule", ["the PCF puts a condition on the session rule", (notSo "the reference was supplied before")], [(["refCondData"], "")]⟩,
  ⟨"ConditionData", ["it is the time condition of a session rule", (notSo "the attributes were supplied before")], [(["activationTime"], "")]⟩,
  ⟨"SessionRule", ["the PCF deletes the condition of the session rule"], [(["refCondData"], "null")]⟩]
example : contentsExist conditionedSessionRuleHasItsReferenceTable = true := by decide +kernel

/-- A session rule with a condition refers to its condition data in `refCondData`, and a time condition is the activation time in `activationTime` of this data. To take the condition of a session rule away, the PCF sets `refCondData` to null. (`conditionedSessionRuleHasItsReferenceTable`) -/
abbrev conditionedSessionRuleHasItsReference : Rule (CommonValue "conditioned session rule has its reference") where
  sources := [⟨"29.512", "4.2.6.3.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn conditionedSessionRuleHasItsReferenceTable x).isEmpty
  demands x := hasContents conditionedSessionRuleHasItsReferenceTable x
  respected := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\",\"refCondData\":\"k1\"}", told := [("the PCF puts a condition on the session rule", true), ("the reference was supplied before", false)] }
  broken := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\"}", told := [("the PCF deletes the condition of the session rule", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionedSessionRuleHasItsReference.watch : Watch conditionedSessionRuleHasItsReference where read := valuesInMessages policyBook "conditioned session rule has its reference"

/-- What is not in a value, and when. -/
def sessionRulesHaveNoDeactivationTable : List PolicyContent := [
  ⟨"ConditionData", ["it is the time condition of a session rule"], [(["deactivationTime"], "")]⟩]
example : contentsExist sessionRulesHaveNoDeactivationTable = true := by decide +kernel

/-- The deactivation time does not apply to a session rule: its condition data has none. (`sessionRulesHaveNoDeactivationTable`) -/
abbrev sessionRulesHaveNoDeactivation : Rule (CommonValue "session rules have no deactivation") where
  sources := [⟨"29.512", "4.2.6.3.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn sessionRulesHaveNoDeactivationTable x).isEmpty
  demands x := lacksContents sessionRulesHaveNoDeactivationTable x
  respected := { type := "ConditionData", value := readJson "{\"condId\":\"k1\",\"activationTime\":\"2027-01-02T08:00:00Z\"}", told := [("it is the time condition of a session rule", true)] }
  broken := { type := "ConditionData", value := readJson "{\"condId\":\"k1\",\"deactivationTime\":\"2027-01-02T20:00:00Z\"}", told := [("it is the time condition of a session rule", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRulesHaveNoDeactivation.watch : Watch sessionRulesHaveNoDeactivation where read := valuesInMessages policyBook "session rules have no deactivation"

/-- What a value may have, and when. -/
def accessMayBeAConditionTable : List PolicyContent := [
  ⟨"ConditionData", [(feature "AccessTypeCondition"), "the session rule depends on the access type"], [(["accessType"], "")]⟩,
  ⟨"ConditionData", [(feature "AccessTypeCondition"), "the session rule depends on the RAT type"], [(["ratType"], "")]⟩]
example : contentsExist accessMayBeAConditionTable = true := by decide +kernel

/-- With the feature AccessTypeCondition, the condition data of a session rule may have the access type in `accessType` and the RAT type in `ratType`, for a session AMBR that depends on them. (`accessMayBeAConditionTable`) -/
abbrev accessMayBeACondition : Rule (CommonValue "access may be acondition") where
  sources := [⟨"29.512", "4.2.6.3.2.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn accessMayBeAConditionTable x).isEmpty
  demands x := hasContents accessMayBeAConditionTable x
  respected := { type := "ConditionData", value := readJson "{\"condId\":\"k1\",\"accessType\":\"3GPP_ACCESS\"}", told := [(feature "AccessTypeCondition", true), ("the session rule depends on the access type", true)] }
  broken := { type := "ConditionData", value := readJson "{\"condId\":\"k1\"}", told := [(feature "AccessTypeCondition", true), ("the session rule depends on the RAT type", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessMayBeACondition.watch : Watch accessMayBeACondition where read := valuesInMessages policyBook "access may be acondition"

/-- What is not in a value, and when. -/
def accessConditionsNeedTheirFeatureTable : List PolicyContent := [
  ⟨"ConditionData", [(notSo (feature "AccessTypeCondition"))], [(["accessType"], ""), (["ratType"], "")]⟩]
example : contentsExist accessConditionsNeedTheirFeatureTable = true := by decide +kernel

/-- The condition data of a session rule has no access type and no RAT type without the feature AccessTypeCondition. (`accessConditionsNeedTheirFeatureTable`) -/
abbrev accessConditionsNeedTheirFeature : Rule (CommonValue "access conditions need their feature") where
  sources := [⟨"29.512", "4.2.6.3.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn accessConditionsNeedTheirFeatureTable x).isEmpty
  demands x := lacksContents accessConditionsNeedTheirFeatureTable x
  respected := { type := "ConditionData", value := readJson "{\"condId\":\"k1\"}", told := [(feature "AccessTypeCondition", false)] }
  broken := { type := "ConditionData", value := readJson "{\"condId\":\"k1\",\"accessType\":\"3GPP_ACCESS\"}", told := [(feature "AccessTypeCondition", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessConditionsNeedTheirFeature.watch : Watch accessConditionsNeedTheirFeature where read := valuesInMessages policyBook "access conditions need their feature"

/-- The conditions of a session rule of the decision, from its condition data there: on time, and on access type or RAT type. -/
def conditionsOf (j rule : Json) : Bool × Bool := match ((rule.values "refCondData").head?.bind fun c => entryOf j "conds" (plainText c)) with
  | some c => (c.has "activationTime", c.has "accessType" || c.has "ratType")
  | none => (false, false)
/-- The session rules that the decision gives. -/
def sessionRulesIn (j : Json) : List Json := ((j.values "sessRules").flatMap entriesOf).filterMap fun (_, r) => if r.isObject then some r else none
/-- The two rules say the same for this attribute. -/
def agreeOn (a b : Json) (field : String) : Bool := match a.values field, b.values field with | [], [] => true | [v], [w] => sameContent 24 v w && sameContent 24 w v | _, _ => false

/-- All the session rules of a session, with conditions or without, refer to the same usage monitoring data, in `refUmData` and in `refUmN3gData`: no activation of a conditioned rule changes the monitoring key of the session. It is judged on the answer to the creation, which has them whole. -/
abbrev sessionRulesShareTheirMonitoring : Rule (CommonValue "session rules share their monitoring") where
  sources := [⟨"29.512", "4.2.6.3.2.1"⟩, ⟨"29.512", "4.2.6.3.5"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && holdsIn x [inCreationAnswer] && 2 ≤ (sessionRulesIn x.value).length
  demands x := let l := sessionRulesIn x.value; l.all fun a => l.all fun b => agreeOn a b "refUmData" && agreeOn a b "refUmN3gData"
  respected := { type := "SmPolicyDecision", value := readJson "{\"sessRules\":{\"s1\":{\"sessRuleId\":\"s1\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"10 Mbps\"},\"authDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u1\"]},\"s2\":{\"sessRuleId\":\"s2\",\"authSessAmbr\":{\"uplink\":\"5 Mbps\",\"downlink\":\"5 Mbps\"},\"authDefQos\":{\"5qi\":8,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u1\"],\"refCondData\":\"k1\"}},\"conds\":{\"k1\":{\"condId\":\"k1\",\"activationTime\":\"2027-01-02T08:00:00Z\"}},\"umDecs\":{\"u1\":{\"umId\":\"u1\"},\"u2\":{\"umId\":\"u2\"}}}", told := [(inCreationAnswer, true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"sessRules\":{\"s1\":{\"sessRuleId\":\"s1\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"10 Mbps\"},\"authDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u1\"]},\"s2\":{\"sessRuleId\":\"s2\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"10 Mbps\"},\"authDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u2\"],\"refCondData\":\"k1\"}},\"conds\":{\"k1\":{\"condId\":\"k1\",\"activationTime\":\"2027-01-02T08:00:00Z\"}},\"umDecs\":{\"u1\":{\"umId\":\"u1\"},\"u2\":{\"umId\":\"u2\"}}}", told := [(inCreationAnswer, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRulesShareTheirMonitoring.watch : Watch sessionRulesShareTheirMonitoring where read := valuesInMessages policyBook "session rules share their monitoring"

/-- A session rule with a time condition and one without for the same session differ only in the authorized session AMBR and the authorized default QoS, beside their identities and the condition itself. It is judged on the answer to the creation. -/
abbrev timedSessionRulesDifferOnlyInTheirLimits : Rule (CommonValue "timed session rules differ only in their limits") where
  sources := [⟨"29.512", "4.2.6.3.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && holdsIn x [inCreationAnswer] && (sessionRulesIn x.value).any (fun r => (conditionsOf x.value r).1) && (sessionRulesIn x.value).any fun r => !(conditionsOf x.value r).1
  demands x := let l := sessionRulesIn x.value; (l.filter fun r => (conditionsOf x.value r).1).all fun a => (l.filter fun r => !(conditionsOf x.value r).1).all fun b => (entriesOf a ++ entriesOf b).all fun (n, _) => ["sessRuleId", "refCondData", "authSessAmbr", "authDefQos"].contains n || agreeOn a b n
  respected := { type := "SmPolicyDecision", value := readJson "{\"sessRules\":{\"s1\":{\"sessRuleId\":\"s1\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"10 Mbps\"},\"authDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u1\"]},\"s2\":{\"sessRuleId\":\"s2\",\"authSessAmbr\":{\"uplink\":\"5 Mbps\",\"downlink\":\"5 Mbps\"},\"authDefQos\":{\"5qi\":8,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u1\"],\"refCondData\":\"k1\"}},\"conds\":{\"k1\":{\"condId\":\"k1\",\"activationTime\":\"2027-01-02T08:00:00Z\"}},\"umDecs\":{\"u1\":{\"umId\":\"u1\"},\"u2\":{\"umId\":\"u2\"}}}", told := [(inCreationAnswer, true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"sessRules\":{\"s1\":{\"sessRuleId\":\"s1\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"10 Mbps\"},\"authDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u1\"]},\"s2\":{\"sessRuleId\":\"s2\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"10 Mbps\"},\"authDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refCondData\":\"k1\"}},\"conds\":{\"k1\":{\"condId\":\"k1\",\"activationTime\":\"2027-01-02T08:00:00Z\"}},\"umDecs\":{\"u1\":{\"umId\":\"u1\"},\"u2\":{\"umId\":\"u2\"}}}", told := [(inCreationAnswer, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timedSessionRulesDifferOnlyInTheirLimits.watch : Watch timedSessionRulesDifferOnlyInTheirLimits where read := valuesInMessages policyBook "timed session rules differ only in their limits"

/-- A session rule with a condition on the access type and one without for the same session differ only in the authorized session AMBR, beside their identities and the condition itself; so do any two session rules with such conditions when there is none without. It is judged on the answer to the creation. -/
abbrev accessSessionRulesDifferOnlyInTheirAmbr : Rule (CommonValue "access session rules differ only in their ambr") where
  sources := [⟨"29.512", "4.2.6.3.2.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && holdsIn x [inCreationAnswer] && 2 ≤ (sessionRulesIn x.value).length && (sessionRulesIn x.value).any fun r => (conditionsOf x.value r).2
  demands x := let l := sessionRulesIn x.value; let free := l.filter fun r => !(conditionsOf x.value r).2; let bound := l.filter fun r => (conditionsOf x.value r).2; bound.all fun a => (if free.isEmpty then bound else free).all fun b => (conditionsOf x.value a).1 || (conditionsOf x.value b).1 || (entriesOf a ++ entriesOf b).all fun (n, _) => ["sessRuleId", "refCondData", "authSessAmbr"].contains n || agreeOn a b n
  respected := { type := "SmPolicyDecision", value := readJson "{\"sessRules\":{\"s1\":{\"sessRuleId\":\"s1\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"10 Mbps\"},\"authDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u1\"],\"refCondData\":\"k1\"},\"s2\":{\"sessRuleId\":\"s2\",\"authSessAmbr\":{\"uplink\":\"5 Mbps\",\"downlink\":\"5 Mbps\"},\"authDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u1\"],\"refCondData\":\"k2\"}},\"conds\":{\"k1\":{\"condId\":\"k1\",\"accessType\":\"3GPP_ACCESS\"},\"k2\":{\"condId\":\"k2\",\"accessType\":\"NON_3GPP_ACCESS\"}},\"umDecs\":{\"u1\":{\"umId\":\"u1\"},\"u2\":{\"umId\":\"u2\"}}}", told := [(inCreationAnswer, true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"sessRules\":{\"s1\":{\"sessRuleId\":\"s1\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"10 Mbps\"},\"authDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u1\"],\"refCondData\":\"k1\"},\"s2\":{\"sessRuleId\":\"s2\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"10 Mbps\"},\"authDefQos\":{\"5qi\":8,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u1\"],\"refCondData\":\"k2\"}},\"conds\":{\"k1\":{\"condId\":\"k1\",\"accessType\":\"3GPP_ACCESS\"},\"k2\":{\"condId\":\"k2\",\"accessType\":\"NON_3GPP_ACCESS\"}},\"umDecs\":{\"u1\":{\"umId\":\"u1\"},\"u2\":{\"umId\":\"u2\"}}}", told := [(inCreationAnswer, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def accessSessionRulesDifferOnlyInTheirAmbr.watch : Watch accessSessionRulesDifferOnlyInTheirAmbr where read := valuesInMessages policyBook "access session rules differ only in their ambr"

/-- The PCF provisions no more than four session rules with conditions. `other provisioned session rule with a condition`: those that the SMF has already and the decision does not name. -/
abbrev conditionedSessionRulesAreAtMostFour : Rule (CommonValue "conditioned session rules are at most four") where
  sources := [⟨"29.512", "4.2.6.3.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && (sessionRulesIn x.value).any (·.has "refCondData")
  demands x := ((sessionRulesIn x.value).filter (·.has "refCondData")).length + (x.knows "other provisioned session rule with a condition").length ≤ 4
  respected := { type := "SmPolicyDecision", value := readJson "{\"sessRules\":{\"s1\":{\"sessRuleId\":\"s1\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"10 Mbps\"},\"authDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u1\"],\"refCondData\":\"k1\"}},\"conds\":{\"k1\":{\"condId\":\"k1\",\"activationTime\":\"2027-01-02T08:00:00Z\"}}}", told := [(inNotice, true)], known := [("other provisioned session rule with a condition", "\"s2\"")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"sessRules\":{\"s1\":{\"sessRuleId\":\"s1\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"10 Mbps\"},\"authDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u1\"],\"refCondData\":\"k1\"}},\"conds\":{\"k1\":{\"condId\":\"k1\",\"activationTime\":\"2027-01-02T08:00:00Z\"}}}", told := [(inNotice, true)], known := [("other provisioned session rule with a condition", "\"s2\""), ("other provisioned session rule with a condition", "\"s3\""), ("other provisioned session rule with a condition", "\"s4\""), ("other provisioned session rule with a condition", "\"s5\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conditionedSessionRulesAreAtMostFour.watch : Watch conditionedSessionRulesAreAtMostFour where read := valuesInMessages policyBook "conditioned session rules are at most four"

/-! ## Which session rule is enforced -/

/-- What the SMF does, and when. -/
def metConditionsAreEnforcedTable : List CommonDuty := [
  ⟨"performs the conditional policy of the session rule without interaction with the PCF", [["every kind of condition of the session rule is met"]]⟩,
  ⟨"reports the error of the session rules not enforced as 29.512 4.2.3.20 and 4.2.4.21 say", [["some provisioned session rules refer to other usage monitoring data than the enforced one"]]⟩]

/-- When all the conditions of a session rule are met, of one kind or of several, the SMF performs its policy without the PCF. When it finds that the usage monitoring data of the enforced session rule is not that of all the provisioned ones, it reports the error of the rules that are not enforced, as 4.2.3.20 and 4.2.4.21 say. (`metConditionsAreEnforcedTable`) -/
abbrev metConditionsAreEnforced : Rule (PolicyDeed "met conditions are enforced") where
  sources := [⟨"29.512", "4.2.6.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled metConditionsAreEnforcedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "performs the conditional policy of the session rule without interaction with the PCF", told := [("every kind of condition of the session rule is met", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the error of the session rules not enforced as 29.512 4.2.3.20 and 4.2.4.21 say", told := [("some provisioned session rules refer to other usage monitoring data than the enforced one", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def metConditionsAreEnforced.watch : Watch metConditionsAreEnforced where read := policyDeeds "met conditions are enforced"

/-- A session rule as the SMF knows it: its name, and its conditions: the activation time in seconds, the access type and the RAT type, empty when there is none.
From: 29.512 5.6.2.7, 29.512 5.6.2.9 -/
structure KnownSessionRule where
  name : String
  time : Option Nat
  access : String
  rat : String
def readSessionRule (s : String) : KnownSessionRule := let j := readJson s; ⟨textIn j "name", numberOf (textIn j "activationTime"), textIn j "accessType", textIn j "ratType"⟩
/-- The rule in force by time: of those whose activation time is not in the future, the latest; the rule without a time when there is none. -/
def inForceByTime (l : List KnownSessionRule) (now : Nat) : List String :=
  let past := l.filter fun r => r.time.any (· ≤ now); let last := (past.filterMap (·.time)).foldl max 0
  (if past.isEmpty then l.filter (·.time.isNone) else past.filter fun r => r.time == some last).map (·.name)
/-- The access type and the RAT type of the UE meet the condition, where the rule has one. -/
def KnownSessionRule.fits (r : KnownSessionRule) (access rat : String) : Bool := (r.access == "" || r.access == access) && (r.rat == "" || r.rat == rat)
/-- How many kinds of access conditions the rule has. -/
def KnownSessionRule.strictness (r : KnownSessionRule) : Nat := (if r.access == "" then 0 else 1) + (if r.rat == "" then 0 else 1)
/-- The rules in force by access: of those whose condition is met, the strictest. A rule without such a condition is met by every access, and is the least strict. -/
def inForceByAccess (l : List KnownSessionRule) (access rat : String) : List KnownSessionRule :=
  let met := l.filter (·.fits access rat); let most := (met.map (·.strictness)).foldl max 0; met.filter (·.strictness == most)
example : let r (n : String) (t : Option Nat) (a k : String) : KnownSessionRule := ⟨n, t, a, k⟩
  inForceByTime [r "a" none "" "", r "b" (some 10) "" "", r "c" (some 20) "" "", r "d" (some 40) "" ""] 30 = ["c"] ∧ inForceByTime [r "a" none "" "", r "d" (some 40) "" ""] 30 = ["a"] ∧
  (inForceByAccess [r "a" none "" "", r "b" none "3GPP" "", r "c" none "3GPP" "NR", r "d" none "3GPP" "EUTRA"] "3GPP" "NR").map (·.name) = ["c"] ∧
  (inForceByAccess [r "a" none "" "", r "b" none "3GPP" ""] "WLAN" "WLAN").map (·.name) = ["a"] := by decide +kernel
def sessionRulesKnown {a : String} (x : PolicyDeed a) : List KnownSessionRule := (x.knows "provisioned session rule").map readSessionRule
def fact {a : String} (x : PolicyDeed a) (name : String) : String := (x.knows name).head?.getD ""

/-- Among session rules with time conditions alone, and one without conditions, the SMF enforces the one whose activation time is the latest that is not in the future, at once when it is already past; before the first of these times, it enforces the rule without conditions (`inForceByTime`). `about`: the rule; `done`: whether it is enforced; the times are in seconds. -/
abbrev latestTimedSessionRuleIsEnforced : Rule (PolicyDeed "latest timed session rule is enforced") where
  sources := [⟨"29.512", "4.2.6.3.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.deed == "enforces this session rule" && (sessionRulesKnown x).any (·.name == x.about) && (numberOf (fact x "time now")).isSome && (sessionRulesKnown x).all (·.strictness == 0) && (sessionRulesKnown x).any (·.time.isSome)
  demands x := (numberOf (fact x "time now")).all fun now => x.done == (inForceByTime (sessionRulesKnown x) now).contains x.about
  respected := { nfType := "SMF", deed := "enforces this session rule", about := "s2", told := [], known := [("provisioned session rule", "{\"name\":\"s1\"}"), ("provisioned session rule", "{\"name\":\"s2\",\"activationTime\":10}"), ("provisioned session rule", "{\"name\":\"s3\",\"activationTime\":20}"), ("time now", "15")], done := true }
  broken := { nfType := "SMF", deed := "enforces this session rule", about := "s1", told := [], known := [("provisioned session rule", "{\"name\":\"s1\"}"), ("provisioned session rule", "{\"name\":\"s2\",\"activationTime\":10}"), ("provisioned session rule", "{\"name\":\"s3\",\"activationTime\":20}"), ("time now", "15")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def latestTimedSessionRuleIsEnforced.watch : Watch latestTimedSessionRuleIsEnforced where read := policyDeeds "latest timed session rule is enforced"

/-- Among session rules with conditions on the access type and the RAT type alone, and one without conditions, the SMF enforces the one whose condition the UE meets, and the strictest if several are met: one with both types goes before one with the access type alone. If no condition is met, it enforces the rule without conditions (`inForceByAccess`). `about`: the rule; `done`: whether it is enforced. Two equally strict rules are judged elsewhere, and a multi-access session is apart. -/
abbrev matchingSessionRuleIsEnforced : Rule (PolicyDeed "matching session rule is enforced") where
  sources := [⟨"29.512", "4.2.6.3.2.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.deed == "enforces this session rule" && (sessionRulesKnown x).any (·.name == x.about) && (numberOf (fact x "time now")).isNone && (sessionRulesKnown x).all (·.time.isNone) && (sessionRulesKnown x).any (0 < ·.strictness) && fact x "access type" != "" && fact x "RAT type" != "" && x.told.contains ("it is a multi-access PDU session", false) && (inForceByAccess (sessionRulesKnown x) (fact x "access type") (fact x "RAT type")).length == 1
  demands x := x.done == (inForceByAccess (sessionRulesKnown x) (fact x "access type") (fact x "RAT type")).any (·.name == x.about)
  respected := { nfType := "SMF", deed := "enforces this session rule", about := "s3", told := [("it is a multi-access PDU session", false)], known := [("provisioned session rule", "{\"name\":\"s1\"}"), ("provisioned session rule", "{\"name\":\"s2\",\"accessType\":\"3GPP_ACCESS\"}"), ("provisioned session rule", "{\"name\":\"s3\",\"accessType\":\"3GPP_ACCESS\",\"ratType\":\"NR\"}"), ("access type", "3GPP_ACCESS"), ("RAT type", "NR")], done := true }
  broken := { nfType := "SMF", deed := "enforces this session rule", about := "s2", told := [("it is a multi-access PDU session", false)], known := [("provisioned session rule", "{\"name\":\"s1\"}"), ("provisioned session rule", "{\"name\":\"s2\",\"accessType\":\"3GPP_ACCESS\"}"), ("provisioned session rule", "{\"name\":\"s3\",\"accessType\":\"3GPP_ACCESS\",\"ratType\":\"NR\"}"), ("access type", "3GPP_ACCESS"), ("RAT type", "NR")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def matchingSessionRuleIsEnforced.watch : Watch matchingSessionRuleIsEnforced where read := policyDeeds "matching session rule is enforced"

/-- When the UE meets the conditions of two session rules, one on the access type alone and the other on the RAT type alone, the SMF should enforce the one on the RAT type. `about`: the rule; `done`: whether it is enforced. -/
abbrev ratTypeBreaksTheTie : Rule (PolicyDeed "rat type breaks the tie") where
  sources := [⟨"29.512", "4.2.6.3.2.4"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.deed == "enforces this session rule" && (sessionRulesKnown x).any (·.name == x.about) && (numberOf (fact x "time now")).isNone && (sessionRulesKnown x).all (·.time.isNone) && (sessionRulesKnown x).any (0 < ·.strictness) && fact x "access type" != "" && fact x "RAT type" != "" && x.told.contains ("it is a multi-access PDU session", false) && (inForceByAccess (sessionRulesKnown x) (fact x "access type") (fact x "RAT type")).length == 2 && (inForceByAccess (sessionRulesKnown x) (fact x "access type") (fact x "RAT type")).any (fun r => r.access != "" && r.rat == "") && (inForceByAccess (sessionRulesKnown x) (fact x "access type") (fact x "RAT type")).any (fun r => r.access == "" && r.rat != "")
  demands x := x.done == (inForceByAccess (sessionRulesKnown x) (fact x "access type") (fact x "RAT type")).any (fun r => r.name == x.about && r.access == "")
  respected := { nfType := "SMF", deed := "enforces this session rule", about := "s3", told := [("it is a multi-access PDU session", false)], known := [("provisioned session rule", "{\"name\":\"s2\",\"accessType\":\"3GPP_ACCESS\"}"), ("provisioned session rule", "{\"name\":\"s3\",\"ratType\":\"NR\"}"), ("access type", "3GPP_ACCESS"), ("RAT type", "NR")], done := true }
  broken := { nfType := "SMF", deed := "enforces this session rule", about := "s2", told := [("it is a multi-access PDU session", false)], known := [("provisioned session rule", "{\"name\":\"s2\",\"accessType\":\"3GPP_ACCESS\"}"), ("provisioned session rule", "{\"name\":\"s3\",\"ratType\":\"NR\"}"), ("access type", "3GPP_ACCESS"), ("RAT type", "NR")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ratTypeBreaksTheTie.watch : Watch ratTypeBreaksTheTie where read := policyDeeds "rat type breaks the tie"

/-- What the PCF or the SMF does not do, and when. -/
def multiAccessSessionsHaveNoAccessConditionsTable : List CommonDuty := [
  ⟨"provides a session rule with a condition on the access type", [[(feature "ATSSS"), "it is a multi-access PDU session"]]⟩,
  ⟨"applies a session rule with a condition on the access type", [["it is a multi-access PDU session"]]⟩]

/-- For a multi-access PDU session, the PCF provides no session rule with a condition on the access type, and the SMF ignores one that it has all the same. (`multiAccessSessionsHaveNoAccessConditionsTable`) -/
abbrev multiAccessSessionsHaveNoAccessConditions : Rule (PolicyDeed "multi access sessions have no access conditions") where
  sources := [⟨"29.512", "4.2.6.3.2.4"⟩]
  strength := .must
  actors := ["PCF", "SMF"]
  applies x := x.isNf ["PCF", "SMF"] && x.isCalled multiAccessSessionsHaveNoAccessConditionsTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "provides a session rule with a condition on the access type", told := [(feature "ATSSS", true), ("it is a multi-access PDU session", true)], done := false }
  broken := { nfType := "PCF", deed := "applies a session rule with a condition on the access type", told := [("it is a multi-access PDU session", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiAccessSessionsHaveNoAccessConditions.watch : Watch multiAccessSessionsHaveNoAccessConditions where read := policyDeeds "multi access sessions have no access conditions"

/-! ## Limits of conditioned session rules -/

/-- What a value has, and when. -/
def everyInstanceHasItsLimitTable : List PolicyContent := [
  ⟨"SessionRule", ["it is an instance of a time-conditioned session AMBR", (notSo "the attributes were supplied before")], [(["authSessAmbr"], "")]⟩,
  ⟨"SessionRule", ["it is an instance of a time-conditioned default QoS", (notSo "the attributes were supplied before")], [(["authDefQos"], "")]⟩]
example : contentsExist everyInstanceHasItsLimitTable = true := by decide +kernel

/-- Each instance of a session rule with a time condition on the session AMBR has `authSessAmbr`, and each one with a time condition on the default QoS has `authDefQos`. (`everyInstanceHasItsLimitTable`) -/
abbrev everyInstanceHasItsLimit : Rule (CommonValue "every instance has its limit") where
  sources := [⟨"29.512", "4.2.6.3.2.2"⟩, ⟨"29.512", "4.2.6.3.2.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn everyInstanceHasItsLimitTable x).isEmpty
  demands x := hasContents everyInstanceHasItsLimitTable x
  respected := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"20 Mbps\"}}", told := [("it is an instance of a time-conditioned session AMBR", true), ("the attributes were supplied before", false)] }
  broken := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\"}", told := [("it is an instance of a time-conditioned default QoS", true), ("the attributes were supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def everyInstanceHasItsLimit.watch : Watch everyInstanceHasItsLimit where read := valuesInMessages policyBook "every instance has its limit"

/-- With the feature VPLMN-QoS-Control, when the SMF gave the session AMBR that the visited PLMN supports, the authorized session AMBR in each session rule, whether conditioned by time or by access type, is not above it in either direction. `session AMBR supported by the VPLMN`. -/
abbrev ambrStaysWithinTheVplmn : Rule (CommonValue "ambr stays within the vplmn") where
  sources := [⟨"29.512", "4.2.6.3.2.2"⟩, ⟨"29.512", "4.2.6.3.2.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SessionRule" && holdsIn x [feature "VPLMN-QoS-Control"] && x.value.has "authSessAmbr" && !(x.knows "session AMBR supported by the VPLMN").isEmpty
  demands x := (x.knows "session AMBR supported by the VPLMN").all fun m => (x.value.values "authSessAmbr").all fun a => withinAmbr a (readJson m)
  respected := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"10 Mbps\"},\"authDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u1\"],\"refCondData\":\"k1\"}", told := [(feature "VPLMN-QoS-Control", true)], known := [("session AMBR supported by the VPLMN", "{\"uplink\":\"20 Mbps\",\"downlink\":\"1 Gbps\"}")] }
  broken := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\",\"authSessAmbr\":{\"uplink\":\"10 Mbps\",\"downlink\":\"10 Mbps\"},\"authDefQos\":{\"5qi\":9,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}},\"refUmData\":[\"u1\"],\"refCondData\":\"k1\"}", told := [(feature "VPLMN-QoS-Control", true)], known := [("session AMBR supported by the VPLMN", "{\"uplink\":\"5 Mbps\",\"downlink\":\"1 Gbps\"}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ambrStaysWithinTheVplmn.watch : Watch ambrStaysWithinTheVplmn where read := valuesInMessages policyBook "ambr stays within the vplmn"

/-- What the PCF does not do, and when. -/
def defaultQosStaysWithinTheVplmnTable : List CommonDuty := [
  ⟨"authorizes this default QoS in a session rule", [[(feature "VPLMN-QoS-Control"), "the SMF gave the default QoS constraints of the VPLMN", (notSo "the VPLMN supports the 5QI and the ARP")], [(feature "VPLMN-QoS-Control"), (feature "VPLMN-5QIPrioLevel"), "the SMF gave the default QoS constraints of the VPLMN", "the 5QI priority level differs from the standardized one", (notSo "the VPLMN supports the 5QI priority level")]]⟩]

/-- With the feature VPLMN-QoS-Control, when the SMF gave the constraints of the visited PLMN on the default QoS, the PCF authorizes no default QoS in a time-conditioned session rule whose 5QI or ARP, or with the feature VPLMN-5QIPrioLevel whose 5QI priority level that differs from the standardized one, the visited PLMN does not support. (`defaultQosStaysWithinTheVplmnTable`) -/
abbrev defaultQosStaysWithinTheVplmn : Rule (PolicyDeed "default qos stays within the vplmn") where
  sources := [⟨"29.512", "4.2.6.3.2.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled defaultQosStaysWithinTheVplmnTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "authorizes this default QoS in a session rule", told := [(feature "VPLMN-QoS-Control", true), ("the SMF gave the default QoS constraints of the VPLMN", true), ("the VPLMN supports the 5QI and the ARP", false)], done := false }
  broken := { nfType := "PCF", deed := "authorizes this default QoS in a session rule", told := [(feature "VPLMN-QoS-Control", true), (feature "VPLMN-5QIPrioLevel", true), ("the SMF gave the default QoS constraints of the VPLMN", true), ("the 5QI priority level differs from the standardized one", true), ("the VPLMN supports the 5QI priority level", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultQosStaysWithinTheVplmn.watch : Watch defaultQosStaysWithinTheVplmn where read := policyDeeds "default qos stays within the vplmn"

/-- What the SMF does, and when. -/
def timedChangesReachEverySideTable : List CommonDuty := [
  ⟨"enforces the new session AMBR towards the access network", [["the SMF applied a time-conditioned change of the authorized session AMBR"]]⟩,
  ⟨"enforces the new session AMBR towards the UE", [["the SMF applied a time-conditioned change of the authorized session AMBR"]]⟩,
  ⟨"enforces the new session AMBR towards the UPF", [["the SMF applied a time-conditioned change of the authorized session AMBR"]]⟩,
  ⟨"enforces the new default QoS towards the access network", [["the SMF applied a time-conditioned change of the authorized default QoS"]]⟩,
  ⟨"enforces the new default QoS towards the UE", [["the SMF applied a time-conditioned change of the authorized default QoS"]]⟩,
  ⟨"enforces the new default QoS towards the UPF", [["the SMF applied a time-conditioned change of the authorized default QoS"]]⟩,
  ⟨"keeps the PCC rule bound to the default QoS flow", [["the SMF applied a time-conditioned change of the authorized default QoS", "defQosFlowIndication is true in the QoS data of the PCC rule"]]⟩,
  ⟨"performs the QoS flow binding of 29.513 6.4 for the PCC rule", [["the SMF applied a time-conditioned change of the authorized default QoS", "the PCC rule was bound to the default QoS flow", (notSo "defQosFlowIndication is true in the QoS data of the PCC rule")]]⟩]

/-- After a time-conditioned change of the session AMBR or of the default QoS, the SMF performs the procedures towards the access network, the UE and the UPF that enforce it. After a change of the default QoS, the PCC rules with `defQosFlowIndication` true stay bound to the default QoS flow, and the SMF binds the others that were there again, as 29.513 6.4 says. (`timedChangesReachEverySideTable`) -/
abbrev timedChangesReachEverySide : Rule (PolicyDeed "timed changes reach every side") where
  sources := [⟨"29.512", "4.2.6.3.2.2"⟩, ⟨"29.512", "4.2.6.3.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled timedChangesReachEverySideTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "enforces the new session AMBR towards the access network", told := [("the SMF applied a time-conditioned change of the authorized session AMBR", true)], done := true }
  broken := { nfType := "SMF", deed := "performs the QoS flow binding of 29.513 6.4 for the PCC rule", told := [("the SMF applied a time-conditioned change of the authorized default QoS", true), ("the PCC rule was bound to the default QoS flow", true), ("defQosFlowIndication is true in the QoS data of the PCC rule", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timedChangesReachEverySide.watch : Watch timedChangesReachEverySide where read := policyDeeds "timed changes reach every side"

/-! ## The authorized default QoS -/

/-- What a value has, and when. -/
def guaranteedDefaultQosHasItsRatesTable : List PolicyContent := [
  ⟨"AuthorizedDefaultQos", ["its 5QI is of the type GBR or delay-critical GBR", (notSo "the attributes were supplied before")], [(["maxbrUl"], ""), (["maxbrDl"], "")]⟩,
  ⟨"AuthorizedDefaultQos", ["its 5QI is of the type GBR or delay-critical GBR", (notSo "the attributes were supplied before")], [(["gbrUl"], ""), (["gbrDl"], "")]⟩]
example : contentsExist guaranteedDefaultQosHasItsRatesTable = true := by decide +kernel

/-- An authorized default QoS with a 5QI of the type GBR or delay-critical GBR has a maximum bit rate, for the uplink, the downlink or both, and a guaranteed bit rate, for the uplink, the downlink or both. (`guaranteedDefaultQosHasItsRatesTable`) -/
abbrev guaranteedDefaultQosHasItsRates : Rule (CommonValue "guaranteed default qos has its rates") where
  sources := [⟨"29.512", "4.2.6.3.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn guaranteedDefaultQosHasItsRatesTable x).isEmpty
  demands x := hasContents guaranteedDefaultQosHasItsRatesTable x
  respected := { type := "AuthorizedDefaultQos", value := readJson "{\"maxbrUl\":\"10 Mbps\",\"gbrUl\":\"10 Mbps\"}", told := [("its 5QI is of the type GBR or delay-critical GBR", true), ("the attributes were supplied before", false)] }
  broken := { type := "AuthorizedDefaultQos", value := readJson "{}", told := [("its 5QI is of the type GBR or delay-critical GBR", true), ("the attributes were supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def guaranteedDefaultQosHasItsRates.watch : Watch guaranteedDefaultQosHasItsRates where read := valuesInMessages policyBook "guaranteed default qos has its rates"

/-- What a value may have, and when. -/
def defaultQosMayOverrideTable : List PolicyContent := [
  ⟨"AuthorizedDefaultQos", ["the PCF authorizes a priority level of its own"], [(["priorityLevel"], "")]⟩,
  ⟨"AuthorizedDefaultQos", ["its 5QI is of the type GBR or delay-critical GBR", "the PCF authorizes an averaging window of its own"], [(["averWindow"], "")]⟩,
  ⟨"AuthorizedDefaultQos", ["its 5QI is of the type GBR or delay-critical GBR", "the PCF authorizes a maximum data burst volume of its own"], [(["maxDataBurstVol"], ""), (["extMaxDataBurstVol"], "")]⟩]
example : contentsExist defaultQosMayOverrideTable = true := by decide +kernel

/-- The authorized default QoS may have a 5QI priority level, and for a 5QI of the type GBR or delay-critical GBR an averaging window and a maximum data burst volume, that take the place of the default values of a standardized 5QI or one configured beforehand. (`defaultQosMayOverrideTable`) -/
abbrev defaultQosMayOverride : Rule (CommonValue "default qos may override") where
  sources := [⟨"29.512", "4.2.6.3.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn defaultQosMayOverrideTable x).isEmpty
  demands x := hasContents defaultQosMayOverrideTable x
  respected := { type := "AuthorizedDefaultQos", value := readJson "{\"priorityLevel\":30}", told := [("the PCF authorizes a priority level of its own", true)] }
  broken := { type := "AuthorizedDefaultQos", value := readJson "{}", told := [("its 5QI is of the type GBR or delay-critical GBR", true), ("the PCF authorizes a maximum data burst volume of its own", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultQosMayOverride.watch : Watch defaultQosMayOverride where read := valuesInMessages policyBook "default qos may override"

/-- What the PCF may do, and when. -/
def defaultQosMayBeAuthorizedTable : List CommonDuty := [
  ⟨"provides the authorized default QoS of a session rule", [[]]⟩,
  ⟨"signals the characteristics of the 5QI of the default QoS in qosChars", [["the 5QI is neither standardized nor pre-configured"]]⟩]

/-- The PCF can give the authorized default QoS with a session rule, and may signal the characteristics of a 5QI that is neither standardized nor configured beforehand in `qosChars`. (`defaultQosMayBeAuthorizedTable`) -/
abbrev defaultQosMayBeAuthorized : Rule (PolicyDeed "default qos may be authorized") where
  sources := [⟨"29.512", "4.2.6.3.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled defaultQosMayBeAuthorizedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provides the authorized default QoS of a session rule", told := [], done := true }
  broken := { nfType := "PCF", deed := "signals the characteristics of the 5QI of the default QoS in qosChars", told := [("the 5QI is neither standardized nor pre-configured", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultQosMayBeAuthorized.watch : Watch defaultQosMayBeAuthorized where read := policyDeeds "default qos may be authorized"

/-- What the PCF does, and when. -/
def signalledDefaultQosFollowsItsClauseTable : List CommonDuty := [
  ⟨"provisions the signalled QoS characteristics as 29.512 4.2.6.6.3 says", [["the authorized default QoS applies to explicitly signalled QoS characteristics"]]⟩]

/-- When the authorized default QoS uses QoS characteristics that are signalled, the PCF provisions them as 4.2.6.6.3 says. (`signalledDefaultQosFollowsItsClauseTable`) -/
abbrev signalledDefaultQosFollowsItsClause : Rule (PolicyDeed "signalled default qos follows its clause") where
  sources := [⟨"29.512", "4.2.6.3.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled signalledDefaultQosFollowsItsClauseTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions the signalled QoS characteristics as 29.512 4.2.6.6.3 says", told := [("the authorized default QoS applies to explicitly signalled QoS characteristics", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions the signalled QoS characteristics as 29.512 4.2.6.6.3 says", told := [("the authorized default QoS applies to explicitly signalled QoS characteristics", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def signalledDefaultQosFollowsItsClause.watch : Watch signalledDefaultQosFollowsItsClause where read := policyDeeds "signalled default qos follows its clause"

/-! ## Usage monitoring of the session -/

/-- What the PCF may do, and when. -/
def sessionUsageMayBeMonitoredTable : List CommonDuty := [
  ⟨"has the usage of all the traffic of the PDU session monitored", [[]]⟩,
  ⟨"has the usage of the PDU session monitored without the traffic of some service data flows", [[]]⟩,
  ⟨"controls the usage monitoring of the PDU session for each access type", [[(feature "ATSSS")]]⟩]

/-- Usage monitoring may be for all the traffic of a PDU session, or for all but that of one or more service data flows; with the feature ATSSS it may be controlled for each access type. (`sessionUsageMayBeMonitoredTable`) -/
abbrev sessionUsageMayBeMonitored : Rule (PolicyDeed "session usage may be monitored") where
  sources := [⟨"29.512", "4.2.6.3.4"⟩, ⟨"29.512", "4.2.6.3.5"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sessionUsageMayBeMonitoredTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "has the usage of all the traffic of the PDU session monitored", told := [], done := true }
  broken := { nfType := "PCF", deed := "controls the usage monitoring of the PDU session for each access type", told := [(feature "ATSSS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionUsageMayBeMonitored.watch : Watch sessionUsageMayBeMonitored where read := policyDeeds "session usage may be monitored"

/-- What a value has, and when. -/
def nonThreeGppUsageHasItsReferenceTable : List PolicyContent := [
  ⟨"SessionRule", [(feature "ATSSS"), "the usage monitoring of the PDU session differs between the 3GPP and the non-3GPP access", (notSo "the reference was supplied before")], [(["refUmN3gData"], "")]⟩]
example : contentsExist nonThreeGppUsageHasItsReferenceTable = true := by decide +kernel

/-- When the PCF determines that the usage of the session is monitored differently over 3GPP and non-3GPP access, the session rule has in `refUmN3gData` the reference to the usage monitoring data for non-3GPP access. (`nonThreeGppUsageHasItsReferenceTable`) -/
abbrev nonThreeGppUsageHasItsReference : Rule (CommonValue "non three gpp usage has its reference") where
  sources := [⟨"29.512", "4.2.6.3.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn nonThreeGppUsageHasItsReferenceTable x).isEmpty
  demands x := hasContents nonThreeGppUsageHasItsReferenceTable x
  respected := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\",\"refUmN3gData\":[\"u2\"]}", told := [(feature "ATSSS", true), ("the usage monitoring of the PDU session differs between the 3GPP and the non-3GPP access", true), ("the reference was supplied before", false)] }
  broken := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\"}", told := [(feature "ATSSS", true), ("the usage monitoring of the PDU session differs between the 3GPP and the non-3GPP access", true), ("the reference was supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nonThreeGppUsageHasItsReference.watch : Watch nonThreeGppUsageHasItsReference where read := valuesInMessages policyBook "non three gpp usage has its reference"

/-- What the SMF does, and when. -/
def oneReferenceCountsForBothAccessesTable : List CommonDuty := [
  ⟨"applies the usage monitoring data of refUmData to the 3GPP and the non-3GPP access", [[(feature "ATSSS"), (notSo "the session rule has refUmN3gData"), "the session rule has refUmData"]]⟩]

/-- When a session rule has no `refUmN3gData`, the usage monitoring data of `refUmData` is for both accesses. (`oneReferenceCountsForBothAccessesTable`) -/
abbrev oneReferenceCountsForBothAccesses : Rule (PolicyDeed "one reference counts for both accesses") where
  sources := [⟨"29.512", "4.2.6.3.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled oneReferenceCountsForBothAccessesTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "applies the usage monitoring data of refUmData to the 3GPP and the non-3GPP access", told := [(feature "ATSSS", true), ("the session rule has refUmN3gData", false), ("the session rule has refUmData", true)], done := true }
  broken := { nfType := "SMF", deed := "applies the usage monitoring data of refUmData to the 3GPP and the non-3GPP access", told := [(feature "ATSSS", true), ("the session rule has refUmN3gData", false), ("the session rule has refUmData", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneReferenceCountsForBothAccesses.watch : Watch oneReferenceCountsForBothAccesses where read := policyDeeds "one reference counts for both accesses"

/-- What a value has, and when. -/
def excludedFlowsAreNamedTable : List PolicyContent := [
  ⟨"UsageMonitoringData", ["it is for the usage of the PDU session without some service data flows", (notSo "the attributes were supplied before")], [(["exUsagePccRuleIds"], "")]⟩]
example : contentsExist excludedFlowsAreNamedTable = true := by decide +kernel

/-- When the traffic of some service data flows is left out of the usage monitoring of the session, the usage monitoring data to which the session rule refers names their PCC rules in `exUsagePccRuleIds`. (`excludedFlowsAreNamedTable`) -/
abbrev excludedFlowsAreNamed : Rule (CommonValue "excluded flows are named") where
  sources := [⟨"29.512", "4.2.6.3.5"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn excludedFlowsAreNamedTable x).isEmpty
  demands x := hasContents excludedFlowsAreNamedTable x
  respected := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\",\"exUsagePccRuleIds\":[\"r1\"]}", told := [("it is for the usage of the PDU session without some service data flows", true), ("the attributes were supplied before", false)] }
  broken := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\"}", told := [("it is for the usage of the PDU session without some service data flows", true), ("the attributes were supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def excludedFlowsAreNamed.watch : Watch excludedFlowsAreNamed where read := valuesInMessages policyBook "excluded flows are named"

/-! ## Policy control request triggers -/

/-- What the PCF may do, and when. -/
def triggersMayBeProvidedTable : List CommonDuty := [
  ⟨"provides policy control request triggers to the SMF", [[]]⟩,
  ⟨"updates the policy control request triggers", [["the PDU session is established"]]⟩,
  ⟨"removes all the policy control request triggers", [["the PCF provided policy control request triggers before"]]⟩]

/-- The PCF may provide policy control request triggers, and may update or remove them while the PDU session lasts. (`triggersMayBeProvidedTable`) -/
abbrev triggersMayBeProvided : Rule (PolicyDeed "triggers may be provided") where
  sources := [⟨"29.512", "4.2.6.4"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled triggersMayBeProvidedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provides policy control request triggers to the SMF", told := [], done := true }
  broken := { nfType := "PCF", deed := "removes all the policy control request triggers", told := [("the PCF provided policy control request triggers before", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triggersMayBeProvided.watch : Watch triggersMayBeProvided where read := policyDeeds "triggers may be provided"

/-- Triggers are in `policyCtrlReqTriggers` of the decision. When the PCF provides or updates them, the attribute has the whole list of those that apply from now on, and no other. `policy control request trigger that applies`: each of them. -/
abbrev triggersAreListedWhole : Rule (CommonValue "triggers are listed whole") where
  sources := [⟨"29.512", "4.2.6.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && !(x.knows "policy control request trigger that applies").isEmpty
  demands x := let l := (valuesThrough ["policyCtrlReqTriggers"] x.value).map plainText; let due := (x.knows "policy control request trigger that applies").map fun t => plainText (readJson t); due.all l.contains && l.all due.contains
  respected := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"PLMN_CH\",\"AC_TY_CH\"]}", told := [], known := [("policy control request trigger that applies", "\"PLMN_CH\""), ("policy control request trigger that applies", "\"AC_TY_CH\"")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"AC_TY_CH\"]}", told := [], known := [("policy control request trigger that applies", "\"PLMN_CH\""), ("policy control request trigger that applies", "\"AC_TY_CH\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triggersAreListedWhole.watch : Watch triggersAreListedWhole where read := valuesInMessages policyBook "triggers are listed whole"

/-- What a value may have, and when. -/
def triggersAreRemovedWithNullTable : List PolicyContent := [
  ⟨"SmPolicyDecision", ["the PCF removes all the policy control request triggers"], [(["policyCtrlReqTriggers"], "null")]⟩]
example : contentsExist triggersAreRemovedWithNullTable = true := by decide +kernel

/-- The PCF removes all the triggers by null in `policyCtrlReqTriggers`. (`triggersAreRemovedWithNullTable`) -/
abbrev triggersAreRemovedWithNull : Rule (CommonValue "triggers are removed with null") where
  sources := [⟨"29.512", "4.2.6.4"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn triggersAreRemovedWithNullTable x).isEmpty
  demands x := hasContents triggersAreRemovedWithNullTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":null}", told := [("the PCF removes all the policy control request triggers", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [("the PCF removes all the policy control request triggers", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triggersAreRemovedWithNull.watch : Watch triggersAreRemovedWithNull where read := valuesInMessages policyBook "triggers are removed with null"

/-- What the SMF does not do, and when. -/
def removedTriggersAreSilentTable : List CommonDuty := [
  ⟨"informs the PCF of the trigger", [["the PCF removed all the policy control request triggers", (notSo "the trigger is always reported without provisioning")]]⟩]

/-- After null in `policyCtrlReqTriggers`, the SMF informs the PCF of no trigger, except those that are always reported and need no provisioning. (`removedTriggersAreSilentTable`) -/
abbrev removedTriggersAreSilent : Rule (PolicyDeed "removed triggers are silent") where
  sources := [⟨"29.512", "4.2.6.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled removedTriggersAreSilentTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "informs the PCF of the trigger", told := [("the PCF removed all the policy control request triggers", true), ("the trigger is always reported without provisioning", false)], done := false }
  broken := { nfType := "SMF", deed := "informs the PCF of the trigger", told := [("the PCF removed all the policy control request triggers", true), ("the trigger is always reported without provisioning", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removedTriggersAreSilent.watch : Watch removedTriggersAreSilent where read := policyDeeds "removed triggers are silent"

/-- What the SMF does, and when. -/
def currentValuesAreSentTable : List CommonDuty := [
  ⟨"sends the values that now apply for the trigger in the answer", [["the notification provisions policy control request triggers", (notSo "the definition of the trigger says otherwise"), "the SMF has a value for the trigger"]]⟩]

/-- When the PCF provisions triggers with the notification of 4.2.3.2, the SMF gives in its answer the values that now apply for them, such as the access type, the RAT type or the location, unless the definition of the trigger says otherwise. (`currentValuesAreSentTable`) -/
abbrev currentValuesAreSent : Rule (PolicyDeed "current values are sent") where
  sources := [⟨"29.512", "4.2.6.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled currentValuesAreSentTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends the values that now apply for the trigger in the answer", told := [("the notification provisions policy control request triggers", true), ("the definition of the trigger says otherwise", false), ("the SMF has a value for the trigger", true)], done := true }
  broken := { nfType := "SMF", deed := "sends the values that now apply for the trigger in the answer", told := [("the notification provisions policy control request triggers", true), ("the definition of the trigger says otherwise", false), ("the SMF has a value for the trigger", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def currentValuesAreSent.watch : Watch currentValuesAreSent where read := policyDeeds "current values are sent"

/-- The answer to a notification that provisions triggers has the values that now apply in a UeCampingRep, alone or inside a report of partial success, unless the definitions of the triggers say otherwise, and has no `repPolicyCtrlReqTriggers`. -/
abbrev currentValuesAreInACampingReport : Rule (PolicySent "current values are in acamping report") where
  sources := [⟨"29.512", "4.2.6.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.answersTo [.notifyUpdate] && x.byNf && x.status == 200 && x.is "the notification provisions policy control request triggers" && !x.is "the definition of the trigger says otherwise" && x.is "the SMF has a value for the trigger"
  demands x := !x.json.has "repPolicyCtrlReqTriggers" && ((!(entriesOf x.json).isEmpty && policyBook.fitsType "UeCampingRep" x.json) || x.json.items.any (·.has "ueCampingRep"))
  respected := { sent := policyAnswer .notifyUpdate 200 "{\"ratType\":\"NR\"}", told := [("the notification provisions policy control request triggers", true), ("the SMF has a value for the trigger", true)] }
  broken := { sent := policyAnswer .notifyUpdate 200 "{\"ratType\":\"NR\",\"repPolicyCtrlReqTriggers\":[\"RAT_TY_CH\"]}", told := [("the notification provisions policy control request triggers", true), ("the SMF has a value for the trigger", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def currentValuesAreInACampingReport.watch : Watch currentValuesAreInACampingReport where read := policyMessages "current values are in acamping report"

end FiveG.SmPolicy
