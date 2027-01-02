import FiveG.SmPolicy.EnforcementWords

/-! What a policy decision of the PCF holds, how a later decision describes its changes, how PCC rules are activated, installed, modified and removed, and what the SMF does with their gates and packet filters (29.512 4.2.6.1, 4.2.6.2.1 to 4.2.6.2.3, 4.2.6.2.5). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt entriesOf)
open FiveG.CommonData

/-! ## The parts of a decision -/

/-- The policy decisions that the PCF sends, in the answer to the creation or to an update of the policy association or in the notification of an update, are in the structure SmPolicyDecision: the whole body of the answer, or `smPolicyDecision` of the notification. -/
abbrev decisionsHaveTheirStructure : Rule (PolicySent "decisions have their structure") where
  sources := [⟨"29.512", "4.2.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.byNf && (x.answersTo [.create, .update] || x.asksFor [.notifyUpdate]) && x.is "it provides policy decisions"
  demands x := (if x.isRequest then x.json.values "smPolicyDecision" else [x.json]).any fun j => j.isObject && policyBook.fitsIn 24 (one "SmPolicyDecision") j
  respected := { sent := policyAnswer .create 201 "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\"}}}", told := [("it provides policy decisions", true)] }
  broken := { sent := policyAsk .notifyUpdate "{\"resourceUri\":\"https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7\",\"pccRules\":{}}", told := [("it provides policy decisions", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionsHaveTheirStructure.watch : Watch decisionsHaveTheirStructure where read := policyMessages "decisions have their structure"

/-- What a value may have, and when. -/
def decisionMayHaveThesePartsTable : List PolicyContent := [
  ⟨"SmPolicyDecision", ["the PCF decides on session rules"], [(["sessRules"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on PCC rules"], [(["pccRules"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on QoS decisions"], [(["qosDecs"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on charging decisions"], [(["chgDecs"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on traffic control decisions"], [(["traffContDecs"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on usage monitoring decisions"], [(["umDecs"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on QoS monitoring decisions"], [(["qosMonDecs"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on conditions of PCC or session rules"], [(["conds"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on QoS characteristics of a 5QI that is neither standard nor configured beforehand"], [(["qosChars"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on the timer of reflective QoS"], [(["reflectiveQoSTimer"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on policy control request triggers"], [(["policyCtrlReqTriggers"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on the time of revalidation"], [(["revalidationTime"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on the rule data that it asks for"], [(["lastReqRuleData"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on the usage data that it asks for"], [(["lastReqUsageData"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on the default charging method"], [(["online"], ""), (["offline"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on that the session has offline charging only"], [(["offlineChOnly"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on charging information"], [(["chargingInfo"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on the restoration of the P-CSCF"], [(["pcscfRestIndication"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on information on IP indexes"], [(["ipv4Index"], ""), (["ipv6Index"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on presence reporting areas"], [(["praInfos"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on management information of the TSC user plane node"], [(["tsnBridgeManCont"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on port management information of the DS-TT port"], [(["tsnPortManContDstt"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on port management information of the NW-TT ports"], [(["tsnPortManContNwtts"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on the end of the PDU session"], [(["relCause"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on the use of the QoS flow"], [(["qosFlowUsage"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on that the PDU session is redundant"], [(["redSessIndication"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on the offloading policy of a visited PLMN"], [(["vplmnOffloadInfos"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on the policy for the management of local offloading"], [(["locOffloadInfos"], "")]⟩,
  ⟨"SmPolicyDecision", ["the PCF decides on the control of the use of the slice", (feature "NetSliceUsageCtrl")], [(["sliceUsgCtrlInfo"], "")]⟩]
example : contentsExist decisionMayHaveThesePartsTable = true := by decide +kernel

/-- A policy decision may have each of these parts, in the attribute that the table names: session rules, PCC rules, decisions on QoS, charging, traffic control, usage monitoring and QoS monitoring, conditions, QoS characteristics, the timer of reflective QoS, triggers with their time of revalidation and presence reporting areas, requests for rule data and usage data, the default charging method, offline charging only, charging information, the restoration of the P-CSCF, IP indexes, management information for the TSC user plane node and for the ports of the DS-TT and the NW-TT, the end of the session, the use of the QoS flow, the redundancy of the session, the offloading policies, and, with the feature NetSliceUsageCtrl, the control of the use of the slice. (`decisionMayHaveThesePartsTable`) -/
abbrev decisionMayHaveTheseParts : Rule (CommonValue "decision may have these parts") where
  sources := [⟨"29.512", "4.2.6.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn decisionMayHaveThesePartsTable x).isEmpty
  demands x := hasContents decisionMayHaveThesePartsTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"sessRules\":\"x\"}", told := [("the PCF decides on session rules", true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [("the PCF decides on the control of the use of the slice", true), (feature "NetSliceUsageCtrl", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionMayHaveTheseParts.watch : Watch decisionMayHaveTheseParts where read := valuesInMessages policyBook "decision may have these parts"

/-- The decision in the answer to the creation of a policy association is the full description of what the PCF decided for it: every attribute and every entry of a map that the PCF tells is there with its whole content. `decision of the PCF`: the map, or an empty text for an attribute of the decision itself, the key and the value. -/
abbrev firstDecisionIsWhole : Rule (CommonValue "first decision is whole") where
  sources := [⟨"29.512", "4.2.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && holdsIn x [inCreationAnswer] && !(x.knows "decision of the PCF").isEmpty
  demands x := (x.knows "decision of the PCF").all (addsEntry x.value)
  respected := { type := "SmPolicyDecision", value := readJson "{\"qosDecs\":{\"q1\":{\"qosId\":\"q1\",\"5qi\":7,\"arp\":{\"priorityLevel\":8,\"preemptCap\":\"NOT_PREEMPT\",\"preemptVuln\":\"PREEMPTABLE\"}}},\"offline\":true}", told := [(inCreationAnswer, true)], known := [("decision of the PCF", "{\"map\":\"qosDecs\",\"key\":\"q1\",\"value\":{\"qosId\":\"q1\",\"5qi\":7}}"), ("decision of the PCF", "{\"map\":\"\",\"key\":\"offline\",\"value\":true}")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"qosDecs\":{\"q1\":{\"qosId\":\"q1\"}}}", told := [(inCreationAnswer, true)], known := [("decision of the PCF", "{\"map\":\"qosDecs\",\"key\":\"q1\",\"value\":{\"qosId\":\"q1\",\"5qi\":7}}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstDecisionIsWhole.watch : Watch firstDecisionIsWhole where read := valuesInMessages policyBook "first decision is whole"

/-! ## How a later decision describes changes -/

/-- In the answer to an update and in the notification of an update, a new entry of a map comes under its new key with its whole content, its own identity equal to the key; a new attribute of any type comes with its whole value. This holds unless the text has a rule of its own for the data type. `new decision`: the map, or an empty text for an attribute of the decision, the key and the value. -/
abbrev newDecisionsAreGivenWhole : Rule (CommonValue "new decisions are given whole") where
  sources := [⟨"29.512", "4.2.6.1"⟩, ⟨"29.512", "4.2.6.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && (holdsIn x [inUpdateAnswer] || holdsIn x [inNotice]) && !holdsIn x ["a rule of its own says how this data type is changed"] && !(x.knows "new decision").isEmpty
  demands x := (x.knows "new decision").all (addsEntry x.value)
  respected := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r2\":{\"pccRuleId\":\"r2\",\"appId\":\"video\"}}}", told := [(inNotice, true)], known := [("new decision", "{\"map\":\"pccRules\",\"key\":\"r2\",\"value\":{\"pccRuleId\":\"r2\",\"appId\":\"video\"}}")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r2\":{\"pccRuleId\":\"r1\",\"appId\":\"video\"}}}", told := [(inUpdateAnswer, true)], known := [("new decision", "{\"map\":\"pccRules\",\"key\":\"r2\",\"value\":{\"pccRuleId\":\"r2\",\"appId\":\"video\"}}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newDecisionsAreGivenWhole.watch : Watch newDecisionsAreGivenWhole where read := valuesInMessages policyBook "new decisions are given whole"

/-- In the answer to an update and in the notification of an update, a changed entry of a map comes under its existing key, with its own identity still equal to the key, and describes what changes in it. An attribute with a structure as its value describes in the same way what changes inside. Any other changed attribute, a list included, comes with its whole new value, which takes the place of the former one; an attribute that is taken away inside an entry is null. So a PCC rule whose attributes change is given with their new values, and when only the decisions or conditions to which rules refer change, a predefined rule included, these are given in their maps. This holds unless the text has a rule of its own for the data type. `changed decision`: the map, or an empty text for an attribute of the decision, the key, and the changed parts. -/
abbrev changesAreDescribed : Rule (CommonValue "changes are described") where
  sources := [⟨"29.512", "4.2.6.1"⟩, ⟨"29.512", "4.2.6.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && (holdsIn x [inUpdateAnswer] || holdsIn x [inNotice]) && !holdsIn x ["a rule of its own says how this data type is changed"] && !(x.knows "changed decision").isEmpty
  demands x := (x.knows "changed decision").all (addsEntry x.value)
  respected := { type := "SmPolicyDecision", value := readJson "{\"qosDecs\":{\"q1\":{\"qosId\":\"q1\",\"maxbrUl\":\"5 Mbps\",\"qnc\":null}}}", told := [(inNotice, true)], known := [("changed decision", "{\"map\":\"qosDecs\",\"key\":\"q1\",\"value\":{\"maxbrUl\":\"5 Mbps\"}}")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"policyCtrlReqTriggers\":[\"PLMN_CH\"]}", told := [(inUpdateAnswer, true)], known := [("changed decision", "{\"map\":\"\",\"key\":\"policyCtrlReqTriggers\",\"value\":[\"PLMN_CH\",\"AC_TY_CH\"]}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def changesAreDescribed.watch : Watch changesAreDescribed where read := valuesInMessages policyBook "changes are described"

/-- In the answer to an update and in the notification of an update, an entry of a map that is deleted comes as null under its existing key, and an attribute that is deleted comes as null. So a PCC rule that is deactivated or removed has null as its entry. This holds unless the text has a rule of its own for the data type. `deleted decision`: the map, or an empty text for an attribute of the decision, and the key. -/
abbrev deletedDecisionsAreNull : Rule (CommonValue "deleted decisions are null") where
  sources := [⟨"29.512", "4.2.6.1"⟩, ⟨"29.512", "4.2.6.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && (holdsIn x [inUpdateAnswer] || holdsIn x [inNotice]) && !holdsIn x ["a rule of its own says how this data type is changed"] && !(x.knows "deleted decision").isEmpty
  demands x := (x.knows "deleted decision").all (deletesEntry x.value)
  respected := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":null}}", told := [(inNotice, true)], known := [("deleted decision", "{\"map\":\"pccRules\",\"key\":\"r1\"}")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\"}}}", told := [(inUpdateAnswer, true)], known := [("deleted decision", "{\"map\":\"pccRules\",\"key\":\"r1\"}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletedDecisionsAreNull.watch : Watch deletedDecisionsAreNull where read := valuesInMessages policyBook "deleted decisions are null"

/-- A decision that describes changes may leave out the entries of maps and the attributes that are neither added, nor modified, nor deleted. `unchanged decision`: the map, or an empty text for an attribute of the decision, and the key. -/
abbrev unchangedDecisionsMayBeLeftOut : Rule (CommonValue "unchanged decisions may be left out") where
  sources := [⟨"29.512", "4.2.6.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && (holdsIn x [inUpdateAnswer] || holdsIn x [inNotice]) && !(x.knows "unchanged decision").isEmpty
  demands x := (x.knows "unchanged decision").all (leavesOut x.value)
  respected := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":null}}", told := [(inNotice, true)], known := [("unchanged decision", "{\"map\":\"pccRules\",\"key\":\"r2\"}")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"offline\":true}", told := [(inNotice, true)], known := [("unchanged decision", "{\"map\":\"\",\"key\":\"offline\"}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unchangedDecisionsMayBeLeftOut.watch : Watch unchangedDecisionsMayBeLeftOut where read := valuesInMessages policyBook "unchanged decisions may be left out"

/-- The decisions of the creation that last as long as the policy association. -/
def decisionsOfTheCreation : List String := ["redSessIndication", "online", "offline", "offlineChOnly", "chargingInfo", "reflectiveQoSTimer", "ipv4Index", "ipv6Index"]

/-- After the creation of the policy association the PCF does not update the indication of a redundant session, the default charging method, the indication of offline charging only, the charging information, the timer of reflective QoS and the IP indexes (`decisionsOfTheCreation`): a later decision leaves them out or has them with the same value. `decision before`: an empty map, the attribute and its value. -/
abbrev someDecisionsAreNeverUpdated : Rule (CommonValue "some decisions are never updated") where
  sources := [⟨"29.512", "4.2.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && (holdsIn x [inUpdateAnswer] || holdsIn x [inNotice]) && (x.knows "decision before").any fun s => decisionsOfTheCreation.contains (changeParts s).2.1
  demands x := (x.knows "decision before").all fun s => let (_, k, v) := changeParts s; !decisionsOfTheCreation.contains k || (x.value.values k).all fun w => sameContent 24 v w && sameContent 24 w v
  respected := { type := "SmPolicyDecision", value := readJson "{\"offline\":true}", told := [(inNotice, true)], known := [("decision before", "{\"map\":\"\",\"key\":\"offline\",\"value\":true}")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"ipv4Index\":5}", told := [(inUpdateAnswer, true)], known := [("decision before", "{\"map\":\"\",\"key\":\"ipv4Index\",\"value\":4}")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def someDecisionsAreNeverUpdated.watch : Watch someDecisionsAreNeverUpdated where read := valuesInMessages policyBook "some decisions are never updated"

/-! ## How long decision and condition data last -/

/-- What the PCF does not do, and when. -/
def referredDataIsNotRemovedTable : List CommonDuty := [
  ⟨"removes the policy decision data or condition data from the SMF", [["a PCC rule or a session rule still refers to the data, and the reference is valid", (notSo "it is usage monitoring data to which predefined PCC rules refer")]]⟩]

/-- The PCF does not remove decision data or condition data from the SMF while a PCC rule or a session rule validly refers to it. Usage monitoring data to which predefined PCC rules refer is the exception. (`referredDataIsNotRemovedTable`) -/
abbrev referredDataIsNotRemoved : Rule (PolicyDeed "referred data is not removed") where
  sources := [⟨"29.512", "4.2.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled referredDataIsNotRemovedTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "removes the policy decision data or condition data from the SMF", told := [("a PCC rule or a session rule still refers to the data, and the reference is valid", true), ("it is usage monitoring data to which predefined PCC rules refer", false)], done := false }
  broken := { nfType := "PCF", deed := "removes the policy decision data or condition data from the SMF", told := [("a PCC rule or a session rule still refers to the data, and the reference is valid", true), ("it is usage monitoring data to which predefined PCC rules refer", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referredDataIsNotRemoved.watch : Watch referredDataIsNotRemoved where read := policyDeeds "referred data is not removed"

/-- What the PCF does, and when. -/
def unusedDataIsRemovedTable : List CommonDuty := [
  ⟨"removes the policy decision data or condition data from the SMF", [["the PCF removes all the PCC and session rules that refer to the data", (notSo "the PCF determines that the data is for future PCC or session rules")]]⟩]

/-- When the PCF removes all the PCC and session rules that refer to some decision data or condition data, it removes this data too, unless it determines that the data is for future rules. (`unusedDataIsRemovedTable`) -/
abbrev unusedDataIsRemoved : Rule (PolicyDeed "unused data is removed") where
  sources := [⟨"29.512", "4.2.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled unusedDataIsRemovedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "removes the policy decision data or condition data from the SMF", told := [("the PCF removes all the PCC and session rules that refer to the data", true), ("the PCF determines that the data is for future PCC or session rules", false)], done := true }
  broken := { nfType := "PCF", deed := "removes the policy decision data or condition data from the SMF", told := [("the PCF removes all the PCC and session rules that refer to the data", true), ("the PCF determines that the data is for future PCC or session rules", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def unusedDataIsRemoved.watch : Watch unusedDataIsRemoved where read := policyDeeds "unused data is removed"

/-- What the PCF may do, and when. -/
def dataForFutureRulesMayStayTable : List CommonDuty := [
  ⟨"keeps the policy decision data or condition data valid", [["the PCF removes all the PCC and session rules that refer to the data", "the PCF determines that the data is for future PCC or session rules"], ["the data stays applicable in the SMF after its rules failed", "the PCF determines that the data is for future PCC or session rules"]]⟩]

/-- The PCF may keep decision data or condition data valid when it determines that future PCC or session rules will use it: when it removes all the rules that refer to it, and when the data remained in the SMF after the rules that refer to it failed. (`dataForFutureRulesMayStayTable`) -/
abbrev dataForFutureRulesMayStay : Rule (PolicyDeed "data for future rules may stay") where
  sources := [⟨"29.512", "4.2.6.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled dataForFutureRulesMayStayTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "keeps the policy decision data or condition data valid", told := [("the PCF removes all the PCC and session rules that refer to the data", true), ("the PCF determines that the data is for future PCC or session rules", true)], done := true }
  broken := { nfType := "PCF", deed := "keeps the policy decision data or condition data valid", told := [("the data stays applicable in the SMF after its rules failed", true), ("the PCF determines that the data is for future PCC or session rules", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataForFutureRulesMayStay.watch : Watch dataForFutureRulesMayStay where read := policyDeeds "data for future rules may stay"

/-- What the SMF may do, and when. -/
def dataOfFailedRulesMayStayTable : List CommonDuty := [
  ⟨"keeps the policy decision data or condition data applicable until the PCF removes it", [["the SMF accepted the notification, or kept the policy association after the answer", "the data is referred to by new PCC or session rules that could not be installed or activated"]]⟩]

/-- When the installation or activation of new PCC rules, or the installation of new session rules, fails, these rules are removed; the decision data and condition data to which they refer may stay applicable in the SMF until the PCF removes it, if the SMF accepted the notification, or kept the policy association after the answer. (`dataOfFailedRulesMayStayTable`) -/
abbrev dataOfFailedRulesMayStay : Rule (PolicyDeed "data of failed rules may stay") where
  sources := [⟨"29.512", "4.2.6.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled dataOfFailedRulesMayStayTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "keeps the policy decision data or condition data applicable until the PCF removes it", told := [("the SMF accepted the notification, or kept the policy association after the answer", true), ("the data is referred to by new PCC or session rules that could not be installed or activated", true)], done := true }
  broken := { nfType := "SMF", deed := "keeps the policy decision data or condition data applicable until the PCF removes it", told := [("the SMF accepted the notification, or kept the policy association after the answer", true), ("the data is referred to by new PCC or session rules that could not be installed or activated", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataOfFailedRulesMayStay.watch : Watch dataOfFailedRulesMayStay where read := policyDeeds "data of failed rules may stay"

/-- What the PCF does, and when. -/
def leftDataIsRemovedAtOnceTable : List CommonDuty := [
  ⟨"removes immediately the policy decision data or condition data from the SMF", [["the data stays applicable in the SMF after its rules failed", (notSo "the PCF determines that the data is for future PCC or session rules")]]⟩]

/-- Decision data or condition data that stays applicable in the SMF after its rules failed is removed by the PCF immediately, unless the PCF determines that it is for future PCC or session rules. (`leftDataIsRemovedAtOnceTable`) -/
abbrev leftDataIsRemovedAtOnce : Rule (PolicyDeed "left data is removed at once") where
  sources := [⟨"29.512", "4.2.6.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled leftDataIsRemovedAtOnceTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "removes immediately the policy decision data or condition data from the SMF", told := [("the data stays applicable in the SMF after its rules failed", true), ("the PCF determines that the data is for future PCC or session rules", false)], done := true }
  broken := { nfType := "PCF", deed := "removes immediately the policy decision data or condition data from the SMF", told := [("the data stays applicable in the SMF after its rules failed", true), ("the PCF determines that the data is for future PCC or session rules", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def leftDataIsRemovedAtOnce.watch : Watch leftDataIsRemovedAtOnce where read := policyDeeds "left data is removed at once"

/-! ## Operations on PCC rules -/

/-- What the PCF may do, and when. -/
def severalRulesMayBeHandledTogetherTable : List CommonDuty := [
  ⟨"acts on a group of PCC rules", [[]]⟩,
  ⟨"combines several operations on PCC rules in one message", [[]]⟩]

/-- The PCF may act on one PCC rule or on a group of them, and may put several operations on PCC rules, be they activations, installations, modifications or removals, in one message. (`severalRulesMayBeHandledTogetherTable`) -/
abbrev severalRulesMayBeHandledTogether : Rule (PolicyDeed "several rules may be handled together") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled severalRulesMayBeHandledTogetherTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "acts on a group of PCC rules", told := [], done := true }
  broken := { nfType := "PCF", deed := "combines several operations on PCC rules in one message", told := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalRulesMayBeHandledTogether.watch : Watch severalRulesMayBeHandledTogether where read := policyDeeds "several rules may be handled together"

/-- Each PCC rule on which the PCF acts is in `pccRules` of the decision under its identity as the key: as a PccRule when it is activated, installed or modified, as null when it is deactivated or removed. -/
abbrev handledRulesAreInTheirMap : Rule (CommonValue "handled rules are in their map") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && !(x.knows "PCC rule to activate, install or modify" ++ x.knows "PCC rule to deactivate or remove").isEmpty
  demands x := (x.knows "PCC rule to activate, install or modify").all (fun r => (entryOf x.value "pccRules" (plainText (readJson r))).any fun e => textIn e "pccRuleId" == plainText (readJson r)) && (x.knows "PCC rule to deactivate or remove").all fun r => (entryOf x.value "pccRules" (plainText (readJson r))).any (· matches .null)
  respected := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\"},\"r2\":null}}", told := [], known := [("PCC rule to activate, install or modify", "\"r1\""), ("PCC rule to deactivate or remove", "\"r2\"")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\"}}}", told := [], known := [("PCC rule to deactivate or remove", "\"r1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handledRulesAreInTheirMap.watch : Watch handledRulesAreInTheirMap where read := valuesInMessages policyBook "handled rules are in their map"

/-- To activate a predefined PCC rule, the PCF gives its identity in `pccRuleId`, and `refCondData` if the rule is under a condition; the PccRule has nothing else. -/
abbrev predefinedRulesAreOnlyNamed : Rule (CommonValue "predefined rules are only named") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "PccRule" && holdsIn x ["it activates a predefined PCC rule"]
  demands x := x.value.has "pccRuleId" && (entriesOf x.value).all (fun (n, _) => ["pccRuleId", "refCondData"].contains n) && (!holdsIn x ["the predefined PCC rule is under a condition of the PCF"] || x.value.has "refCondData")
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"base1\",\"refCondData\":\"k1\"}", told := [("it activates a predefined PCC rule", true), ("the predefined PCC rule is under a condition of the PCF", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"base1\",\"precedence\":10}", told := [("it activates a predefined PCC rule", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def predefinedRulesAreOnlyNamed.watch : Watch predefinedRulesAreOnlyNamed where read := valuesInMessages policyBook "predefined rules are only named"

/-- The sender tells whether this object of the decision was provisioned before. Nothing was before the answer to the creation. -/
def wasNotBefore {a : String} (x : CommonValue a) (map key : String) : Bool := x.told.contains (key ++ " of " ++ map ++ " was provisioned before", false) || (holdsIn x [inCreationAnswer] && !x.told.contains (key ++ " of " ++ map ++ " was provisioned before", true))

/-- What a PCC rule or a session rule of a decision refers to is in the decision, if it was not provisioned before, whether the rule is activated, installed or changed to a new reference (`decisionLinks`): the QoS data and the alternative QoS parameter sets in `qosDecs`, the traffic control data in `traffContDecs`, the charging data in `chgDecs`, the usage monitoring data in `umDecs`, those for non-3GPP access included, the QoS monitoring data in `qosMonDecs`, the condition data in `conds`. -/
abbrev referredDataIsProvided : Rule (CommonValue "referred data is provided") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩, ⟨"29.512", "4.2.6.2.3"⟩, ⟨"29.512", "4.2.6.2.6.1"⟩, ⟨"29.512", "4.2.6.2.7"⟩, ⟨"29.512", "4.2.6.2.17"⟩, ⟨"29.512", "4.2.6.3.1"⟩, ⟨"29.512", "4.2.6.3.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && (referredIn x.value).any fun (m, k) => wasNotBefore x m k
  demands x := (referredIn x.value).all fun (m, k) => !wasNotBefore x m k || holdsObject x.value m k
  respected := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\",\"refQosData\":[\"q1\"],\"refTcData\":[\"t1\"]}},\"qosDecs\":{\"q1\":{\"qosId\":\"q1\"}}}", told := [("q1 of qosDecs was provisioned before", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\",\"refQosData\":[\"q1\"]}}}", told := [(inCreationAnswer, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def referredDataIsProvided.watch : Watch referredDataIsProvided where read := valuesInMessages policyBook "referred data is provided"

/-- What a value has, and when. -/
def newRuleHasItsPartsTable : List PolicyContent := [
  ⟨"PccRule", ["it installs a dynamic PCC rule"], [(["flowInfos"], ""), (["appId"], "")]⟩,
  ⟨"PccRule", ["it installs a dynamic PCC rule"], [(["refQosData"], "")]⟩,
  ⟨"PccRule", ["it installs a dynamic PCC rule"], [(["refTcData"], "")]⟩,
  ⟨"PccRule", ["the PCF provides the authorized QoS of the PCC rule", (notSo "it activates a predefined PCC rule")], [(["refQosData"], "")]⟩]
example : contentsExist newRuleHasItsPartsTable = true := by decide +kernel

/-- A dynamic PCC rule that is installed has its flow information or its application identity, a reference to QoS data and a reference to traffic control data. A rule for which the PCF provides the authorized QoS has the reference to this QoS data. (`newRuleHasItsPartsTable`) -/
abbrev newRuleHasItsParts : Rule (CommonValue "new rule has its parts") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩, ⟨"29.512", "4.2.6.2.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn newRuleHasItsPartsTable x).isEmpty
  demands x := hasContents newRuleHasItsPartsTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\"}],\"refQosData\":[\"q1\"],\"refTcData\":[\"t1\"]}", told := [("it installs a dynamic PCC rule", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [("the PCF provides the authorized QoS of the PCC rule", true), ("it activates a predefined PCC rule", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newRuleHasItsParts.watch : Watch newRuleHasItsParts where read := valuesInMessages policyBook "new rule has its parts"

/-- A dynamic PCC rule that is installed has either flow information or an application identity, not both. -/
abbrev newRuleIdentifiesItsTrafficInOneWay : Rule (CommonValue "new rule identifies its traffic in one way") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "PccRule" && holdsIn x ["it installs a dynamic PCC rule"]
  demands x := !(x.value.has "flowInfos" && x.value.has "appId")
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"appId\":\"video\",\"refQosData\":[\"q1\"],\"refTcData\":[\"t1\"]}", told := [("it installs a dynamic PCC rule", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"appId\":\"video\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\"}]}", told := [("it installs a dynamic PCC rule", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newRuleIdentifiesItsTrafficInOneWay.watch : Watch newRuleIdentifiesItsTrafficInOneWay where read := valuesInMessages policyBook "new rule identifies its traffic in one way"

/-- How many references a dynamic PCC rule may have in each of these attributes, and the circumstances. -/
def referenceCounts : List (String × List String × Nat) := [("refQosData", [], 1), ("refTcData", [], 1), ("refChgData", [], 1), ("refUmData", [], 1), ("refQosMon", [notSo (feature "EnQoSMon")], 1), ("refQosMon", [], 3)]

/-- A dynamic PCC rule refers to at most one QoS data, one traffic control data, one charging data and one usage monitoring data, and to one QoS monitoring data, or up to three with the feature EnQoSMon (`referenceCounts`). -/
abbrev rulesHaveFewReferences : Rule (CommonValue "rules have few references") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "PccRule" && !holdsIn x ["it activates a predefined PCC rule"] && referenceCounts.any fun (n, c, _) => x.value.has n && holdsIn x c
  demands x := referenceCounts.all fun (n, c, most) => !holdsIn x c || countIn x.value n ≤ most
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refQosData\":[\"q1\"],\"refQosMon\":[\"m1\",\"m2\"]}", told := [(feature "EnQoSMon", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refQosMon\":[\"m1\",\"m2\"]}", told := [(feature "EnQoSMon", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rulesHaveFewReferences.watch : Watch rulesHaveFewReferences where read := valuesInMessages policyBook "rules have few references"

/-- What a value may have, and when. -/
def newRuleMayHaveMoreTable : List PolicyContent := [
  ⟨"PccRule", ["it installs a dynamic PCC rule", "the PCF decides so for the PCC rule: precedence"], [(["precedence"], "")]⟩,
  ⟨"PccRule", ["it installs a dynamic PCC rule", "the PCF decides so for the PCC rule: alternative QoS"], [(["refAltQosParams"], "")]⟩,
  ⟨"PccRule", ["it installs a dynamic PCC rule", "the PCF decides so for the PCC rule: charging"], [(["refChgData"], "")]⟩,
  ⟨"PccRule", ["it installs a dynamic PCC rule", "the PCF decides so for the PCC rule: usage monitoring"], [(["refUmData"], "")]⟩,
  ⟨"PccRule", ["it installs a dynamic PCC rule", "the PCF decides so for the PCC rule: QoS monitoring"], [(["refQosMon"], "")]⟩,
  ⟨"PccRule", ["it installs a dynamic PCC rule", "the PCF decides so for the PCC rule: condition"], [(["refCondData"], "")]⟩,
  ⟨"PccRule", ["it installs a dynamic PCC rule", "the PCF decides so for the PCC rule: traffic parameters", (feature "PowerSaving")], [(["traffParaData"], "")]⟩]
example : contentsExist newRuleMayHaveMoreTable = true := by decide +kernel

/-- A dynamic PCC rule that is installed may also have its precedence, references to alternative QoS parameter sets, to charging data, to usage monitoring data, to QoS monitoring data and to condition data, and, with the feature PowerSaving, traffic parameters. (`newRuleMayHaveMoreTable`) -/
abbrev newRuleMayHaveMore : Rule (CommonValue "new rule may have more") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn newRuleMayHaveMoreTable x).isEmpty
  demands x := hasContents newRuleMayHaveMoreTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"precedence\":10}", told := [("it installs a dynamic PCC rule", true), ("the PCF decides so for the PCC rule: precedence", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [("it installs a dynamic PCC rule", true), ("the PCF decides so for the PCC rule: traffic parameters", true), (feature "PowerSaving", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newRuleMayHaveMore.watch : Watch newRuleMayHaveMore where read := valuesInMessages policyBook "new rule may have more"

/-- The precedences of the PCC rules of a decision whose packet filters, of IP or of Ethernet, are to be signalled to the UE. -/
def signalledPrecedences (j : Json) : List String := ((j.values "pccRules").flatMap entriesOf).filterMap fun (_, r) =>
  if (r.values "flowInfos").any (fun l => l.items.any fun f => (f.has "flowDescription" || f.has "ethFlowDescription") && textIn f "packetFilterUsage" == "true") then (r.values "precedence").head?.map plainText else none

/-- Within a PDU session, the PCC rules that have a packet filter of `flowDescription` or `ethFlowDescription` with `packetFilterUsage` true have different precedences. `precedence of another PCC rule with signalled packet filters`: one that the session has already. -/
abbrev signalledRulesDifferInPrecedence : Rule (CommonValue "signalled rules differ in precedence") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && !(signalledPrecedences x.value).isEmpty
  demands x := allDiffer (signalledPrecedences x.value) && (signalledPrecedences x.value).all fun p => !(x.knows "precedence of another PCC rule with signalled packet filters").contains p
  respected := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\",\"precedence\":10,\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\",\"packetFilterUsage\":true}]},\"r2\":{\"pccRuleId\":\"r2\",\"precedence\":11,\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\",\"packetFilterUsage\":true}]},\"r3\":{\"pccRuleId\":\"r3\",\"precedence\":10,\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\",\"packetFilterUsage\":false}]}}}", told := [], known := [("precedence of another PCC rule with signalled packet filters", "12")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\",\"precedence\":10,\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\",\"packetFilterUsage\":true}]},\"r2\":{\"pccRuleId\":\"r2\",\"precedence\":10,\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\",\"packetFilterUsage\":true}]}}}", told := [] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def signalledRulesDifferInPrecedence.watch : Watch signalledRulesDifferInPrecedence where read := valuesInMessages policyBook "signalled rules differ in precedence"

/-- What the SMF does, and when. -/
def attributesLeftOutStayValidTable : List CommonDuty := [
  ⟨"keeps the attribute of the PCC rule as it was supplied", [["a modification of the PCC rule leaves the attribute out"]]⟩]

/-- An attribute that was supplied before for a PCC rule and is not in the modified rule stays valid in the SMF. (`attributesLeftOutStayValidTable`) -/
abbrev attributesLeftOutStayValid : Rule (PolicyDeed "attributes left out stay valid") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled attributesLeftOutStayValidTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "keeps the attribute of the PCC rule as it was supplied", told := [("a modification of the PCC rule leaves the attribute out", true)], done := true }
  broken := { nfType := "SMF", deed := "keeps the attribute of the PCC rule as it was supplied", told := [("a modification of the PCC rule leaves the attribute out", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesLeftOutStayValid.watch : Watch attributesLeftOutStayValid where read := policyDeeds "attributes left out stay valid"

/-- What the PCF may do, and when. -/
def decisionDataMayBeReplacedWholeTable : List CommonDuty := [
  ⟨"replaces the decision data or condition data of a PCC rule with other data by a new reference", [[]]⟩]

/-- The PCF may replace decision data or condition data as a whole: it gives the PCC rule a reference to other data, which it provides if it did not before. (`decisionDataMayBeReplacedWholeTable`) -/
abbrev decisionDataMayBeReplacedWhole : Rule (PolicyDeed "decision data may be replaced whole") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled decisionDataMayBeReplacedWholeTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "replaces the decision data or condition data of a PCC rule with other data by a new reference", told := [], done := true }
  broken := { nfType := "PCF", deed := "replaces the decision data or condition data of a PCC rule with other data by a new reference", told := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionDataMayBeReplacedWhole.watch : Watch decisionDataMayBeReplacedWhole where read := policyDeeds "decision data may be replaced whole"

/-! ## The default QoS flow and the packet filters -/

/-- What the SMF does, and when. -/
def defaultFlowHasARuleTable : List CommonDuty := [
  ⟨"has at least one active PCC rule bound to the default QoS flow of the PDU session", [[]]⟩,
  ⟨"activates at least one predefined PCC rule unknown to the PCF", [["the PCF provisions no PCC rule"]]⟩,
  ⟨"binds this predefined PCC rule to the default QoS flow", [["the PCF provisions no PCC rule"]]⟩]

/-- The SMF makes sure that at least one PCC rule bound to the default QoS flow is active for the PDU session. If the PCF provisions no PCC rule, the SMF activates at least one predefined PCC rule that the PCF does not know and binds it to the default QoS flow. (`defaultFlowHasARuleTable`) -/
abbrev defaultFlowHasARule : Rule (PolicyDeed "default flow has arule") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled defaultFlowHasARuleTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "has at least one active PCC rule bound to the default QoS flow of the PDU session", told := [], done := true }
  broken := { nfType := "SMF", deed := "binds this predefined PCC rule to the default QoS flow", told := [("the PCF provisions no PCC rule", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultFlowHasARule.watch : Watch defaultFlowHasARule where read := policyDeeds "default flow has arule"

/-- What the PCF does, and when. -/
def guaranteedDefaultFlowHasOneRuleTable : List CommonDuty := [
  ⟨"indicates as 29.512 4.2.6.2.10 says that exactly one PCC rule is bound to the default QoS flow", [["the authorized default QoS has a 5QI of the type GBR or delay-critical GBR"]]⟩]

/-- If the authorized default QoS is of the type GBR or delay-critical GBR, the PCF indicates, as 4.2.6.2.10 says, that one PCC rule and only one is bound to the default QoS flow. (`guaranteedDefaultFlowHasOneRuleTable`) -/
abbrev guaranteedDefaultFlowHasOneRule : Rule (PolicyDeed "guaranteed default flow has one rule") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled guaranteedDefaultFlowHasOneRuleTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "indicates as 29.512 4.2.6.2.10 says that exactly one PCC rule is bound to the default QoS flow", told := [("the authorized default QoS has a 5QI of the type GBR or delay-critical GBR", true)], done := true }
  broken := { nfType := "PCF", deed := "indicates as 29.512 4.2.6.2.10 says that exactly one PCC rule is bound to the default QoS flow", told := [("the authorized default QoS has a 5QI of the type GBR or delay-critical GBR", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def guaranteedDefaultFlowHasOneRule.watch : Watch guaranteedDefaultFlowHasOneRule where read := policyDeeds "guaranteed default flow has one rule"

/-- What the SMF does not do, and when. -/
def guaranteedDefaultFlowTakesNoOtherRuleTable : List CommonDuty := [
  ⟨"binds the PCC rule to the default QoS flow", [["the authorized default QoS has a 5QI of the type GBR or delay-critical GBR", (notSo "the PCF indicated that the PCC rule is bound to the default QoS flow")]]⟩]

/-- The SMF binds no PCC rule to a default QoS flow with a 5QI of the type GBR or delay-critical GBR other than the one that the PCF indicated. (`guaranteedDefaultFlowTakesNoOtherRuleTable`) -/
abbrev guaranteedDefaultFlowTakesNoOtherRule : Rule (PolicyDeed "guaranteed default flow takes no other rule") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled guaranteedDefaultFlowTakesNoOtherRuleTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "binds the PCC rule to the default QoS flow", told := [("the authorized default QoS has a 5QI of the type GBR or delay-critical GBR", true), ("the PCF indicated that the PCC rule is bound to the default QoS flow", false)], done := false }
  broken := { nfType := "SMF", deed := "binds the PCC rule to the default QoS flow", told := [("the authorized default QoS has a 5QI of the type GBR or delay-critical GBR", true), ("the PCF indicated that the PCC rule is bound to the default QoS flow", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def guaranteedDefaultFlowTakesNoOtherRule.watch : Watch guaranteedDefaultFlowTakesNoOtherRule where read := policyDeeds "guaranteed default flow takes no other rule"

/-- What the SMF does, and when. -/
def packetFiltersFollowTheBindingTable : List CommonDuty := [
  ⟨"signals packet filters to the UE that reflect the binding of the PCC rule to its QoS flow", [[(notSo "the packet filter inspects further than what can be signalled to the UE")]]⟩,
  ⟨"signals the packet filter explicitly to the UE", [["`packetFilterUsage` of the packet filter is true"]]⟩]

/-- The packet filters that the SMF signals to the UE reflect the binding of the PCC rules to QoS flows, except for those that inspect further than can be signalled. A packet filter with `packetFilterUsage` true is explicitly signalled. (`packetFiltersFollowTheBindingTable`) -/
abbrev packetFiltersFollowTheBinding : Rule (PolicyDeed "packet filters follow the binding") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled packetFiltersFollowTheBindingTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "signals packet filters to the UE that reflect the binding of the PCC rule to its QoS flow", told := [("the packet filter inspects further than what can be signalled to the UE", false)], done := true }
  broken := { nfType := "SMF", deed := "signals the packet filter explicitly to the UE", told := [("`packetFilterUsage` of the packet filter is true", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetFiltersFollowTheBinding.watch : Watch packetFiltersFollowTheBinding where read := policyDeeds "packet filters follow the binding"

/-- What the SMF may do, and when. -/
def redundantFiltersMayBeSignalledTable : List CommonDuty := [
  ⟨"signals the packet filter explicitly to the UE", [[(notSo "`packetFilterUsage` of the packet filter is true"), "the packet filter is redundant for the mapping of traffic"]]⟩]

/-- Whether a packet filter that is redundant for the mapping of traffic is signalled to the UE is the decision of the SMF when `packetFilterUsage` is absent or false. (`redundantFiltersMayBeSignalledTable`) -/
abbrev redundantFiltersMayBeSignalled : Rule (PolicyDeed "redundant filters may be signalled") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled redundantFiltersMayBeSignalledTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "signals the packet filter explicitly to the UE", told := [("`packetFilterUsage` of the packet filter is true", false), ("the packet filter is redundant for the mapping of traffic", true)], done := true }
  broken := { nfType := "SMF", deed := "signals the packet filter explicitly to the UE", told := [("`packetFilterUsage` of the packet filter is true", false), ("the packet filter is redundant for the mapping of traffic", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def redundantFiltersMayBeSignalled.watch : Watch redundantFiltersMayBeSignalled where read := policyDeeds "redundant filters may be signalled"

/-- What the SMF does not do, and when. -/
def defaultRuleHasItsPacketFiltersTable : List CommonDuty := [
  ⟨"gives this packet filter set to the default QoS rule", [[(notSo "the packet filter set allows all uplink packets"), (notSo "the packet filter set is generated from the uplink packet filters, and the downlink ones if available, whose `packetFilterUsage` is true")]]⟩]

/-- The packet filter set of the default QoS rule either allows all uplink packets, or is generated from the uplink packet filters, and the downlink ones if there are some, that have `packetFilterUsage` true; the SMF uses no other. (`defaultRuleHasItsPacketFiltersTable`) -/
abbrev defaultRuleHasItsPacketFilters : Rule (PolicyDeed "default rule has its packet filters") where
  sources := [⟨"29.512", "4.2.6.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled defaultRuleHasItsPacketFiltersTable
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "gives this packet filter set to the default QoS rule", told := [("the packet filter set allows all uplink packets", false), ("the packet filter set is generated from the uplink packet filters, and the downlink ones if available, whose `packetFilterUsage` is true", false)], done := false }
  broken := { nfType := "SMF", deed := "gives this packet filter set to the default QoS rule", told := [("the packet filter set allows all uplink packets", false), ("the packet filter set is generated from the uplink packet filters, and the downlink ones if available, whose `packetFilterUsage` is true", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultRuleHasItsPacketFilters.watch : Watch defaultRuleHasItsPacketFilters where read := policyDeeds "default rule has its packet filters"

/-! ## Gates, authorized QoS and usage monitoring of a PCC rule -/

/-- Whether `flowStatus` of a traffic control decision leaves the gate of this direction open. Without the attribute, the gate is open. -/
def opensGate (j : Json) (direction : String) : Bool := match textIn j "flowStatus" with
  | "DISABLED" => false
  | "ENABLED-UPLINK" => direction == "uplink"
  | "ENABLED-DOWNLINK" => direction == "downlink"
  | _ => true

/-- `flowStatus` of the traffic control data to which a PCC rule refers says for which directions the gate is open and for which it is closed: the uplink gate for uplink flows, the downlink gate for downlink flows, and the gate for the traffic of an application. `open gate`, `closed gate`: uplink or downlink, as the PCF decided it. The attribute may be left out where its default value, or the value supplied before, already says this. -/
abbrev flowStatusDescribesTheGates : Rule (CommonValue "flow status describes the gates") where
  sources := [⟨"29.512", "4.2.6.2.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "TrafficControlData" && (x.value.has "flowStatus" || !holdsIn x [suppliedBefore "flowStatus"]) && !(x.knows "open gate" ++ x.knows "closed gate").isEmpty
  demands x := (x.knows "open gate").all (fun d => opensGate x.value (plainText (readJson d))) && (x.knows "closed gate").all fun d => !opensGate x.value (plainText (readJson d))
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"flowStatus\":\"ENABLED-UPLINK\"}", told := [], known := [("open gate", "\"uplink\""), ("closed gate", "\"downlink\"")] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"flowStatus\":\"ENABLED\"}", told := [], known := [("closed gate", "\"downlink\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flowStatusDescribesTheGates.watch : Watch flowStatusDescribesTheGates where read := valuesInMessages policyBook "flow status describes the gates"

/-- What the SMF or the UPF does, and when. -/
def gatesRuleThePacketsTable : List CommonDuty := [
  ⟨"lets the service data flow pass", [["the gate of the PCC rule is open"]]⟩,
  ⟨"discards the service data flow", [["the gate of the PCC rule is closed"]]⟩]

/-- The command to open a gate lets the packets of the service data flow pass; the command to close it stops them: the UPF drops them all. The SMF enforces the gate and the UPF applies it. (`gatesRuleThePacketsTable`) -/
abbrev gatesRuleThePackets : Rule (PolicyDeed "gates rule the packets") where
  sources := [⟨"29.512", "4.2.6.2.2"⟩]
  strength := .must
  actors := ["SMF", "UPF"]
  applies x := x.isNf ["SMF", "UPF"] && x.isCalled gatesRuleThePacketsTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "lets the service data flow pass", told := [("the gate of the PCC rule is open", true)], done := true }
  broken := { nfType := "SMF", deed := "discards the service data flow", told := [("the gate of the PCC rule is closed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def gatesRuleThePackets.watch : Watch gatesRuleThePackets where read := policyDeeds "gates rule the packets"

/-- What the SMF does, and when. -/
def qosOfARuleReachesEachSideTable : List CommonDuty := [
  ⟨"derives the QoS profile for the access network from the QoS of the PCC rule", [["the PCF provided the authorized QoS of the PCC rule", "a QoS profile applies"]]⟩,
  ⟨"derives the QoS rule for the UE from the QoS of the PCC rule", [["the PCF provided the authorized QoS of the PCC rule", "a QoS rule applies"]]⟩,
  ⟨"derives the QoS information with the packet detection rules for the UPF from the QoS of the PCC rule", [["the PCF provided the authorized QoS of the PCC rule"]]⟩]

/-- From the authorized QoS of a PCC rule the SMF derives the QoS profile for the access network, if there is one to send, the QoS rule for the UE, if there is one to send, and the QoS information with the packet detection rules for the UPF. (`qosOfARuleReachesEachSideTable`) -/
abbrev qosOfARuleReachesEachSide : Rule (PolicyDeed "qos of arule reaches each side") where
  sources := [⟨"29.512", "4.2.6.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled qosOfARuleReachesEachSideTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "derives the QoS profile for the access network from the QoS of the PCC rule", told := [("the PCF provided the authorized QoS of the PCC rule", true), ("a QoS profile applies", true)], done := true }
  broken := { nfType := "SMF", deed := "derives the QoS information with the packet detection rules for the UPF from the QoS of the PCC rule", told := [("the PCF provided the authorized QoS of the PCC rule", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosOfARuleReachesEachSide.watch : Watch qosOfARuleReachesEachSide where read := policyDeeds "qos of arule reaches each side"

/-- What the PCF may do, and when. -/
def qosMayBeGivenPerRuleTable : List CommonDuty := [
  ⟨"provides the authorized QoS of a PCC rule", [[]]⟩]

/-- The PCF may provide the authorized QoS for a PCC rule. (`qosMayBeGivenPerRuleTable`) -/
abbrev qosMayBeGivenPerRule : Rule (PolicyDeed "qos may be given per rule") where
  sources := [⟨"29.512", "4.2.6.2.3"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled qosMayBeGivenPerRuleTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provides the authorized QoS of a PCC rule", told := [], done := true }
  broken := { nfType := "PCF", deed := "provides the authorized QoS of a PCC rule", told := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosMayBeGivenPerRule.watch : Watch qosMayBeGivenPerRule where read := policyDeeds "qos may be given per rule"

/-- What a value has, and when. -/
def qosOfARuleIsInQosDataTable : List PolicyContent := [
  ⟨"SmPolicyDecision", ["the PCF provides the authorized QoS of a PCC rule that it provisions", (notSo "the QoS data was provisioned before")], [(["qosDecs", "*", "qosId"], "")]⟩]
example : contentsExist qosOfARuleIsInQosDataTable = true := by decide +kernel

/-- The authorized QoS that the PCF provides for a PCC rule of its own is in a QosData of `qosDecs`. (`qosOfARuleIsInQosDataTable`) -/
abbrev qosOfARuleIsInQosData : Rule (CommonValue "qos of arule is in qos data") where
  sources := [⟨"29.512", "4.2.6.2.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn qosOfARuleIsInQosDataTable x).isEmpty
  demands x := hasContents qosOfARuleIsInQosDataTable x
  respected := { type := "SmPolicyDecision", value := readJson "{\"qosDecs\":{\"q1\":{\"qosId\":\"q1\"}}}", told := [("the PCF provides the authorized QoS of a PCC rule that it provisions", true), ("the QoS data was provisioned before", false)] }
  broken := { type := "SmPolicyDecision", value := readJson "{}", told := [("the PCF provides the authorized QoS of a PCC rule that it provisions", true), ("the QoS data was provisioned before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qosOfARuleIsInQosData.watch : Watch qosOfARuleIsInQosData where read := valuesInMessages policyBook "qos of arule is in qos data"

/-- What the SMF or the PCF may do, and when. -/
def usageMayBeMonitoredPerRuleTable : List CommonDuty := [
  ⟨"monitors the usage of the service data flows of one or more PCC rules", [[]]⟩]

/-- Usage monitoring may be performed for the service data flows of one or more PCC rules. (`usageMayBeMonitoredPerRuleTable`) -/
abbrev usageMayBeMonitoredPerRule : Rule (PolicyDeed "usage may be monitored per rule") where
  sources := [⟨"29.512", "4.2.6.2.5"⟩]
  strength := .may
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.isCalled usageMayBeMonitoredPerRuleTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "monitors the usage of the service data flows of one or more PCC rules", told := [], done := true }
  broken := { nfType := "SMF", deed := "monitors the usage of the service data flows of one or more PCC rules", told := [], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageMayBeMonitoredPerRule.watch : Watch usageMayBeMonitoredPerRule where read := policyDeeds "usage may be monitored per rule"

/-- What a value has, and when. -/
def monitoredRuleRefersToItsInstanceTable : List PolicyContent := [
  ⟨"PccRule", ["usage monitoring applies to the dynamic PCC rule", (notSo "the reference was supplied before")], [(["refUmData"], "")]⟩]
example : contentsExist monitoredRuleRefersToItsInstanceTable = true := by decide +kernel

/-- A dynamic PCC rule under usage monitoring has the reference to its instance of usage monitoring in `refUmData`. (`monitoredRuleRefersToItsInstanceTable`) -/
abbrev monitoredRuleRefersToItsInstance : Rule (CommonValue "monitored rule refers to its instance") where
  sources := [⟨"29.512", "4.2.6.2.5"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn monitoredRuleRefersToItsInstanceTable x).isEmpty
  demands x := hasContents monitoredRuleRefersToItsInstanceTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refUmData\":[\"u1\"]}", told := [("usage monitoring applies to the dynamic PCC rule", true), ("the reference was supplied before", false)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [("usage monitoring applies to the dynamic PCC rule", true), ("the reference was supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitoredRuleRefersToItsInstance.watch : Watch monitoredRuleRefersToItsInstance where read := valuesInMessages policyBook "monitored rule refers to its instance"

/-- What the SMF does, and when. -/
def usageIsMonitoredWhileRulesAreActiveTable : List CommonDuty := [
  ⟨"monitors the usage of the service data flows of the PCC rule", [["the PCC rule refers to an instance of usage monitoring", "the PCC rule is active"]]⟩,
  ⟨"has the reference to the instance of usage monitoring in the definition of the PCC rule", [["the PCC rule is predefined", "usage monitoring applies to the PCC rule"]]⟩]

/-- Usage monitoring is active for the flows of dynamic and of predefined PCC rules while these rules are active, rules with deferred activation or deactivation times included. A predefined PCC rule has its reference to the instance of usage monitoring in its definition in the SMF. (`usageIsMonitoredWhileRulesAreActiveTable`) -/
abbrev usageIsMonitoredWhileRulesAreActive : Rule (PolicyDeed "usage is monitored while rules are active") where
  sources := [⟨"29.512", "4.2.6.2.5"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled usageIsMonitoredWhileRulesAreActiveTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "monitors the usage of the service data flows of the PCC rule", told := [("the PCC rule refers to an instance of usage monitoring", true), ("the PCC rule is active", true)], done := true }
  broken := { nfType := "SMF", deed := "has the reference to the instance of usage monitoring in the definition of the PCC rule", told := [("the PCC rule is predefined", true), ("usage monitoring applies to the PCC rule", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usageIsMonitoredWhileRulesAreActive.watch : Watch usageIsMonitoredWhileRulesAreActive where read := policyDeeds "usage is monitored while rules are active"

end FiveG.SmPolicy
