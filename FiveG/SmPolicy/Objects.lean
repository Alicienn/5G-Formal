import FiveG.SmPolicy.Node
import FiveG.SmPolicy.Tables

/-! The structured data types of 29.512 5.6.2, by groups: what the SMF asks with, what it reports, what the PCF decides, and the data of these decisions. For each group: the attributes with their types and numbers, those that a condition asks for or shuts out, those that are left to the sender, and what they say. The rows are in the tables of each type; the sender tells the circumstances that the value itself does not show. -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.CommonData

/-! ## What the SMF asks with -/

/-- Every object of the types for what an SMF asks with or reports about the session is as its table says (`requestTypes`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. `null` stands only where the OpenAPI file of annex A allows it, to take away what was given before. -/
abbrev requestObjectsHaveTheirAttributes : Rule (CommonValue "request objects have their attributes") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.15"⟩, ⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.2.23"⟩, ⟨"29.512", "5.6.2.26"⟩, ⟨"29.512", "5.6.2.29"⟩, ⟨"29.512", "5.6.2.30"⟩, ⟨"29.512", "5.6.2.31"⟩,
    ⟨"29.512", "5.6.2.35"⟩, ⟨"29.512", "5.6.2.38"⟩, ⟨"29.512", "5.6.2.41"⟩, ⟨"29.512", "5.6.2.43"⟩, ⟨"29.512", "5.6.2.45"⟩, ⟨"29.512", "5.6.2.46"⟩, ⟨"29.512", "5.6.2.47"⟩, ⟨"29.512", "5.6.2.50"⟩,
    ⟨"29.512", "5.6.2.53"⟩, ⟨"29.512", "5.6.2.63"⟩, ⟨"29.512", "5.6.2.64"⟩, ⟨"29.512", "5.6.2.65"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isOf requestTypes && !(x.value matches .null)
  demands x := policyBook.fitsType x.type x.value
  respected := { type := "PortRange", value := readJson "{\"startPort\":5000,\"endPort\":5010}" }
  broken := { type := "PortRange", value := readJson "{\"startPort\":5000}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestObjectsHaveTheirAttributes.watch : Watch requestObjectsHaveTheirAttributes where read := valuesInMessages policyBook "request objects have their attributes"

/-- In the types for what an SMF asks with or reports about the session, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `requestTypes`). -/
abbrev neededAttributesOfRequestsAreGiven : Rule (CommonValue "needed attributes of requests are given") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.2.23"⟩, ⟨"29.512", "5.6.2.26"⟩, ⟨"29.512", "5.6.2.35"⟩, ⟨"29.512", "5.6.2.50"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isOf requestTypes && !(x.value matches .null) && !(neededIn requestTypes x).isEmpty
  demands x := (neededIn requestTypes x).all fun r => x.value.has r.name
  respected := { type := "UeCampingRep", value := readJson "{\"ratType\":\"NR\"}", told := [(provisioned "RAT_TY_CH", true)] }
  broken := { type := "UeCampingRep", value := readJson "{}", told := [(provisioned "RAT_TY_CH", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfRequestsAreGiven.watch : Watch neededAttributesOfRequestsAreGiven where read := valuesInMessages policyBook "needed attributes of requests are given"

/-- In the types for what an SMF asks with or reports about the session, an attribute is absent when a condition of its row shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `requestTypes`). -/
abbrev attributesOfRequestsStayInTheirCase : Rule (CommonValue "attributes of requests stay in their case") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.2.23"⟩, ⟨"29.512", "5.6.2.26"⟩, ⟨"29.512", "5.6.2.38"⟩, ⟨"29.512", "5.6.2.41"⟩, ⟨"29.512", "5.6.2.46"⟩, ⟨"29.512", "5.6.2.64"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isOf requestTypes && !(barredIn requestTypes x).isEmpty
  demands x := (barredIn requestTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"ratType\":\"NR\"}", told := [(withEpc, false)] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"anGwStatus\":true}", told := [(withEpc, false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfRequestsStayInTheirCase.watch : Watch attributesOfRequestsStayInTheirCase where read := valuesInMessages policyBook "attributes of requests stay in their case"

/-- In the types for what an SMF asks with or reports about the session, an attribute with a case of its own may be given in this case (`offered` in `requestTypes`). -/
abbrev attributesOfRequestsMayBeGivenInTheirCase : Rule (CommonValue "attributes of requests may be given in their case") where
  sources := [⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.2.26"⟩, ⟨"29.512", "5.6.2.46"⟩, ⟨"29.512", "5.6.2.64"⟩]
  strength := .may
  actors := ["SMF", "PCF"]
  applies x := x.isOf requestTypes && !(offeredIn requestTypes x).isEmpty
  demands x := (offeredIn requestTypes x).any fun r => x.value.has r.name
  respected := { type := "UserPlaneAddress", value := readJson "{\"macAddr\":\"00-11-22-33-44-55\",\"vlanTag\":\"0ABC\"}" }
  broken := { type := "UserPlaneAddress", value := readJson "{\"macAddr\":\"00-11-22-33-44-55\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfRequestsMayBeGivenInTheirCase.watch : Watch attributesOfRequestsMayBeGivenInTheirCase where read := valuesInMessages policyBook "attributes of requests may be given in their case"

/-- In the types for what an SMF asks with or reports about the session, the sender may give each optional attribute that no condition of its row asks for or shuts out. -/
abbrev optionalAttributesOfRequestsMayBeGiven : Rule (CommonValue "optional attributes of requests may be given") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.15"⟩, ⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.2.23"⟩, ⟨"29.512", "5.6.2.26"⟩, ⟨"29.512", "5.6.2.29"⟩, ⟨"29.512", "5.6.2.30"⟩, ⟨"29.512", "5.6.2.31"⟩,
    ⟨"29.512", "5.6.2.35"⟩, ⟨"29.512", "5.6.2.38"⟩, ⟨"29.512", "5.6.2.41"⟩, ⟨"29.512", "5.6.2.43"⟩, ⟨"29.512", "5.6.2.46"⟩, ⟨"29.512", "5.6.2.50"⟩, ⟨"29.512", "5.6.2.53"⟩]
  strength := .may
  actors := ["SMF", "PCF"]
  applies x := x.isOf requestTypes && !(freeIn requestTypes x).isEmpty
  demands x := (freeIn requestTypes x).any fun r => x.value.has r.name
  respected := { type := "AdditionalAccessInfo", value := readJson "{\"accessType\":\"3GPP_ACCESS\",\"ratType\":\"NR\"}" }
  broken := { type := "AdditionalAccessInfo", value := readJson "{\"accessType\":\"3GPP_ACCESS\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfRequestsMayBeGiven.watch : Watch optionalAttributesOfRequestsMayBeGiven where read := valuesInMessages policyBook "optional attributes of requests may be given"

/-- In the types for what an SMF asks with or reports about the session, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `requestTypes`). -/
abbrev attributesOfRequestsSayWhatIsKnown : Rule (CommonValue "attributes of requests say what is known") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.15"⟩, ⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.2.23"⟩, ⟨"29.512", "5.6.2.26"⟩, ⟨"29.512", "5.6.2.29"⟩, ⟨"29.512", "5.6.2.30"⟩, ⟨"29.512", "5.6.2.31"⟩,
    ⟨"29.512", "5.6.2.35"⟩, ⟨"29.512", "5.6.2.38"⟩, ⟨"29.512", "5.6.2.41"⟩, ⟨"29.512", "5.6.2.43"⟩, ⟨"29.512", "5.6.2.45"⟩, ⟨"29.512", "5.6.2.46"⟩, ⟨"29.512", "5.6.2.47"⟩, ⟨"29.512", "5.6.2.50"⟩,
    ⟨"29.512", "5.6.2.53"⟩, ⟨"29.512", "5.6.2.63"⟩, ⟨"29.512", "5.6.2.64"⟩, ⟨"29.512", "5.6.2.65"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isOf requestTypes && !(knownIn requestTypes x).isEmpty
  demands x := (knownIn requestTypes x).all (givesWhatIsKnown x)
  respected := { type := "RequestedQos", value := readJson "{\"5qi\":1,\"gbrUl\":\"64 Kbps\"}", known := [("the 5QI that the UE asks for", "1")] }
  broken := { type := "RequestedQos", value := readJson "{\"5qi\":2}", known := [("the 5QI that the UE asks for", "1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfRequestsSayWhatIsKnown.watch : Watch attributesOfRequestsSayWhatIsKnown where read := valuesInMessages policyBook "attributes of requests say what is known"

/-! ## What the SMF reports -/

/-- Every object of the types for the reports of an SMF on rules, usage, applications and QoS is as its table says (`reportTypes`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. -/
abbrev reportObjectsHaveTheirAttributes : Rule (CommonValue "report objects have their attributes") where
  sources := [⟨"29.512", "5.6.2.18"⟩, ⟨"29.512", "5.6.2.22"⟩, ⟨"29.512", "5.6.2.27"⟩, ⟨"29.512", "5.6.2.28"⟩, ⟨"29.512", "5.6.2.32"⟩, ⟨"29.512", "5.6.2.33"⟩, ⟨"29.512", "5.6.2.36"⟩, ⟨"29.512", "5.6.2.37"⟩,
    ⟨"29.512", "5.6.2.42"⟩, ⟨"29.512", "5.6.2.57"⟩, ⟨"29.512", "5.6.2.60"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isOf reportTypes && !(x.value matches .null)
  demands x := policyBook.fitsType x.type x.value
  respected := { type := "L4sSupportInfo", value := readJson "{\"refPccRuleIds\":[\"r1\"],\"notifType\":\"AVAILABLE\"}" }
  broken := { type := "L4sSupportInfo", value := readJson "{\"refPccRuleIds\":[],\"notifType\":\"AVAILABLE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportObjectsHaveTheirAttributes.watch : Watch reportObjectsHaveTheirAttributes where read := valuesInMessages policyBook "report objects have their attributes"

/-- In the types for the reports of an SMF on rules, usage, applications and QoS, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `reportTypes`). -/
abbrev neededAttributesOfReportsAreGiven : Rule (CommonValue "needed attributes of reports are given") where
  sources := [⟨"29.512", "5.6.2.27"⟩, ⟨"29.512", "5.6.2.32"⟩, ⟨"29.512", "5.6.2.33"⟩, ⟨"29.512", "5.6.2.37"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isOf reportTypes && !(x.value matches .null) && !(neededIn reportTypes x).isEmpty
  demands x := (neededIn reportTypes x).all fun r => x.value.has r.name
  respected := { type := "SessionRuleReport", value := readJson "{\"ruleIds\":[\"s1\"],\"ruleStatus\":\"INACTIVE\",\"sessRuleFailureCode\":\"NF_MAL\"}", told := [("it reports that a rule could not be enforced", true)] }
  broken := { type := "SessionRuleReport", value := readJson "{\"ruleIds\":[\"s1\"],\"ruleStatus\":\"INACTIVE\"}", told := [("it reports that a rule could not be enforced", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfReportsAreGiven.watch : Watch neededAttributesOfReportsAreGiven where read := valuesInMessages policyBook "needed attributes of reports are given"

/-- In the types for the reports of an SMF on rules, usage, applications and QoS, an attribute is absent when a condition of its row shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `reportTypes`). -/
abbrev attributesOfReportsStayInTheirCase : Rule (CommonValue "attributes of reports stay in their case") where
  sources := [⟨"29.512", "5.6.2.27"⟩, ⟨"29.512", "5.6.2.28"⟩, ⟨"29.512", "5.6.2.32"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isOf reportTypes && !(barredIn reportTypes x).isEmpty
  demands x := (barredIn reportTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"NF_MAL\"}" }
  broken := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"NF_MAL\",\"retryAfter\":60}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfReportsStayInTheirCase.watch : Watch attributesOfReportsStayInTheirCase where read := valuesInMessages policyBook "attributes of reports stay in their case"

/-- In the types for the reports of an SMF on rules, usage, applications and QoS, an attribute with a case of its own may be given in this case (`offered` in `reportTypes`). -/
abbrev attributesOfReportsMayBeGivenInTheirCase : Rule (CommonValue "attributes of reports may be given in their case") where
  sources := [⟨"29.512", "5.6.2.27"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isOf reportTypes && !(offeredIn reportTypes x).isEmpty
  demands x := (offeredIn reportTypes x).any fun r => x.value.has r.name
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"UE_TEMPORARILY_UNAVAILABLE\",\"retryAfter\":60}" }
  broken := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"failureCode\":\"UE_TEMPORARILY_UNAVAILABLE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfReportsMayBeGivenInTheirCase.watch : Watch attributesOfReportsMayBeGivenInTheirCase where read := valuesInMessages policyBook "attributes of reports may be given in their case"

/-- In the types for the reports of an SMF on rules, usage, applications and QoS, the sender may give each optional attribute that no condition of its row asks for or shuts out. -/
abbrev optionalAttributesOfReportsMayBeGiven : Rule (CommonValue "optional attributes of reports may be given") where
  sources := [⟨"29.512", "5.6.2.18"⟩, ⟨"29.512", "5.6.2.22"⟩, ⟨"29.512", "5.6.2.27"⟩, ⟨"29.512", "5.6.2.28"⟩, ⟨"29.512", "5.6.2.32"⟩, ⟨"29.512", "5.6.2.33"⟩, ⟨"29.512", "5.6.2.36"⟩, ⟨"29.512", "5.6.2.42"⟩,
    ⟨"29.512", "5.6.2.60"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isOf reportTypes && !(freeIn reportTypes x).isEmpty
  demands x := (freeIn reportTypes x).any fun r => x.value.has r.name
  respected := { type := "AppDetectionInfo", value := readJson "{\"appId\":\"app1\",\"instanceId\":\"i1\"}" }
  broken := { type := "AppDetectionInfo", value := readJson "{\"appId\":\"app1\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfReportsMayBeGiven.watch : Watch optionalAttributesOfReportsMayBeGiven where read := valuesInMessages policyBook "optional attributes of reports may be given"

/-- In the types for the reports of an SMF on rules, usage, applications and QoS, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `reportTypes`). -/
abbrev attributesOfReportsSayWhatIsKnown : Rule (CommonValue "attributes of reports say what is known") where
  sources := [⟨"29.512", "5.6.2.18"⟩, ⟨"29.512", "5.6.2.22"⟩, ⟨"29.512", "5.6.2.27"⟩, ⟨"29.512", "5.6.2.28"⟩, ⟨"29.512", "5.6.2.32"⟩, ⟨"29.512", "5.6.2.33"⟩, ⟨"29.512", "5.6.2.36"⟩, ⟨"29.512", "5.6.2.37"⟩,
    ⟨"29.512", "5.6.2.42"⟩, ⟨"29.512", "5.6.2.57"⟩, ⟨"29.512", "5.6.2.60"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isOf reportTypes && !(knownIn reportTypes x).isEmpty
  demands x := (knownIn reportTypes x).all (givesWhatIsKnown x)
  respected := { type := "AccuUsageReport", value := readJson "{\"refUmIds\":\"u1\",\"volUsage\":5000}", known := [("the total volume used", "5000")] }
  broken := { type := "AccuUsageReport", value := readJson "{\"refUmIds\":\"u1\",\"volUsage\":5}", known := [("the total volume used", "5000")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfReportsSayWhatIsKnown.watch : Watch attributesOfReportsSayWhatIsKnown where read := valuesInMessages policyBook "attributes of reports say what is known"

/-! ## What the PCF decides -/

/-- Every object of the types for what a PCF decides and asks for is as its table says (`decisionTypes`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. `null` stands only where the OpenAPI file of annex A allows it, to take away what was given before. -/
abbrev decisionObjectsHaveTheirAttributes : Rule (CommonValue "decision objects have their attributes") where
  sources := [⟨"29.512", "5.6.2.2"⟩, ⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.6.2.5"⟩, ⟨"29.512", "5.6.2.6"⟩, ⟨"29.512", "5.6.2.7"⟩, ⟨"29.512", "5.6.2.9"⟩, ⟨"29.512", "5.6.2.17"⟩, ⟨"29.512", "5.6.2.21"⟩,
    ⟨"29.512", "5.6.2.24"⟩, ⟨"29.512", "5.6.2.25"⟩, ⟨"29.512", "5.6.2.48"⟩, ⟨"29.512", "5.6.2.49"⟩, ⟨"29.512", "5.6.2.54"⟩, ⟨"29.512", "5.6.2.55"⟩, ⟨"29.512", "5.6.2.59"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isOf decisionTypes && !(x.value matches .null)
  demands x := policyBookWithRemovals.fitsType x.type x.value
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refQosData\":[\"q1\"],\"refCondData\":null}" }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refQosData\":[\"q1\",\"q2\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionObjectsHaveTheirAttributes.watch : Watch decisionObjectsHaveTheirAttributes where read := valuesInMessages policyBook "decision objects have their attributes"

/-- In the types for what a PCF decides and asks for, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `decisionTypes`). -/
abbrev neededAttributesOfDecisionsAreGiven : Rule (CommonValue "needed attributes of decisions are given") where
  sources := [⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.6.2.6"⟩, ⟨"29.512", "5.6.2.7"⟩, ⟨"29.512", "5.6.2.17"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isOf decisionTypes && !(x.value matches .null) && !(neededIn decisionTypes x).isEmpty
  demands x := (neededIn decisionTypes x).all fun r => x.value.has r.name
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\"}],\"precedence\":10}", told := [(firstTime, true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from any to assigned\"}]}", told := [(firstTime, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededAttributesOfDecisionsAreGiven.watch : Watch neededAttributesOfDecisionsAreGiven where read := valuesInMessages policyBook "needed attributes of decisions are given"

/-- In the types for what a PCF decides and asks for, an attribute is absent when a condition of its row shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `decisionTypes`). -/
abbrev attributesOfDecisionsStayInTheirCase : Rule (CommonValue "attributes of decisions stay in their case") where
  sources := [⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.6.2.6"⟩, ⟨"29.512", "5.6.2.9"⟩, ⟨"29.512", "5.6.2.25"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isOf decisionTypes && !(barredIn decisionTypes x).isEmpty
  demands x := (barredIn decisionTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "SmPolicyDecision", value := readJson "{\"reflectiveQoSTimer\":20}", told := [(inUpdateAnswer, true)] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"online\":true}", told := [(inUpdateAnswer, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfDecisionsStayInTheirCase.watch : Watch attributesOfDecisionsStayInTheirCase where read := valuesInMessages policyBook "attributes of decisions stay in their case"

/-- In the types for what a PCF decides and asks for, the sender may give each optional attribute that no condition of its row asks for or shuts out. -/
abbrev optionalAttributesOfDecisionsMayBeGiven : Rule (CommonValue "optional attributes of decisions may be given") where
  sources := [⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.6.2.6"⟩, ⟨"29.512", "5.6.2.7"⟩, ⟨"29.512", "5.6.2.9"⟩, ⟨"29.512", "5.6.2.17"⟩, ⟨"29.512", "5.6.2.48"⟩, ⟨"29.512", "5.6.2.49"⟩, ⟨"29.512", "5.6.2.54"⟩,
    ⟨"29.512", "5.6.2.55"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isOf decisionTypes && !(freeIn decisionTypes x).isEmpty
  demands x := (freeIn decisionTypes x).any fun r => x.value.has r.name
  respected := { type := "SmPolicyDecision", value := readJson "{\"revalidationTime\":\"2027-01-02T10:00:00Z\"}" }
  broken := { type := "SmPolicyDecision", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalAttributesOfDecisionsMayBeGiven.watch : Watch optionalAttributesOfDecisionsMayBeGiven where read := valuesInMessages policyBook "optional attributes of decisions may be given"

/-- In the types for what a PCF decides and asks for, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `decisionTypes`). -/
abbrev attributesOfDecisionsSayWhatIsKnown : Rule (CommonValue "attributes of decisions say what is known") where
  sources := [⟨"29.512", "5.6.2.2"⟩, ⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.6.2.5"⟩, ⟨"29.512", "5.6.2.6"⟩, ⟨"29.512", "5.6.2.7"⟩, ⟨"29.512", "5.6.2.9"⟩, ⟨"29.512", "5.6.2.17"⟩, ⟨"29.512", "5.6.2.21"⟩,
    ⟨"29.512", "5.6.2.24"⟩, ⟨"29.512", "5.6.2.25"⟩, ⟨"29.512", "5.6.2.48"⟩, ⟨"29.512", "5.6.2.49"⟩, ⟨"29.512", "5.6.2.54"⟩, ⟨"29.512", "5.6.2.55"⟩, ⟨"29.512", "5.6.2.59"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isOf decisionTypes && !(knownIn decisionTypes x).isEmpty
  demands x := (knownIn decisionTypes x).all (givesWhatIsKnown x)
  respected := { type := "TerminationNotification", value := readJson "{\"resourceUri\":\"https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7\",\"cause\":\"UE_SUBSCRIPTION\"}", known := [("why the PCF asks to end the policy association", "\"UE_SUBSCRIPTION\"")] }
  broken := { type := "TerminationNotification", value := readJson "{\"resourceUri\":\"https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7\",\"cause\":\"UNSPECIFIED\"}", known := [("why the PCF asks to end the policy association", "\"UE_SUBSCRIPTION\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def attributesOfDecisionsSayWhatIsKnown.watch : Watch attributesOfDecisionsSayWhatIsKnown where read := valuesInMessages policyBook "attributes of decisions say what is known"

/-! ## The data of the decisions -/

/-- Every object of the types for the data of decisions to which rules refer is as its table says (`decisionDataTypes`): each mandatory attribute is there once, each other one at most once, and each has the type and the number of elements of its row. An object may have more attributes than these. `null` stands only where the OpenAPI file of annex A allows it, to take away what was given before. -/
abbrev decisionDataObjectsHaveTheirAttributes : Rule (CommonValue "decision data objects have their attributes") where
  sources := [⟨"29.512", "5.6.2.8"⟩, ⟨"29.512", "5.6.2.10"⟩, ⟨"29.512", "5.6.2.11"⟩, ⟨"29.512", "5.6.2.12"⟩, ⟨"29.512", "5.6.2.13"⟩, ⟨"29.512", "5.6.2.14"⟩, ⟨"29.512", "5.6.2.16"⟩, ⟨"29.512", "5.6.2.20"⟩,
    ⟨"29.512", "5.6.2.34"⟩, ⟨"29.512", "5.6.2.39"⟩, ⟨"29.512", "5.6.2.40"⟩, ⟨"29.512", "5.6.2.52"⟩, ⟨"29.512", "5.6.2.56"⟩, ⟨"29.512", "5.6.2.62"⟩, ⟨"29.512", "5.6.2.66"⟩]
  strength := .must
  actors := ["PCF", "SMF"]
  applies x := x.isOf decisionDataTypes && !(x.value matches .null)
  demands x := policyBook.fitsType x.type x.value
  respected := { type := "UpPathChgEvent", value := readJson "{\"notificationUri\":\"https://af.example.com/n\",\"notifCorreId\":\"c1\",\"dnaiChgType\":\"EARLY\"}" }
  broken := { type := "UpPathChgEvent", value := readJson "{\"notificationUri\":\"https://af.example.com/n\",\"dnaiChgType\":\"EARLY\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionDataObjectsHaveTheirAttributes.watch : Watch decisionDataObjectsHaveTheirAttributes where read := valuesInMessages policyBook "decision data objects have their attributes"

/-- In the types for the data of decisions to which rules refer, a conditional attribute, or an optional one that the text calls for in some case, is there in each case of its row (`needed` in `decisionDataTypes`). -/
abbrev neededDecisionDataAreGiven : Rule (CommonValue "needed decision data are given") where
  sources := [⟨"29.512", "5.6.2.8"⟩, ⟨"29.512", "5.6.2.10"⟩, ⟨"29.512", "5.6.2.11"⟩, ⟨"29.512", "5.6.2.13"⟩, ⟨"29.512", "5.6.2.34"⟩, ⟨"29.512", "5.6.2.39"⟩, ⟨"29.512", "5.6.2.40"⟩, ⟨"29.512", "5.6.2.56"⟩]
  strength := .must
  actors := ["PCF", "SMF"]
  applies x := x.isOf decisionDataTypes && !(x.value matches .null) && !(neededIn decisionDataTypes x).isEmpty
  demands x := (neededIn decisionDataTypes x).all fun r => x.value.has r.name
  respected := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"LOAD_BALANCING\",\"3gLoad\":50}" }
  broken := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"LOAD_BALANCING\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neededDecisionDataAreGiven.watch : Watch neededDecisionDataAreGiven where read := valuesInMessages policyBook "needed decision data are given"

/-- In the types for the data of decisions to which rules refer, an attribute is absent when a condition of its row shuts it out, or when none of the cases is there in which its row lets it be given (`barred` and `offered` in `decisionDataTypes`). -/
abbrev decisionDataStayInTheirCase : Rule (CommonValue "decision data stay in their case") where
  sources := [⟨"29.512", "5.6.2.8"⟩, ⟨"29.512", "5.6.2.10"⟩, ⟨"29.512", "5.6.2.11"⟩, ⟨"29.512", "5.6.2.12"⟩, ⟨"29.512", "5.6.2.14"⟩, ⟨"29.512", "5.6.2.16"⟩, ⟨"29.512", "5.6.2.34"⟩, ⟨"29.512", "5.6.2.39"⟩,
    ⟨"29.512", "5.6.2.40"⟩, ⟨"29.512", "5.6.2.56"⟩]
  strength := .must
  actors := ["PCF", "SMF"]
  applies x := x.isOf decisionDataTypes && !(barredIn decisionDataTypes x).isEmpty
  demands x := (barredIn decisionDataTypes x).any (fun r => givesAttribute x r.name) == false
  respected := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"SMALLEST_DELAY\"}" }
  broken := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"SMALLEST_DELAY\",\"active\":\"3GPP_ACCESS\",\"standby\":\"NON_3GPP_ACCESS\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionDataStayInTheirCase.watch : Watch decisionDataStayInTheirCase where read := valuesInMessages policyBook "decision data stay in their case"

/-- In the types for the data of decisions to which rules refer, an attribute with a case of its own may be given in this case (`offered` in `decisionDataTypes`). -/
abbrev decisionDataMayBeGivenInTheirCase : Rule (CommonValue "decision data may be given in their case") where
  sources := [⟨"29.512", "5.6.2.10"⟩, ⟨"29.512", "5.6.2.16"⟩, ⟨"29.512", "5.6.2.39"⟩, ⟨"29.512", "5.6.2.40"⟩, ⟨"29.512", "5.6.2.56"⟩]
  strength := .may
  actors := ["PCF", "SMF"]
  applies x := x.isOf decisionDataTypes && !(offeredIn decisionDataTypes x).isEmpty
  demands x := (offeredIn decisionDataTypes x).any fun r => x.value.has r.name
  respected := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"ACTIVE_STANDBY\",\"active\":\"3GPP_ACCESS\",\"standby\":\"NON_3GPP_ACCESS\"}" }
  broken := { type := "SteeringMode", value := readJson "{\"steerModeValue\":\"ACTIVE_STANDBY\",\"active\":\"3GPP_ACCESS\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionDataMayBeGivenInTheirCase.watch : Watch decisionDataMayBeGivenInTheirCase where read := valuesInMessages policyBook "decision data may be given in their case"

/-- In the types for the data of decisions to which rules refer, the sender may give each optional attribute that no condition of its row asks for or shuts out. -/
abbrev optionalDecisionDataMayBeGiven : Rule (CommonValue "optional decision data may be given") where
  sources := [⟨"29.512", "5.6.2.8"⟩, ⟨"29.512", "5.6.2.10"⟩, ⟨"29.512", "5.6.2.11"⟩, ⟨"29.512", "5.6.2.12"⟩, ⟨"29.512", "5.6.2.13"⟩, ⟨"29.512", "5.6.2.14"⟩, ⟨"29.512", "5.6.2.20"⟩, ⟨"29.512", "5.6.2.34"⟩,
    ⟨"29.512", "5.6.2.40"⟩, ⟨"29.512", "5.6.2.52"⟩, ⟨"29.512", "5.6.2.56"⟩]
  strength := .may
  actors := ["PCF", "SMF"]
  applies x := x.isOf decisionDataTypes && !(freeIn decisionDataTypes x).isEmpty
  demands x := (freeIn decisionDataTypes x).any fun r => x.value.has r.name
  respected := { type := "ThresholdValue", value := readJson "{\"rttThres\":20}" }
  broken := { type := "ThresholdValue", value := readJson "{}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def optionalDecisionDataMayBeGiven.watch : Watch optionalDecisionDataMayBeGiven where read := valuesInMessages policyBook "optional decision data may be given"

/-- In the types for the data of decisions to which rules refer, each attribute that is there holds what its row says it holds: what the sender knows under this name (`says` in `decisionDataTypes`). -/
abbrev decisionDataSayWhatIsKnown : Rule (CommonValue "decision data say what is known") where
  sources := [⟨"29.512", "5.6.2.8"⟩, ⟨"29.512", "5.6.2.10"⟩, ⟨"29.512", "5.6.2.11"⟩, ⟨"29.512", "5.6.2.12"⟩, ⟨"29.512", "5.6.2.13"⟩, ⟨"29.512", "5.6.2.14"⟩, ⟨"29.512", "5.6.2.16"⟩, ⟨"29.512", "5.6.2.20"⟩,
    ⟨"29.512", "5.6.2.34"⟩, ⟨"29.512", "5.6.2.39"⟩, ⟨"29.512", "5.6.2.40"⟩, ⟨"29.512", "5.6.2.52"⟩, ⟨"29.512", "5.6.2.56"⟩, ⟨"29.512", "5.6.2.62"⟩, ⟨"29.512", "5.6.2.66"⟩]
  strength := .must
  actors := ["PCF", "SMF"]
  applies x := x.isOf decisionDataTypes && !(knownIn decisionDataTypes x).isEmpty
  demands x := (knownIn decisionDataTypes x).all (givesWhatIsKnown x)
  respected := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\",\"timeThreshold\":600}", known := [("the threshold of time", "600")] }
  broken := { type := "UsageMonitoringData", value := readJson "{\"umId\":\"u1\",\"timeThreshold\":60}", known := [("the threshold of time", "600")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionDataSayWhatIsKnown.watch : Watch decisionDataSayWhatIsKnown where read := valuesInMessages policyBook "decision data say what is known"

/-! ## Attributes that go together -/

/-- In what the SMF sends, the attributes of an object agree with each other (`requestBonds`). Never both: `atsssCapab` and `atsssCapabs`; `vplmnQos` and `vplmnQosNotApp`; `uePolCont` and `uePolFailReport`; `multiIpv6Prefixes` with `ipv6AddressPrefix` or `addIpv6AddrPrefixes`; `multiRelIpv6Prefixes` with `relIpv6AddressPrefix` or `addRelIpv6AddrPrefixes`. At least one address of the node that charges, and of the SGSN. One multicast address and no second one. A user plane address is an IP address or a MAC address, not both. -/
abbrev requestAttributesAgree : Rule (CommonValue "request attributes agree") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.2.35"⟩, ⟨"29.512", "5.6.2.46"⟩, ⟨"29.512", "5.6.2.50"⟩, ⟨"29.512", "5.6.2.64"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(x.value matches .null) && !(bondsFor requestBonds x).isEmpty
  demands x := (bondsFor requestBonds x).all (bondHolds x)
  respected := { type := "SgsnAddress", value := readJson "{\"sgsnIpv4Addr\":\"198.51.100.1\"}" }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"vplmnQos\":{},\"vplmnQosNotApp\":true}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestAttributesAgree.watch : Watch requestAttributesAgree where read := valuesInMessages policyBook "request attributes agree"

/-- In what the PCF sends, the attributes of an object agree with each other (`decisionBonds`). With `offlineChOnly` true, `online` and `offline` are absent. A PCC rule provisioned for the first time has `flowInfos` or `appId`, one of them. Condition data that make a session rule depend on the access have `accessType` or `ratType` at least. Never both: `flowStatus` and `mulAccCtrl`; `maxDataBurstVol` and `extMaxDataBurstVol`; `thresValue` and `steerModeInd`; and without the feature SFC, `routeToLocs` with a traffic steering policy. A ThresholdValue has at least one threshold, and a SliceUsgCtrlInfo its timer. -/
abbrev decisionAttributesAgree : Rule (CommonValue "decision attributes agree") where
  sources := [⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.6.2.6"⟩, ⟨"29.512", "5.6.2.8"⟩, ⟨"29.512", "5.6.2.9"⟩, ⟨"29.512", "5.6.2.10"⟩, ⟨"29.512", "5.6.2.16"⟩, ⟨"29.512", "5.6.2.34"⟩, ⟨"29.512", "5.6.2.39"⟩,
    ⟨"29.512", "5.6.2.52"⟩, ⟨"29.512", "5.6.2.59"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(x.value matches .null) && !(bondsFor decisionBonds x).isEmpty
  demands x := (bondsFor decisionBonds x).all (bondHolds x)
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"appId\":\"a1\"}", told := [(firstTime, true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [(firstTime, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionAttributesAgree.watch : Watch decisionAttributesAgree where read := valuesInMessages policyBook "decision attributes agree"

/-! ## What flags mean -/

/-- The sender gives the flags that the SMF sends the value that means what it wants to say (`reportMeanings`). -/
abbrev flagsOfReportsSayWhatIsMeant : Rule (CommonValue "flags of reports say what is meant") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.2.23"⟩, ⟨"29.512", "5.6.2.32"⟩, ⟨"29.512", "5.6.2.42"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(meantIn reportMeanings x).isEmpty
  demands x := saysWhatIsWanted reportMeanings x
  respected := { type := "SmPolicyUpdateContextData", value := readJson "{\"refQosIndication\":false}", known := [("meaning of refQosIndication", "the UE revoked reflective QoS")] }
  broken := { type := "SmPolicyUpdateContextData", value := readJson "{\"refQosIndication\":true}", known := [("meaning of refQosIndication", "the UE revoked reflective QoS")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfReportsSayWhatIsMeant.watch : Watch flagsOfReportsSayWhatIsMeant where read := valuesInMessages policyBook "flags of reports say what is meant"

/-- The receiver takes from the flags that the SMF sends the meaning of the value, and of an absent flag where the text gives it one (`reportMeanings`). -/
abbrev flagsOfReportsAreUnderstood : Rule (CommonConclusion "flags of reports are understood") where
  sources := [⟨"29.512", "5.6.2.3"⟩, ⟨"29.512", "5.6.2.19"⟩, ⟨"29.512", "5.6.2.23"⟩, ⟨"29.512", "5.6.2.32"⟩, ⟨"29.512", "5.6.2.42"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(meaningsRead reportMeanings x).isEmpty
  demands x := (meaningsRead reportMeanings x).any fun m => x.result == m.says
  respected := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", field := "invalidSupi", result := "supi holds a valid SUPI" }
  broken := { type := "SmPolicyContextData", value := readJson "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}", field := "invalidSupi", result := "supi holds no valid SUPI" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfReportsAreUnderstood.watch : Watch flagsOfReportsAreUnderstood where read := commonConclusions "flags of reports are understood"

/-- The sender gives the flags of decisions, PCC rules and requests for usage the value that means what it wants to say (`ruleMeanings`). An absent flag has its usual meaning, for some only as long as it was never supplied for the object (`first`). -/
abbrev flagsOfRulesSayWhatIsMeant : Rule (CommonValue "flags of rules say what is meant") where
  sources := [⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.6.2.6"⟩, ⟨"29.512", "5.6.2.25"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(meantIn ruleMeanings x).isEmpty
  demands x := saysWhatIsWanted ruleMeanings x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"appReloc\":true}", told := [(suppliedBefore "appReloc", true)], known := [("meaning of appReloc", "the application is not relocated once its location is selected")] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [(suppliedBefore "appReloc", true)], known := [("meaning of appReloc", "the application is relocated once its location is selected")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfRulesSayWhatIsMeant.watch : Watch flagsOfRulesSayWhatIsMeant where read := valuesInMessages policyBook "flags of rules say what is meant"

/-- The receiver takes from the flags of decisions, PCC rules and requests for usage the meaning of the value, and of an absent flag where the text gives it one (`ruleMeanings`). An absent flag has its usual meaning, for some only as long as it was never supplied for the object (`first`). -/
abbrev flagsOfRulesAreUnderstood : Rule (CommonConclusion "flags of rules are understood") where
  sources := [⟨"29.512", "5.6.2.4"⟩, ⟨"29.512", "5.6.2.6"⟩, ⟨"29.512", "5.6.2.25"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(meaningsRead ruleMeanings x).isEmpty
  demands x := (meaningsRead ruleMeanings x).any fun m => x.result == m.says
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", field := "disUeNotif", beside := [("disUeNotif was supplied before", "false")], result := "the UE is told of changed QoS flow parameters" }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", field := "disUeNotif", beside := [("disUeNotif was supplied before", "false")], result := "the UE is not told of changed QoS flow parameters" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfRulesAreUnderstood.watch : Watch flagsOfRulesAreUnderstood where read := commonConclusions "flags of rules are understood"

/-- The sender gives the flags of QoS, traffic control, charging and monitoring data, and the values of `flowStatus` and `mulAccCtrl` the value that means what it wants to say (`dataMeanings`). An absent flag has its usual meaning, for some only as long as it was never supplied for the object (`first`). -/
abbrev flagsOfDataSayWhatIsMeant : Rule (CommonValue "flags of data say what is meant") where
  sources := [⟨"29.512", "5.6.2.8"⟩, ⟨"29.512", "5.6.2.10"⟩, ⟨"29.512", "5.6.2.11"⟩, ⟨"29.512", "5.6.2.13"⟩, ⟨"29.512", "5.6.2.14"⟩, ⟨"29.512", "5.6.2.20"⟩, ⟨"29.512", "5.6.2.40"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(meantIn dataMeanings x).isEmpty
  demands x := saysWhatIsWanted dataMeanings x
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"flowStatus\":\"DISABLED\"}", known := [("meaning of flowStatus", "the flow may not pass")] }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"flowStatus\":\"ENABLED\"}", known := [("meaning of flowStatus", "the flow may not pass")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfDataSayWhatIsMeant.watch : Watch flagsOfDataSayWhatIsMeant where read := valuesInMessages policyBook "flags of data say what is meant"

/-- The receiver takes from the flags of QoS, traffic control, charging and monitoring data, and the values of `flowStatus` and `mulAccCtrl` the meaning of the value, and of an absent flag where the text gives it one (`dataMeanings`). An absent flag has its usual meaning, for some only as long as it was never supplied for the object (`first`). -/
abbrev flagsOfDataAreUnderstood : Rule (CommonConclusion "flags of data are understood") where
  sources := [⟨"29.512", "5.6.2.8"⟩, ⟨"29.512", "5.6.2.10"⟩, ⟨"29.512", "5.6.2.11"⟩, ⟨"29.512", "5.6.2.13"⟩, ⟨"29.512", "5.6.2.14"⟩, ⟨"29.512", "5.6.2.20"⟩, ⟨"29.512", "5.6.2.40"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(meaningsRead dataMeanings x).isEmpty
  demands x := (meaningsRead dataMeanings x).any fun m => x.result == m.says
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", field := "flowStatus", beside := [("flowStatus was supplied before", "false")], result := "the flow may pass in both directions" }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\"}", field := "flowStatus", beside := [("flowStatus was supplied before", "false")], result := "the flow may not pass" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def flagsOfDataAreUnderstood.watch : Watch flagsOfDataAreUnderstood where read := commonConclusions "flags of data are understood"

/-! ## Enumerations and simple types -/

/-- A value of an enumeration of `reportEnumerations` is one of the values of its table. Where annex A lets it be null, it may be null too. -/
abbrev reportEnumerationsHaveTheirValues : Rule (CommonValue "report enumerations have their values") where
  sources := [⟨"29.512", "5.6.3.6"⟩, ⟨"29.512", "5.6.3.7"⟩, ⟨"29.512", "5.6.3.8"⟩, ⟨"29.512", "5.6.3.9"⟩, ⟨"29.512", "5.6.3.11"⟩, ⟨"29.512", "5.6.3.14"⟩, ⟨"29.512", "5.6.3.16"⟩, ⟨"29.512", "5.6.3.17"⟩,
    ⟨"29.512", "5.6.3.24"⟩, ⟨"29.512", "5.6.3.25"⟩, ⟨"29.512", "5.6.3.26"⟩, ⟨"29.512", "5.6.3.27"⟩, ⟨"29.512", "5.6.3.28"⟩, ⟨"29.512", "5.6.3.35"⟩, ⟨"29.512", "5.6.3.36"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := reportEnumerations.any (·.name == x.type)
  demands x := (policyBook.fitsType x.type x.value)
  respected := { type := "RuleStatus", value := readJson "\"ACTIVE\"" }
  broken := { type := "RuleStatus", value := readJson "\"active\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportEnumerationsHaveTheirValues.watch : Watch reportEnumerationsHaveTheirValues where read := valuesInMessages policyBook "report enumerations have their values"

/-- The sender of a value of these enumerations gives the one that means what it wants to say (`reportEnumerations`). -/
abbrev reportValuesSayWhatIsMeant : Rule (CommonValue "report values say what is meant") where
  sources := [⟨"29.512", "5.6.3.6"⟩, ⟨"29.512", "5.6.3.7"⟩, ⟨"29.512", "5.6.3.8"⟩, ⟨"29.512", "5.6.3.9"⟩, ⟨"29.512", "5.6.3.11"⟩, ⟨"29.512", "5.6.3.14"⟩, ⟨"29.512", "5.6.3.16"⟩, ⟨"29.512", "5.6.3.17"⟩,
    ⟨"29.512", "5.6.3.24"⟩, ⟨"29.512", "5.6.3.25"⟩, ⟨"29.512", "5.6.3.26"⟩, ⟨"29.512", "5.6.3.27"⟩, ⟨"29.512", "5.6.3.28"⟩, ⟨"29.512", "5.6.3.35"⟩, ⟨"29.512", "5.6.3.36"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := !(meantIn (meaningsIn reportEnumerations) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn reportEnumerations) x
  respected := { type := "RuleStatus", value := readJson "\"ACTIVE\"", known := [("meaning", "the rules are installed or activated")] }
  broken := { type := "RuleStatus", value := readJson "\"ACTIVE\"", known := [("meaning", "the rules are removed or not active")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportValuesSayWhatIsMeant.watch : Watch reportValuesSayWhatIsMeant where read := valuesInMessages policyBook "report values say what is meant"

/-- The receiver of a value of these enumerations takes it for what its table says (`reportEnumerations`). -/
abbrev reportValuesAreUnderstood : Rule (CommonConclusion "report values are understood") where
  sources := [⟨"29.512", "5.6.3.6"⟩, ⟨"29.512", "5.6.3.7"⟩, ⟨"29.512", "5.6.3.8"⟩, ⟨"29.512", "5.6.3.9"⟩, ⟨"29.512", "5.6.3.11"⟩, ⟨"29.512", "5.6.3.14"⟩, ⟨"29.512", "5.6.3.16"⟩, ⟨"29.512", "5.6.3.17"⟩,
    ⟨"29.512", "5.6.3.24"⟩, ⟨"29.512", "5.6.3.25"⟩, ⟨"29.512", "5.6.3.26"⟩, ⟨"29.512", "5.6.3.27"⟩, ⟨"29.512", "5.6.3.28"⟩, ⟨"29.512", "5.6.3.35"⟩, ⟨"29.512", "5.6.3.36"⟩]
  strength := .must
  actors := ["PCF", "SMF"]
  applies x := !(meaningsRead (meaningsIn reportEnumerations) x).isEmpty
  demands x := (meaningsRead (meaningsIn reportEnumerations) x).any fun m => x.result == m.says
  respected := { type := "RuleStatus", value := readJson "\"ACTIVE\"", result := "the rules are installed or activated" }
  broken := { type := "RuleStatus", value := readJson "\"ACTIVE\"", result := "the rules are removed or not active" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportValuesAreUnderstood.watch : Watch reportValuesAreUnderstood where read := commonConclusions "report values are understood"

/-- A value of an enumeration of `decisionEnumerations` is one of the values of its table. Where annex A lets it be null, it may be null too. -/
abbrev decisionEnumerationsHaveTheirValues : Rule (CommonValue "decision enumerations have their values") where
  sources := [⟨"29.512", "5.6.3.3"⟩, ⟨"29.512", "5.6.3.4"⟩, ⟨"29.512", "5.6.3.5"⟩, ⟨"29.512", "5.6.3.10"⟩, ⟨"29.512", "5.6.3.12"⟩, ⟨"29.512", "5.6.3.13"⟩, ⟨"29.512", "5.6.3.18"⟩, ⟨"29.512", "5.6.3.19"⟩,
    ⟨"29.512", "5.6.3.20"⟩, ⟨"29.512", "5.6.3.21"⟩, ⟨"29.512", "5.6.3.22"⟩, ⟨"29.512", "5.6.3.23"⟩, ⟨"29.512", "5.6.3.29"⟩, ⟨"29.512", "5.6.3.31"⟩, ⟨"29.512", "5.6.3.32"⟩, ⟨"29.512", "5.6.3.33"⟩,
    ⟨"29.512", "5.6.3.34"⟩]
  strength := .must
  actors := ["PCF", "SMF"]
  applies x := decisionEnumerations.any (·.name == x.type)
  demands x := (policyBook.fitsType x.type x.value)
  respected := { type := "FlowDirection", value := readJson "\"UPLINK\"" }
  broken := { type := "FlowDirection", value := readJson "\"uplink\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionEnumerationsHaveTheirValues.watch : Watch decisionEnumerationsHaveTheirValues where read := valuesInMessages policyBook "decision enumerations have their values"

/-- The sender of a value of these enumerations gives the one that means what it wants to say (`decisionEnumerations`). -/
abbrev decisionValuesSayWhatIsMeant : Rule (CommonValue "decision values say what is meant") where
  sources := [⟨"29.512", "5.6.3.3"⟩, ⟨"29.512", "5.6.3.4"⟩, ⟨"29.512", "5.6.3.5"⟩, ⟨"29.512", "5.6.3.10"⟩, ⟨"29.512", "5.6.3.12"⟩, ⟨"29.512", "5.6.3.13"⟩, ⟨"29.512", "5.6.3.18"⟩, ⟨"29.512", "5.6.3.19"⟩,
    ⟨"29.512", "5.6.3.20"⟩, ⟨"29.512", "5.6.3.21"⟩, ⟨"29.512", "5.6.3.22"⟩, ⟨"29.512", "5.6.3.23"⟩, ⟨"29.512", "5.6.3.29"⟩, ⟨"29.512", "5.6.3.31"⟩, ⟨"29.512", "5.6.3.32"⟩, ⟨"29.512", "5.6.3.33"⟩,
    ⟨"29.512", "5.6.3.34"⟩]
  strength := .must
  actors := ["PCF", "SMF"]
  applies x := !(meantIn (meaningsIn decisionEnumerations) x).isEmpty
  demands x := saysWhatIsWanted (meaningsIn decisionEnumerations) x
  respected := { type := "FlowDirection", value := readJson "\"UPLINK\"", known := [("meaning", "the filter applies to traffic from the UE")] }
  broken := { type := "FlowDirection", value := readJson "\"UPLINK\"", known := [("meaning", "the filter applies to traffic towards the UE")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionValuesSayWhatIsMeant.watch : Watch decisionValuesSayWhatIsMeant where read := valuesInMessages policyBook "decision values say what is meant"

/-- The receiver of a value of these enumerations takes it for what its table says (`decisionEnumerations`). -/
abbrev decisionValuesAreUnderstood : Rule (CommonConclusion "decision values are understood") where
  sources := [⟨"29.512", "5.6.3.3"⟩, ⟨"29.512", "5.6.3.4"⟩, ⟨"29.512", "5.6.3.5"⟩, ⟨"29.512", "5.6.3.10"⟩, ⟨"29.512", "5.6.3.12"⟩, ⟨"29.512", "5.6.3.13"⟩, ⟨"29.512", "5.6.3.18"⟩, ⟨"29.512", "5.6.3.19"⟩,
    ⟨"29.512", "5.6.3.20"⟩, ⟨"29.512", "5.6.3.21"⟩, ⟨"29.512", "5.6.3.22"⟩, ⟨"29.512", "5.6.3.23"⟩, ⟨"29.512", "5.6.3.29"⟩, ⟨"29.512", "5.6.3.31"⟩, ⟨"29.512", "5.6.3.32"⟩, ⟨"29.512", "5.6.3.33"⟩,
    ⟨"29.512", "5.6.3.34"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := !(meaningsRead (meaningsIn decisionEnumerations) x).isEmpty
  demands x := (meaningsRead (meaningsIn decisionEnumerations) x).any fun m => x.result == m.says
  respected := { type := "FlowDirection", value := readJson "\"UPLINK\"", result := "the filter applies to traffic from the UE" }
  broken := { type := "FlowDirection", value := readJson "\"UPLINK\"", result := "the filter applies to traffic towards the UE" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionValuesAreUnderstood.watch : Watch decisionValuesAreUnderstood where read := commonConclusions "decision values are understood"

/-- A value of a simple type of this specification has the form of its row (`policySimpleTypes`): an unsigned integer for a 5GSM cause and for a port number; text for the release cause of EPS, and for the packet filters of an IP flow and the content of a packet filter; octets in base64 for the application descriptor, the UE policy container and the report on URSP enforcement. -/
abbrev policySimpleTypesHaveTheirForm : Rule (CommonValue "policy simple types have their form") where
  sources := [⟨"29.512", "5.6.3.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := policySimpleTypes.any (·.1 == x.type)
  demands x := policyBook.fitsType x.type x.value
  respected := { type := "TsnPortNumber", value := readJson "3" }
  broken := { type := "TsnPortNumber", value := readJson "\"3\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policySimpleTypesHaveTheirForm.watch : Watch policySimpleTypesHaveTheirForm where read := valuesInMessages policyBook "policy simple types have their form"

/-- A value of FlowDirectionRm is one of the values of FlowDirection, or null. -/
abbrev removableDirectionMayBeNull : Rule (CommonValue "removable direction may be null") where
  sources := [⟨"29.512", "5.6.3.15"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.type == "FlowDirectionRm"
  demands x := policyBook.fitsType "FlowDirectionRm" x.value
  respected := { type := "FlowDirectionRm", value := readJson "null" }
  broken := { type := "FlowDirectionRm", value := readJson "\"BOTH\"" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removableDirectionMayBeNull.watch : Watch removableDirectionMayBeNull where read := valuesInMessages policyBook "removable direction may be null"

end FiveG.SmPolicy
