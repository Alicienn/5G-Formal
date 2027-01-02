import FiveG.SmPolicy.Node
import FiveG.SmPolicy.Tables
import FiveG.SmPolicy.Shared

/-! The framework of session management policy: the roles of the PCF and the SMF, PCC rules and session rules with their operations, policy decisions, requested data and condition data (29.512 4.1). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.CommonData

/-! ## Who asks whom -/

/-- A policy association is between an SMF and a PCF: the SMF asks for the session policies, as the only consumer that is known, and the PCF provides them and notifies. -/
abbrev sessionPoliciesAreBetweenSmfAndPcf : Rule (PolicySent "session policies are between smf and pcf") where
  sources := [⟨"29.512", "4.1.1"⟩, ⟨"29.512", "4.1.2"⟩]
  strength := .must
  actors := ["SMF", "PCF"]
  applies x := x.isRequest && x.byNf && x.op.isSome && x.sent.next.all (·.kind == .nf)
  demands x := let client := if x.opIn [.notifyUpdate, .notifyTermination] then "PCF" else "SMF"; x.sent.sender.nfType == client && x.sent.next.all (·.nfType == (if client == "PCF" then "SMF" else "PCF"))
  respected := { sent := policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}" }
  broken := { sent := { policyAsk .create "{\"supi\":\"imsi-262010000000001\",\"pduSessionId\":5,\"dnn\":\"internet\",\"notificationUri\":\"https://smf1.example.com/notify/7\",\"pduSessionType\":\"IPV4\",\"sliceInfo\":{\"sst\":1}}" with sender := { anSmf with nfType := "AMF" } } }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionPoliciesAreBetweenSmfAndPcf.watch : Watch sessionPoliciesAreBetweenSmfAndPcf where read := policyMessages "session policies are between smf and pcf"

/-- For each way to serve the UE, the SMF that asks and the PCF that decides: in local breakout the PCF is the V-PCF; home routed, the SMF is the H-SMF and the PCF is the H-PCF. -/
def policyPartners : List (String × String × String) := [("the UE does not roam", "SMF", "PCF"), ("the UE roams with local breakout", "SMF", "V-PCF"), ("the UE roams and its session is home routed", "H-SMF", "H-PCF")]

/-- The SMF asks the PCF when the UE does not roam, and the V-PCF with local breakout; for a home routed session, the H-SMF asks the H-PCF (`policyPartners`). -/
abbrev policyPartnersFitTheRoaming : Rule (PolicyDeed "policy partners fit the roaming") where
  sources := [⟨"29.512", "4.1.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.deed == "asks for the session policies" && policyPartners.any fun (c, _) => x.holds [c]
  demands x := x.done && policyPartners.any fun (c, s, p) => x.holds [c] && x.knows "the role of the SMF" == [s] && x.knows "the role of the PCF" == [p]
  respected := { nfType := "SMF", deed := "asks for the session policies", told := [("the UE roams with local breakout", true)], known := [("the role of the SMF", "SMF"), ("the role of the PCF", "V-PCF")], done := true }
  broken := { nfType := "SMF", deed := "asks for the session policies", told := [("the UE roams and its session is home routed", true)], known := [("the role of the SMF", "H-SMF"), ("the role of the PCF", "V-PCF")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyPartnersFitTheRoaming.watch : Watch policyPartnersFitTheRoaming where read := policyDeeds "policy partners fit the roaming"

/-! ## The PCF -/

/-- What the PCF does for the SMF with the service. -/
def serviceTasks : List String := [
  "the provisioning of session policies and PCC rules", "the update of session policies and PCC rules", "the removal of session policies and PCC rules", "policy control decisions",
  "flow based charging control"]

/-- The PCF provides, updates and removes the session policies and the PCC rules of the SMF, and is responsible for the policy control decisions and for flow based charging control (`serviceTasks`). `about`: the element of the list. -/
abbrev pcfProvidesSessionPolicies : Rule (PolicyDeed "pcf provides session policies") where
  sources := [⟨"29.512", "4.1.1"⟩, ⟨"29.512", "4.1.3.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.deed == "takes care of" && serviceTasks.contains x.about
  demands x := x.done
  respected := { nfType := "PCF", deed := "takes care of", about := "policy control decisions", done := true }
  broken := { nfType := "PCF", deed := "takes care of", about := "flow based charging control", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfProvidesSessionPolicies.watch : Watch pcfProvidesSessionPolicies where read := policyDeeds "pcf provides session policies"

/-- What the service can be used for. -/
def serviceUses : List String := [
  "charging control", "policy control", "application detection and control", "access traffic steering, switching and splitting in an MA PDU session"]

/-- The service may be used for charging control, for policy control, for the detection and control of applications, and for access traffic steering, switching and splitting in an MA PDU session (`serviceUses`). `about`: the element of the list. -/
abbrev serviceMayServeTheseUses : Rule (PolicyDeed "service may serve these uses") where
  sources := [⟨"29.512", "4.1.1"⟩]
  strength := .may
  actors := ["SMF", "PCF"]
  applies x := x.isNf ["SMF", "PCF"] && x.deed == "uses the service for" && serviceUses.contains x.about
  demands x := x.done
  respected := { nfType := "SMF", deed := "uses the service for", about := "policy control", done := true }
  broken := { nfType := "SMF", deed := "uses the service for", about := "charging control", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def serviceMayServeTheseUses.watch : Watch serviceMayServeTheseUses where read := policyDeeds "service may serve these uses"

/-- What the policies for the SMF may be about. -/
def policyAreas : List String := [
  "the detection of applications and service data flows", "gating", "QoS", "flow based charging", "traffic steering control", "usage monitoring control", "access traffic steering",
  "switching and steering in an MA PDU session", "the report of access network information", "the UMIC, the PMIC and the TSCAI input container", "RAN support information"]

/-- The policies that the PCF provides to the SMF may be about each of these areas, among others (`policyAreas`). `about`: the element of the list. -/
abbrev policiesMayConcernTheseAreas : Rule (PolicyDeed "policies may concern these areas") where
  sources := [⟨"29.512", "4.1.3.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.deed == "provides policies for" && policyAreas.contains x.about
  demands x := x.done
  respected := { nfType := "PCF", deed := "provides policies for", about := "gating", done := true }
  broken := { nfType := "PCF", deed := "provides policies for", about := "QoS", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policiesMayConcernTheseAreas.watch : Watch policiesMayConcernTheseAreas where read := policyDeeds "policies may concern these areas"

/-- On what the PCF may base its decisions. -/
def decisionSources : List String := [
  "information from the AF, such as that on the session, the media and the subscriber", "information from the UDR", "information from the AMF, such as that on the UE and its access",
  "information from the SMF", "information from the NWDAF", "information from the NEF", "information from the CHF on spending limits", "information from the TSCTSF or the TSN AF",
  "its own preconfigured policy context"]

/-- The PCF may base its policy decisions on one or more of these sources (`decisionSources`). `about`: the element of the list. -/
abbrev decisionsMayRestOnTheseSources : Rule (PolicyDeed "decisions may rest on these sources") where
  sources := [⟨"29.512", "4.1.3.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.deed == "bases a decision on" && decisionSources.contains x.about
  demands x := x.done
  respected := { nfType := "PCF", deed := "bases a decision on", about := "information from the UDR", done := true }
  broken := { nfType := "PCF", deed := "bases a decision on", about := "information from the NEF", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionsMayRestOnTheseSources.watch : Watch decisionsMayRestOnTheseSources where read := policyDeeds "decisions may rest on these sources"

/-! ## The SMF -/

/-- What the decisions are about that the SMF enforces. -/
def enforcedPolicies : List String := [
  "service flow detection", "QoS", "charging", "gating", "the report of traffic usage", "traffic steering", "access traffic steering, switching and splitting in an MA PDU session"]

/-- The SMF enforces the session policy decisions of the PCF on each of these subjects (`enforcedPolicies`). `about`: the element of the list. -/
abbrev smfEnforcesSessionPolicies : Rule (PolicyDeed "smf enforces session policies") where
  sources := [⟨"29.512", "4.1.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.deed == "enforces the decisions of the PCF on" && enforcedPolicies.contains x.about
  demands x := x.done
  respected := { nfType := "SMF", deed := "enforces the decisions of the PCF on", about := "QoS", done := true }
  broken := { nfType := "SMF", deed := "enforces the decisions of the PCF on", about := "gating", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfEnforcesSessionPolicies.watch : Watch smfEnforcesSessionPolicies where read := policyDeeds "smf enforces session policies"

/-- What an SMF supports, with the case in which a function applies, if it does not always. -/
def smfFunctions : List CommonDuty := [
  ⟨"sends the attributes of the PDU session to the PCF", [[]]⟩, ⟨"asks the PCF for PCC rules and receives them", [[]]⟩, ⟨"binds service data flows to QoS flows as 29.513 says", [[]]⟩,
  ⟨"derives rules from the PCC rules and gives them to the UPF, or removes them there, as 29.244 says", [[]]⟩, ⟨"derives the QoS rules for the UE", [[]]⟩,
  ⟨"derives the QoS profile for the access network", [[]]⟩, ⟨"derives the ATSSS rules for the UE", [["the PDU session is an MA PDU session"]]⟩,
  ⟨"passes the PMIC of the DS-TT unchanged to and from the UE with its DS-TT", [["a DS-TT serves the PDU session"]]⟩,
  ⟨"passes the UMIC and the PMIC of the NW-TT unchanged to and from the UPF with its NW-TT", [["an NW-TT serves the PDU session"]]⟩,
  ⟨"adapts the TSCAI input to the 5GS grandmaster and gives the TSCAI to the RAN", [["the SMF received TSCAI input"]]⟩, ⟨"handles the policy control request triggers", [[]]⟩,
  ⟨"handles the policy information of the PDU session", [[]]⟩]

/-- The SMF supports the functions of `smfFunctions`: it sends the attributes of the session, gets PCC rules, binds flows, derives the rules for the UPF, the UE and the access network, passes on the containers of the TSC user plane node, adapts the TSCAI input, and handles triggers and policy information. -/
abbrev smfSupportsPolicyFunctions : Rule (PolicyDeed "smf supports policy functions") where
  sources := [⟨"29.512", "4.1.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue smfFunctions
  demands x := x.done
  respected := { nfType := "SMF", deed := "sends the attributes of the PDU session to the PCF", done := true }
  broken := { nfType := "SMF", deed := "handles the policy information of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfSupportsPolicyFunctions.watch : Watch smfSupportsPolicyFunctions where read := policyDeeds "smf supports policy functions"

/-- What the SMF passes on from the UE. -/
def forwardingDuties : List CommonDuty := [
  ⟨"forwards the UE policy container to the PCF", [["the UE sent a UE policy container"]]⟩, ⟨"forwards the report on URSP enforcement to the PCF", [["the UE reported the enforcement of URSP rules"]]⟩]

/-- The SMF forwards to the PCF the UE policy containers, which concern URSP in EPS, and the reports on the enforcement of URSP rules that it gets from the UE (`forwardingDuties`). -/
abbrev smfForwardsUePolicyInformation : Rule (PolicyDeed "smf forwards ue policy information") where
  sources := [⟨"29.512", "4.1.3.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue forwardingDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "forwards the UE policy container to the PCF", told := [("the UE sent a UE policy container", true)], done := true }
  broken := { nfType := "SMF", deed := "forwards the report on URSP enforcement to the PCF", told := [("the UE reported the enforcement of URSP rules", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfForwardsUePolicyInformation.watch : Watch smfForwardsUePolicyInformation where read := policyDeeds "smf forwards ue policy information"

/-! ## PCC rules and session rules -/

/-- What makes up a rule. -/
def ruleDuties : List CommonDuty := [
  ⟨"applies the information of the objects to which the rule refers", [["the rule refers to other objects"]]⟩]

/-- A session rule or a PCC rule consists of its own information and of that in the objects to which it refers, such as condition data or usage monitoring data: the SMF applies both. -/
abbrev rulesIncludeWhatTheyReferTo : Rule (PolicyDeed "rules include what they refer to") where
  sources := [⟨"29.512", "4.1.4.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue ruleDuties
  demands x := x.done
  respected := { nfType := "SMF", deed := "applies the information of the objects to which the rule refers", told := [("the rule refers to other objects", true)], done := true }
  broken := { nfType := "SMF", deed := "applies the information of the objects to which the rule refers", told := [("the rule refers to other objects", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rulesIncludeWhatTheyReferTo.watch : Watch rulesIncludeWhatTheyReferTo where read := policyDeeds "rules include what they refer to"

/-- For each kind of rule, the operations that it has. -/
def ruleOperations : List (String × List String) := [("dynamic PCC rule", ["installs the rule", "modifies the rule", "removes the rule"]), ("predefined PCC rule", ["activates the rule", "deactivates the rule"]), ("session rule", ["installs the rule", "modifies the rule", "removes the rule"])]
def isRuleOperation (deed : String) : Bool := ruleOperations.any (·.2.contains deed)
def hasRuleOperation (kind deed : String) : Bool := ruleOperations.any fun (k, l) => k == kind && l.contains deed

/-- The PCF may at any time install, modify and remove dynamic PCC rules, and activate and deactivate predefined ones; it installs, modifies and removes session rules (`ruleOperations`). `about`: the kind of rule. -/
abbrev rulesHaveTheirOperations : Rule (PolicyDeed "rules have their operations") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩, ⟨"29.512", "4.1.4.2.2"⟩, ⟨"29.512", "4.1.4.3.2"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && hasRuleOperation x.about x.deed
  demands x := x.done
  respected := { nfType := "PCF", deed := "modifies the rule", about := "dynamic PCC rule", done := true }
  broken := { nfType := "PCF", deed := "activates the rule", about := "predefined PCC rule", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rulesHaveTheirOperations.watch : Watch rulesHaveTheirOperations where read := policyDeeds "rules have their operations"

/-- The PCF does not use an operation on a rule that its kind does not have: a dynamic PCC rule or a session rule is not activated or deactivated, and a predefined PCC rule, which is configured in the SMF, is not installed, modified or removed (`ruleOperations`). -/
abbrev rulesHaveNoOtherOperation : Rule (PolicyDeed "rules have no other operation") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩, ⟨"29.512", "4.1.4.2.2"⟩, ⟨"29.512", "4.1.4.3.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && isRuleOperation x.deed && ruleOperations.any (·.1 == x.about) && !hasRuleOperation x.about x.deed
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "installs the rule", about := "predefined PCC rule", done := false }
  broken := { nfType := "PCF", deed := "activates the rule", about := "session rule", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rulesHaveNoOtherOperation.watch : Watch rulesHaveNoOtherOperation where read := policyDeeds "rules have no other operation"

/-- Where session rules do not come from. -/
def sessionRuleLimits : List CommonDuty := [
  ⟨"applies a session rule of its own configuration", [[]]⟩]

/-- There are only dynamic session rules, which the PCF provisions: the SMF applies no session rule of its own configuration. -/
abbrev sessionRulesAreDynamic : Rule (PolicyDeed "session rules are dynamic") where
  sources := [⟨"29.512", "4.1.4.3.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue sessionRuleLimits
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "applies a session rule of its own configuration", done := false }
  broken := { nfType := "SMF", deed := "applies a session rule of its own configuration", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionRulesAreDynamic.watch : Watch sessionRulesAreDynamic where read := policyDeeds "session rules are dynamic"

/-- How a group of predefined PCC rules is named. -/
def ruleBaseDuties : List CommonDuty := [
  ⟨"gives the identity of the rule base in pccRuleId", [["the PCF activates a predefined PCC rule base"]]⟩]

/-- To activate a predefined PCC rule base of the SMF, the PCF gives its identity as the identity of a PCC rule. -/
abbrev ruleBaseIsNamedByTheRuleId : Rule (PolicyDeed "rule base is named by the rule id") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue ruleBaseDuties
  demands x := x.done
  respected := { nfType := "PCF", deed := "gives the identity of the rule base in pccRuleId", told := [("the PCF activates a predefined PCC rule base", true)], done := true }
  broken := { nfType := "PCF", deed := "gives the identity of the rule base in pccRuleId", told := [("the PCF activates a predefined PCC rule base", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruleBaseIsNamedByTheRuleId.watch : Watch ruleBaseIsNamedByTheRuleId where read := policyDeeds "rule base is named by the rule id"

/-- Where the dynamic PCC rules come from, and groups of predefined ones. -/
def pcfRuleFreedoms : List CommonDuty := [
  ⟨"takes a dynamic PCC rule from those predefined in the PCF", [[]]⟩, ⟨"generates a dynamic PCC rule", [[]]⟩, ⟨"activates a group of predefined PCC rules", [[]]⟩,
  ⟨"activates a predefined PCC rule base of the SMF", [["the SMF has the rule base"]]⟩]

/-- A dynamic PCC rule may be predefined in the PCF or generated when it is needed. The PCF may group predefined PCC rules and activate a group of them, also a rule base of the SMF (`pcfRuleFreedoms`). -/
abbrev pcfMayPrepareRules : Rule (PolicyDeed "pcf may prepare rules") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue pcfRuleFreedoms
  demands x := x.done
  respected := { nfType := "PCF", deed := "takes a dynamic PCC rule from those predefined in the PCF", done := true }
  broken := { nfType := "PCF", deed := "activates a predefined PCC rule base of the SMF", told := [("the SMF has the rule base", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfMayPrepareRules.watch : Watch pcfMayPrepareRules where read := policyDeeds "pcf may prepare rules"

/-- Groups of predefined PCC rules in the SMF. -/
def smfRuleFreedoms : List CommonDuty := [
  ⟨"groups predefined PCC rules in a rule base", [[]]⟩]

/-- Predefined PCC rules may be grouped in the SMF as rule bases. -/
abbrev smfMayGroupRules : Rule (PolicyDeed "smf may group rules") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue smfRuleFreedoms
  demands x := x.done
  respected := { nfType := "SMF", deed := "groups predefined PCC rules in a rule base", done := true }
  broken := { nfType := "SMF", deed := "groups predefined PCC rules in a rule base", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfMayGroupRules.watch : Watch smfMayGroupRules where read := policyDeeds "smf may group rules"

/-! ## The information elements of a PCC rule -/

/-- The information elements that every PCC rule has (Table 4.1.4.2.1-1). -/
def mandatoryElements : List String := [
  "rule identifier", "precedence", "service data flow template", "5QI", "ARP"]

/-- Those that it may have. An alternative QoS parameter set has elements of its own. -/
def optionalElements : List String := [
  "mute for notification", "expedited transfer indication", "charging key", "service identifier", "sponsor identifier", "application service provider identifier", "charging method",
  "flow handling while credit is requested", "measurement method", "AF record information", "service identifier level reporting", "gate status", "QoS notification control (QNC)",
  "reflective QoS control", "MBR (UL/DL)", "GBR (UL/DL)", "UL sharing indication", "DL sharing indication", "redirect", "redirect destination", "bind to default QoS flow", "priority level",
  "averaging window", "maximum data burst volume", "no notification of the UE when alternative QoS profiles change", "precedence for TFT packet filter allocation", "ECN marking for L4S",
  "multi-modal service ID", "recommendation of an uplink bit rate by the RAN", "user location required", "UE timezone required", "satellite identifier required", "monitoring key",
  "traffic steering policy identifier(s)", "metadata", "data network access identifier", "per DNAI: traffic steering policy identifier", "per DNAI: N6 traffic routing information",
  "AF subscription to user plane path changes", "indication of UE IP address preservation", "indication of traffic correlation", "information on user plane latency requirements",
  "EAS IP replacement information", "simultaneous connectivity at edge relocation", "traffic correlation ID", "common EAS IP address", "FQDN(s)", "NEF information", "indication of EAS rediscovery",
  "indication of considering N6 delay", "header handling control information", "UL maximum packet loss rate", "DL maximum packet loss rate", "application descriptors", "steering functionality",
  "steering mode (UL/DL)", "steering mode indicator", "threshold value(s)", "charging for Non-3GPP access", "usage monitoring for Non-3GPP access", "IP multicast traffic control information",
  "QoS parameter(s) to be measured", "reporting frequency", "target of reporting", "indication of direct event notification", "data collection application identifier", "packet delay budget",
  "packet error rate", "GBR (UL/DL) of an alternative QoS parameter set", "burst arrival time", "periodicity", "flow direction", "survival time", "time domain", "burst arrival time window",
  "capability for BAT adaptation", "periodicity range", "periodicity (UL/DL)", "traffic parameter(s) to be measured", "reporting condition", "supported features of NF service consumer",
  "PDU set QoS parameters (UL/DL)", "protocol description (UL/DL)", "end of data burst marking indication", "data burst size marking indication", "TTNB indication", "on-path N6 signaling information"]

/-- A PCC rule has an identity that is unique in the PDU session, a precedence, a service data flow template, a 5QI and an ARP (`mandatoryElements`), in itself or in the objects to which it refers. `about`: the element of the list. -/
abbrev pccRulesHaveMandatoryElements : Rule (PolicyDeed "pcc rules have mandatory elements") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.deed == "makes the PCC rule have the element" && mandatoryElements.contains x.about
  demands x := x.done
  respected := { nfType := "PCF", deed := "makes the PCC rule have the element", about := "rule identifier", done := true }
  broken := { nfType := "PCF", deed := "makes the PCC rule have the element", about := "precedence", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pccRulesHaveMandatoryElements.watch : Watch pccRulesHaveMandatoryElements where read := policyDeeds "pcc rules have mandatory elements"

/-- A PCC rule may have each of the other information elements (`optionalElements`). `about`: the element of the list. -/
abbrev pccRulesMayHaveOptionalElements : Rule (PolicyDeed "pcc rules may have optional elements") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.deed == "gives the PCC rule the element" && optionalElements.contains x.about
  demands x := x.done
  respected := { nfType := "PCF", deed := "gives the PCC rule the element", about := "mute for notification", done := true }
  broken := { nfType := "PCF", deed := "gives the PCC rule the element", about := "expedited transfer indication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pccRulesMayHaveOptionalElements.watch : Watch pccRulesMayHaveOptionalElements where read := policyDeeds "pcc rules may have optional elements"

/-- The elements that a PCC rule has only in some case, with this case. -/
def elementCases : List (String × String) := [
  ("transport mode", "the steering functionality is MPQUIC-UDP, MPQUIC-IP or MPQUIC-E"), ("flow handling while credit is requested", "the charging method is online"),
  ("measurement by events", "the PCC rule is predefined, or has an application identity"), ("IP multicast traffic control information", "the UE is a 5G-RG connected over the NG-RAN"),
  ("an alternative QoS parameter set", "the service data flow is GBR with QoS notification control"),
  ("indication of traffic correlation", "all the sessions of the UEs of the 5G VN group should be correlated by a common DNAI"),
  ("ECN marking for L4S", "the PCF is configured to enable ECN marking for L4S explicitly for the traffic"), ("steering mode indicator", "the steering mode is LOAD_BALANCING"),
  ("measurement method", "the charging method is online or offline")]

/-- A PCC rule has some information elements only in their case (`elementCases`): the transport mode, the handling of a flow while credit is requested, the measurement method and that by events, the control of IP multicast, alternative QoS parameters, the correlation of traffic, explicit ECN marking for L4S and the steering mode indicator. `about`: the element. -/
abbrev elementsStayInTheirCase : Rule (PolicyDeed "elements stay in their case") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.deed == "gives the PCC rule the element" && elementCases.any fun (e, c) => e == x.about && x.told.contains (c, false)
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "gives the PCC rule the element", about := "transport mode", told := [("the steering functionality is MPQUIC-UDP, MPQUIC-IP or MPQUIC-E", false)], done := false }
  broken := { nfType := "PCF", deed := "gives the PCC rule the element", about := "flow handling while credit is requested", told := [("the charging method is online", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def elementsStayInTheirCase.watch : Watch elementsStayInTheirCase where read := policyDeeds "elements stay in their case"

/-- What the PCF does for two of the elements of 23.503 that have no attribute of their own: a flow that does not count in the usage of the session, and a PCC rule whose parameters apply to the QoS flow of the default QoS rule. -/
def elementDuties : List CommonDuty := [
  ⟨"names the PCC rule in exUsagePccRuleIds of the usage monitoring data of the session", [["the flow of the PCC rule does not count in the usage of the PDU session"]]⟩,
  ⟨"provisions a default QoS with a GBR or delay critical GBR 5QI, and the PCC rule bound to the default QoS flow", [["the PCC rule is bound to the default QoS flow and its parameters are applied"]]⟩]

/-- To leave a flow out of the usage of the PDU session, the PCF names its PCC rule in `exUsagePccRuleIds` of the usage monitoring data of the session, as 4.2.6.5.3 says. To bind a PCC rule to the QoS flow of the default QoS rule and apply its parameters, it provisions a default QoS with a GBR or delay critical GBR 5QI and a PCC rule bound to this flow, as 4.2.6.2.1 says (`elementDuties`). -/
abbrev pcfExpressesTheseElements : Rule (PolicyDeed "pcf expresses these elements") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue elementDuties
  demands x := x.done
  respected := { nfType := "PCF", deed := "names the PCC rule in exUsagePccRuleIds of the usage monitoring data of the session", told := [("the flow of the PCC rule does not count in the usage of the PDU session", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions a default QoS with a GBR or delay critical GBR 5QI, and the PCC rule bound to the default QoS flow", told := [("the PCC rule is bound to the default QoS flow and its parameters are applied", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pcfExpressesTheseElements.watch : Watch pcfExpressesTheseElements where read := policyDeeds "pcf expresses these elements"

/-- What the SMF does with some of the elements: the gate lets a flow pass or discards it; the location, with the time at which the UE was last known there when the QoS flow is deactivated, the time zone and the satellite are reported when they are asked for; for non-3GPP access, a parameter of charging or usage that has no value of its own takes the general one. -/
def elementUses : List CommonDuty := [
  ⟨"lets the service data flow pass", [["the gate of the PCC rule is open"]]⟩, ⟨"discards the service data flow", [["the gate of the PCC rule is closed"]]⟩,
  ⟨"reports the location of the UE", [["the PCC rule requires the location of the UE"]]⟩,
  ⟨"reports when the UE was last known to be in the location", [["the PCC rule requires the location of the UE", "the QoS flow is deactivated", "the time is available"]]⟩,
  ⟨"reports the time zone of the UE", [["the PCC rule requires the time zone of the UE"]]⟩,
  ⟨"reports the serving satellite of the UE", [["the PCC rule requires the satellite of the UE", "the gNB of the UE is on board the satellite"]]⟩,
  ⟨"takes the general parameter of charging for non-3GPP access", [["the parameter is not given for non-3GPP access", "it is a parameter of charging"]]⟩,
  ⟨"takes the general parameter of usage monitoring for non-3GPP access", [["the parameter is not given for non-3GPP access", "it is a parameter of usage monitoring"]]⟩]

/-- The SMF lets the flow of a PCC rule pass when its gate is open and discards it when it is closed; it reports the location, the time zone and the serving satellite of the UE that the PCC rule asks for; and for non-3GPP access of an MA PDU session it takes the general parameters of charging and usage monitoring where no own ones are given (`elementUses`). -/
abbrev smfUsesTheElements : Rule (PolicyDeed "smf uses the elements") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue elementUses
  demands x := x.done
  respected := { nfType := "SMF", deed := "lets the service data flow pass", told := [("the gate of the PCC rule is open", true)], done := true }
  broken := { nfType := "SMF", deed := "takes the general parameter of usage monitoring for non-3GPP access", told := [("the parameter is not given for non-3GPP access", true), ("it is a parameter of usage monitoring", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfUsesTheElements.watch : Watch smfUsesTheElements where read := policyDeeds "smf uses the elements"

/-- Where the transport mode is used. -/
def transportWishes : List CommonDuty := [
  ⟨"applies with its MPQUIC functionality the transport mode to the matching traffic", [["the PCC rule has a transport mode"]]⟩]

/-- The transport mode of a PCC rule should be applied to the matching traffic by the functionality MPQUIC-UDP, MPQUIC-IP or MPQUIC-E, which the UE and the UPF have. -/
abbrev transportModeIsApplied : Rule (PolicyDeed "transport mode is applied") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩]
  strength := .should
  actors := ["UE", "UPF"]
  applies x := x.isNf ["UE", "UPF"] && x.isDue transportWishes
  demands x := x.done
  respected := { nfType := "UPF", deed := "applies with its MPQUIC functionality the transport mode to the matching traffic", told := [("the PCC rule has a transport mode", true)], done := true }
  broken := { nfType := "UPF", deed := "applies with its MPQUIC functionality the transport mode to the matching traffic", told := [("the PCC rule has a transport mode", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportModeIsApplied.watch : Watch transportModeIsApplied where read := policyDeeds "transport mode is applied"

/-! ## Policy decisions -/

/-- For a session rule, each type of policy decision and condition data: the attributes that it always has, and those that it may have. A charging decision also has its rating group, when it is first provisioned. -/
def policyParts : List (String × List String × List String) := [
  ("SessionRule", ["sessRuleId"], ["authSessAmbr", "authDefQos", "refUmData", "refUmN3gData", "refCondData"]),
  ("TrafficControlData", ["tcId"], ["flowStatus", "l4sInd", "redirectInfo", "addRedirectInfo", "muteNotif", "trafficSteeringPolIdUl", "trafficSteeringPolIdDl", "metadata", "routeToLocs", "upPathChgEvent", "maxAllowedUpLat", "easIpReplaceInfos", "traffCorreInd", "tfcCorreInfo", "simConnInd", "simConnTerm", "n6DelayInd", "steerFun", "transMode", "steerModeDl", "steerModeUl", "mulAccCtrl", "datEndMarkInd", "payloadHdrReq", "datBurstSizeInd", "onPathN6SigInfo", "timetoNextBurstInd"]),
  ("QosData", ["qosId"], ["5qi", "arp", "qnc", "maxPacketLossRateUl", "maxPacketLossRateDl", "maxbrUl", "maxbrDl", "gbrUl", "gbrDl", "priorityLevel", "averWindow", "maxDataBurstVol", "extMaxDataBurstVol", "defQosFlowIndication", "sharingKeyUl", "sharingKeyDl", "reflectiveQos", "packetDelayBudget", "packetErrorRate", "pduSetQosUl", "pduSetQosDl"]),
  ("ChargingData", ["chgId"], ["meteringMethod", "online", "offline", "sdfHandl", "reportingLevel", "serviceId", "sponsorId", "appSvcProvId", "afChargingIdentifier", "afChargId"]),
  ("UsageMonitoringData", ["umId"], ["volumeThreshold", "volumeThresholdUplink", "volumeThresholdDownlink", "timeThreshold", "monitoringTime", "nextVolThreshold", "nextVolThresholdUplink", "nextVolThresholdDownlink", "nextTimeThreshold", "inactivityTime", "exUsagePccRuleIds"]),
  ("QosMonitoringData", ["qmId", "reqQosMonParams", "repFreqs"], ["repThreshDl", "repThreshUl", "repThreshRp", "conThreshDl", "conThreshUl", "repThreshDatRateDl", "repThreshDatRateUl", "avlBitrateUlThrs", "avlBitrateDlThrs", "waitTime", "repPeriod", "notifyUri", "notifyCorreId", "directNotifInd", "dataCollAppId"]),
  ("ConditionData", ["condId"], ["activationTime", "deactivationTime", "accessType", "ratType"])]
example : policyParts.all (fun (t, a, b) => (a ++ b).all ((rowsIn policyBook.objects t).map (·.name)).contains) = true := by decide +kernel

/-- A session rule, a policy decision of each type and condition data have their identity; QoS monitoring data also have the parameters to measure and the reporting frequency; charging data also have the rating group, when they are first provisioned (`policyParts`). -/
abbrev policyObjectsHaveTheirParts : Rule (CommonValue "policy objects have their parts") where
  sources := [⟨"29.512", "4.1.4.3.1"⟩, ⟨"29.512", "4.1.4.4.2"⟩, ⟨"29.512", "4.1.4.4.3"⟩, ⟨"29.512", "4.1.4.4.4"⟩, ⟨"29.512", "4.1.4.4.5"⟩, ⟨"29.512", "4.1.4.4.6"⟩, ⟨"29.512", "4.1.8"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := policyParts.any (·.1 == x.type) && !(x.value matches .null)
  demands x := (policyParts.all fun (t, l, _) => t != x.type || l.all x.value.has) && (x.type != "ChargingData" || !x.holds [firstTime] || x.value.has "ratingGroup")
  respected := { type := "SessionRule", value := readJson "{\"sessRuleId\":\"s1\"}" }
  broken := { type := "ChargingData", value := readJson "{\"chgId\":\"c1\"}", told := [(firstTime, true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyObjectsHaveTheirParts.watch : Watch policyObjectsHaveTheirParts where read := valuesInMessages policyBook "policy objects have their parts"

/-- A session rule, a policy decision of each type and condition data may have each of the other attributes of their row (`policyParts`). -/
abbrev policyObjectsMayHaveTheseParts : Rule (CommonValue "policy objects may have these parts") where
  sources := [⟨"29.512", "4.1.4.3.1"⟩, ⟨"29.512", "4.1.4.4.2"⟩, ⟨"29.512", "4.1.4.4.3"⟩, ⟨"29.512", "4.1.4.4.4"⟩, ⟨"29.512", "4.1.4.4.5"⟩, ⟨"29.512", "4.1.4.4.6"⟩, ⟨"29.512", "4.1.8"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := policyParts.any (·.1 == x.type) && !(x.value matches .null)
  demands x := policyParts.any fun (t, _, l) => t == x.type && hasOneOf x.value l
  respected := { type := "QosData", value := readJson "{\"qosId\":\"q1\",\"qnc\":true}" }
  broken := { type := "QosData", value := readJson "{\"qosId\":\"q1\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def policyObjectsMayHaveTheseParts.watch : Watch policyObjectsMayHaveTheseParts where read := valuesInMessages policyBook "policy objects may have these parts"

/-- A traffic control decision has a transport mode only when its steering functionality is MPQUIC-UDP, MPQUIC-IP or MPQUIC-E. -/
abbrev transportModeNeedsMpquic : Rule (CommonValue "transport mode needs mpquic") where
  sources := [⟨"29.512", "4.1.4.2.1"⟩, ⟨"29.512", "4.1.4.4.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "TrafficControlData" && x.value.has "transMode" && x.value.has "steerFun"
  demands x := ["MPQUIC", "MPQUIC_IP", "MPQUIC_E"].contains (x.text "steerFun")
  respected := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"steerFun\":\"MPQUIC\",\"transMode\":\"STREAM_MODE\"}" }
  broken := { type := "TrafficControlData", value := readJson "{\"tcId\":\"t1\",\"steerFun\":\"MPTCP\",\"transMode\":\"STREAM_MODE\"}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportModeNeedsMpquic.watch : Watch transportModeNeedsMpquic where read := valuesInMessages policyBook "transport mode needs mpquic"

/-- The references of a PCC rule to policy decisions, by type of decision. Those for non-3GPP access, and the alternative sets of QoS parameters, are apart. -/
def decisionReferences : List String := ["refTcData", "refQosData", "refChgData", "refUmData", "refQosMon"]

/-- A PCC rule refers to one policy decision of each type at most (`decisionReferences`). With EnQoSMon, it may refer to several QoS monitoring decisions, as 5.6.2.6 says. -/
abbrev oneDecisionOfEachType : Rule (CommonValue "one decision of each type") where
  sources := [⟨"29.512", "4.1.4.4.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "PccRule" && hasOneOf x.value decisionReferences
  demands x := decisionReferences.all fun n => (valuesAlong [n] x.value).length ≤ 1 || (n == "refQosMon" && !x.told.contains (feature "EnQoSMon", false))
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refQosData\":[\"q1\"]}" }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"refQosData\":[\"q1\",\"q2\"]}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneDecisionOfEachType.watch : Watch oneDecisionOfEachType where read := valuesInMessages policyBook "one decision of each type"

/-- To how many rules a policy decision belongs. -/
def decisionFreedoms : List CommonDuty := [
  ⟨"links a policy decision to several PCC rules", [[]]⟩, ⟨"links a policy decision to several session rules", [[]]⟩]

/-- A policy decision may be linked to one or several PCC rules, or to one or several session rules (`decisionFreedoms`). -/
abbrev decisionsMayServeSeveralRules : Rule (PolicyDeed "decisions may serve several rules") where
  sources := [⟨"29.512", "4.1.4.4.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue decisionFreedoms
  demands x := x.done
  respected := { nfType := "PCF", deed := "links a policy decision to several PCC rules", done := true }
  broken := { nfType := "PCF", deed := "links a policy decision to several session rules", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decisionsMayServeSeveralRules.watch : Watch decisionsMayServeSeveralRules where read := policyDeeds "decisions may serve several rules"

/-! ## Requested data -/

/-- What the PCF does not keep. -/
def recordLimits : List CommonDuty := [
  ⟨"keeps an earlier request for rule data beside the last one", [[]]⟩, ⟨"keeps an earlier request for usage data beside the last one", [[]]⟩]

/-- The PCF records only the rule data and the usage data that it asked for last: it keeps no earlier request (`recordLimits`). -/
abbrev onlyTheLastRequestIsRecorded : Rule (PolicyDeed "only the last request is recorded") where
  sources := [⟨"29.512", "4.1.6"⟩, ⟨"29.512", "4.1.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue recordLimits
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "keeps an earlier request for rule data beside the last one", done := false }
  broken := { nfType := "PCF", deed := "keeps an earlier request for usage data beside the last one", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyTheLastRequestIsRecorded.watch : Watch onlyTheLastRequestIsRecorded where read := policyDeeds "only the last request is recorded"

/-- What the PCF keeps. -/
def recordDuties : List CommonDuty := [
  ⟨"records the last rule data that it asked for in lastReqRuleData", [["the PCF asked for rule data"]]⟩,
  ⟨"records the last usage data that it asked for in lastReqUsageData", [["the PCF asked for usage data"]]⟩]

/-- The PCF records the rule data that it asked for last in `lastReqRuleData`, and the usage data in `lastReqUsageData` (`recordDuties`). -/
abbrev lastRequestIsRecorded : Rule (PolicyDeed "last request is recorded") where
  sources := [⟨"29.512", "4.1.6"⟩, ⟨"29.512", "4.1.7"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isDue recordDuties
  demands x := x.done
  respected := { nfType := "PCF", deed := "records the last rule data that it asked for in lastReqRuleData", told := [("the PCF asked for rule data", true)], done := true }
  broken := { nfType := "PCF", deed := "records the last usage data that it asked for in lastReqUsageData", told := [("the PCF asked for usage data", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def lastRequestIsRecorded.watch : Watch lastRequestIsRecorded where read := policyDeeds "last request is recorded"

/-- A decision that asks for rule data has the kinds of data in `reqData` of `lastReqRuleData`. -/
abbrev ruleDataRequestsNameTheirKinds : Rule (CommonValue "rule data requests name their kinds") where
  sources := [⟨"29.512", "4.1.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && x.value.has "lastReqRuleData"
  demands x := hasAlong ["lastReqRuleData", "reqData"] x.value
  respected := { type := "SmPolicyDecision", value := readJson "{\"lastReqRuleData\":{\"refPccRuleIds\":[\"r1\"],\"reqData\":[\"USER_LOC_INFO\"]}}" }
  broken := { type := "SmPolicyDecision", value := readJson "{\"lastReqRuleData\":{\"refPccRuleIds\":[\"r1\"]}}" }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruleDataRequestsNameTheirKinds.watch : Watch ruleDataRequestsNameTheirKinds where read := valuesInMessages policyBook "rule data requests name their kinds"

/-- A decision that asks for rule data also has, in `policyCtrlReqTriggers`, the policy control request triggers for these data that are not set yet. -/
abbrev missingTriggersComeWithTheRequest : Rule (CommonValue "missing triggers come with the request") where
  sources := [⟨"29.512", "4.1.6"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && x.value.has "lastReqRuleData" && !(x.knows "a trigger for the requested data that is not set yet").isEmpty
  demands x := (x.knows "a trigger for the requested data that is not set yet").all ((valuesAlong ["policyCtrlReqTriggers"] x.value).map plainText).contains
  respected := { type := "SmPolicyDecision", value := readJson "{\"lastReqRuleData\":{\"refPccRuleIds\":[\"r1\"],\"reqData\":[\"USER_LOC_INFO\"]},\"policyCtrlReqTriggers\":[\"AN_INFO\"]}", told := [(feature "NetLoc", true)], known := [("a trigger for the requested data that is not set yet", "AN_INFO")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"lastReqRuleData\":{\"refPccRuleIds\":[\"r1\"],\"reqData\":[\"USER_LOC_INFO\"]}}", told := [(feature "NetLoc", true)], known := [("a trigger for the requested data that is not set yet", "AN_INFO")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def missingTriggersComeWithTheRequest.watch : Watch missingTriggersComeWithTheRequest where read := valuesInMessages policyBook "missing triggers come with the request"

/-- What the SMF reports because of a request. -/
def requestedReports : List CommonDuty := [
  ⟨"reports the requested information for the PCC rules", [["the SMF received lastReqRuleData"]]⟩,
  ⟨"reports the accumulated usage for the usage monitoring decisions", [["the SMF received lastReqUsageData"]]⟩]

/-- The SMF that receives a request for rule data reports the information for the PCC rules concerned; for a request for usage data, it reports the accumulated usage of the usage monitoring decisions concerned (`requestedReports`). -/
abbrev requestedDataAreReported : Rule (PolicyDeed "requested data are reported") where
  sources := [⟨"29.512", "4.1.6"⟩, ⟨"29.512", "4.1.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue requestedReports
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the requested information for the PCC rules", told := [("the SMF received lastReqRuleData", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the accumulated usage for the usage monitoring decisions", told := [("the SMF received lastReqUsageData", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestedDataAreReported.watch : Watch requestedDataAreReported where read := policyDeeds "requested data are reported"

/-- What a request for usage is worth after its report. -/
def answeredRequestLimits : List CommonDuty := [
  ⟨"reports usage again because of the same request", [["the usage that the PCF asked for was reported"]]⟩]

/-- Once the SMF reported the usage of a usage monitoring decision, the request for it is not valid any more: the SMF does not report again because of it. -/
abbrev answeredUsageRequestIsOver : Rule (PolicyDeed "answered usage request is over") where
  sources := [⟨"29.512", "4.1.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isDue answeredRequestLimits
  demands x := x.done == false
  respected := { nfType := "SMF", deed := "reports usage again because of the same request", told := [("the usage that the PCF asked for was reported", true)], done := false }
  broken := { nfType := "SMF", deed := "reports usage again because of the same request", told := [("the usage that the PCF asked for was reported", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answeredUsageRequestIsOver.watch : Watch answeredUsageRequestIsOver where read := policyDeeds "answered usage request is over"

end FiveG.SmPolicy
