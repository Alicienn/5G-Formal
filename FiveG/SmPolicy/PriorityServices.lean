import FiveG.SmPolicy.EnforcementWords

/-! Multimedia priority and mission critical services, sponsored data, versions of PCC rules, background data transfer and the number of packet filters (29.512 4.2.6.2.12 to 4.2.6.2.16, 4.2.6.2.19). -/
namespace FiveG.SmPolicy
open FiveG.Sbi
open FiveG.Nrf (textAt entriesOf)
open FiveG.CommonData

/-! ## Multimedia priority and mission critical services -/

/-- What the PCF does, and when. -/
def prioritizedRulesHaveTheirQosTable : List CommonDuty := [
  ⟨"provisions the PCC rules as 29.512 4.2.6.2.1 says", [["the PCF derives PCC rules for an MPS or another service"]]⟩,
  ⟨"sets an ARP and a 5QI suited to the MPS service in the PCC rule", [["the PCC rule is for an MPS service"]]⟩,
  ⟨"raises the ARP or changes the 5QI of the PCC rules to values suited to MPS", [["the priority PDU connectivity service for MPS is invoked"]]⟩,
  ⟨"provisions the PCC rules as 29.512 4.2.6.2.1 says", [["the PCF derives PCC rules for an MCS or another service"]]⟩,
  ⟨"sets an ARP and a 5QI suited to the MCS service in the PCC rule", [["the PCC rule is for an MCS service"]]⟩,
  ⟨"raises the ARP or changes the 5QI of the PCC rules to values suited to MCS", [["the priority PDU connectivity service for MCS is invoked"]]⟩,
  ⟨"generates the PCC rule by the normal procedures", [["the PCC rule is for a service other than MPS"]]⟩]

/-- PCC rules for a multimedia priority service (MPS) or a mission critical service (MCS), and PCC rules for other services, are provisioned as 4.2.6.2.1 says. Those for the priority service get an ARP and a 5QI that suit it. When the priority PDU connectivity service is invoked, by the subscription profile of the UDR or, for MPS, by an AF, the PCF raises the ARP of the PCC rules, or changes their 5QI, or both, to values that the service needs, with the QoS characteristics if there are some. (`prioritizedRulesHaveTheirQosTable`) -/
abbrev prioritizedRulesHaveTheirQos : Rule (PolicyDeed "prioritized rules have their qos") where
  sources := [⟨"29.512", "4.2.6.2.12.1"⟩, ⟨"29.512", "4.2.6.2.19.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled prioritizedRulesHaveTheirQosTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions the PCC rules as 29.512 4.2.6.2.1 says", told := [("the PCF derives PCC rules for an MPS or another service", true)], done := true }
  broken := { nfType := "PCF", deed := "generates the PCC rule by the normal procedures", told := [("the PCC rule is for a service other than MPS", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prioritizedRulesHaveTheirQos.watch : Watch prioritizedRulesHaveTheirQos where read := policyDeeds "prioritized rules have their qos"

/-- What the PCF may do, and when. -/
def prioritizedRulesMayUseAny5qiTable : List CommonDuty := [
  ⟨"authorizes a standardized 5QI", [["the PCC rule is for an MPS service"], ["the PCC rule is for an MCS service"]]⟩,
  ⟨"authorizes a standardized 5QI with a specific priority level as 29.512 4.2.6.6.2 says", [["the PCC rule is for an MPS service"], ["the PCC rule is for an MCS service"]]⟩,
  ⟨"authorizes a 5QI that is not standardized with signalled QoS characteristics as 29.512 4.2.6.6.3 says", [["the PCC rule is for an MPS service"], ["the PCC rule is for an MCS service"]]⟩]

/-- For a priority service, the PCF may authorize a standardized 5QI, a standardized 5QI with a priority level of its own, or a 5QI that is not standardized with its QoS characteristics. (`prioritizedRulesMayUseAny5qiTable`) -/
abbrev prioritizedRulesMayUseAny5qi : Rule (PolicyDeed "prioritized rules may use any 5qi") where
  sources := [⟨"29.512", "4.2.6.2.12.1"⟩, ⟨"29.512", "4.2.6.2.19.1"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled prioritizedRulesMayUseAny5qiTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "authorizes a standardized 5QI", told := [("the PCC rule is for an MPS service", true)], done := true }
  broken := { nfType := "PCF", deed := "authorizes a 5QI that is not standardized with signalled QoS characteristics as 29.512 4.2.6.6.3 says", told := [("the PCC rule is for an MCS service", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prioritizedRulesMayUseAny5qi.watch : Watch prioritizedRulesMayUseAny5qi where read := policyDeeds "prioritized rules may use any 5qi"

/-- What the PCF does, and when. -/
def prioritySubscriptionIsFollowedTable : List CommonDuty := [
  ⟨"checks the UDR for priority PDU connectivity, the MPS priority level and IMS priority support", [["the PCF received the request to create the policy association"]]⟩,
  ⟨"assigns an ARP of MPS to the default QoS flow and to the PCC rules of the IMS signalling flow", [["the PCF received the request to create the policy association", "the indication of IMS priority service support is set in the UDR", "the DNN is dedicated to IMS", "the subscriber has MPS"]]⟩,
  ⟨"checks the UDR for priority PDU connectivity, the MCS priority level and IMS priority support", [["the PCF received the request to create the policy association"]]⟩,
  ⟨"assigns an ARP of MCS to the default QoS flow and to the PCC rules of the IMS signalling flow", [["the PCF received the request to create the policy association", "the indication of IMS priority service support is set in the UDR", "the DNN is dedicated to IMS", "the subscriber has MCS"]]⟩,
  ⟨"derives the PCC rules and the QoS of the default QoS flow from the priority data of the UDR", [["the PCF received the request to create the policy association"]]⟩,
  ⟨"decides again on ARP, 5QI and QoS characteristics for the priority services", [["the UDR notified a change of the priority services of the subscriber"]]⟩,
  ⟨"provisions the modified QoS with the notification of 29.512 4.2.3.2", [["the UDR notified a change of the priority services of the subscriber", "the decisions change what the SMF has"]]⟩]

/-- For a request to create a policy association, the PCF checks in the UDR for the support of the priority PDU connectivity service, the priority level for MPS or MCS and the support of IMS priority service, and derives the PCC rules and the QoS of the default QoS flow from them. With IMS priority support and a DNN dedicated to IMS, it gives an ARP for the priority service to the default QoS flow and to the PCC rules of the IMS signalling flow. When the UDR tells of a change of these data, the PCF decides again on the ARP, the 5QI and the characteristics, and sends the changed data with the notification of 4.2.3.2, if there are some. (`prioritySubscriptionIsFollowedTable`) -/
abbrev prioritySubscriptionIsFollowed : Rule (PolicyDeed "priority subscription is followed") where
  sources := [⟨"29.512", "4.2.6.2.12.1"⟩, ⟨"29.512", "4.2.6.2.19.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled prioritySubscriptionIsFollowedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "checks the UDR for priority PDU connectivity, the MPS priority level and IMS priority support", told := [("the PCF received the request to create the policy association", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions the modified QoS with the notification of 29.512 4.2.3.2", told := [("the UDR notified a change of the priority services of the subscriber", true), ("the decisions change what the SMF has", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prioritySubscriptionIsFollowed.watch : Watch prioritySubscriptionIsFollowed where read := policyDeeds "priority subscription is followed"

/-- What the PCF does not do, and when. -/
def imsPriorityIsForItsDnnTable : List CommonDuty := [
  ⟨"considers the priority of IMS signalling for the ARP", [["the PCF received the request to create the policy association", (notSo "the DNN is dedicated to IMS")]]⟩]

/-- When the DNN is not dedicated to IMS, the PCF derives the ARP without considering the priority of IMS signalling. (`imsPriorityIsForItsDnnTable`) -/
abbrev imsPriorityIsForItsDnn : Rule (PolicyDeed "ims priority is for its dnn") where
  sources := [⟨"29.512", "4.2.6.2.12.1"⟩, ⟨"29.512", "4.2.6.2.19.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled imsPriorityIsForItsDnnTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "considers the priority of IMS signalling for the ARP", told := [("the PCF received the request to create the policy association", true), ("the DNN is dedicated to IMS", false)], done := false }
  broken := { nfType := "PCF", deed := "considers the priority of IMS signalling for the ARP", told := [("the PCF received the request to create the policy association", true), ("the DNN is dedicated to IMS", false)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsPriorityIsForItsDnn.watch : Watch imsPriorityIsForItsDnn where read := policyDeeds "ims priority is for its dnn"

/-- The default QoS flow has an ARP at least as good as those of the PCC rules: a priority level that is not greater than any of theirs, and the pre-emption capability if one of them has it. -/
def coversArps (flow : Json) (rules : List Json) : Bool := (numberOf (textIn flow "priorityLevel")).any (fun n => rules.all fun r => (numberOf (textIn r "priorityLevel")).all (n ≤ ·)) &&
  (!rules.any (textIn · "preemptCap" == "MAY_PREEMPT") || textIn flow "preemptCap" == "MAY_PREEMPT")

/-- While an AF session of an MPS or MCS service is active in the PDU session, the ARP priority level of the default QoS flow is at least as high, which means a number not greater, as the highest one among the authorized PCC rules of this service, and the default QoS flow has the pre-emption capability if one of these rules has it. `ARP of the default QoS flow` and `ARP of a PCC rule of the priority service` are what the PCF decided. -/
abbrev defaultFlowIsNoWorseThanPriorityRules : Rule (PolicyDeed "default flow is no worse than priority rules") where
  sources := [⟨"29.512", "4.2.6.2.12.1"⟩, ⟨"29.512", "4.2.6.2.19.1"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.done && x.deed == "gives the default QoS flow its ARP" && x.holds ["an AF session of the priority service, MPS or MCS, is active in the PDU session"] && !(x.knows "ARP of a PCC rule of the priority service").isEmpty
  demands x := (x.knows "ARP of the default QoS flow").any fun f => coversArps (readJson f) ((x.knows "ARP of a PCC rule of the priority service").map readJson)
  respected := { nfType := "PCF", deed := "gives the default QoS flow its ARP", told := [("an AF session of the priority service, MPS or MCS, is active in the PDU session", true)], known := [("ARP of the default QoS flow", "{\"priorityLevel\":3,\"preemptCap\":\"MAY_PREEMPT\"}"), ("ARP of a PCC rule of the priority service", "{\"priorityLevel\":3,\"preemptCap\":\"NOT_PREEMPT\"}"), ("ARP of a PCC rule of the priority service", "{\"priorityLevel\":8,\"preemptCap\":\"MAY_PREEMPT\"}")], done := true }
  broken := { nfType := "PCF", deed := "gives the default QoS flow its ARP", told := [("an AF session of the priority service, MPS or MCS, is active in the PDU session", true)], known := [("ARP of the default QoS flow", "{\"priorityLevel\":3,\"preemptCap\":\"NOT_PREEMPT\"}"), ("ARP of a PCC rule of the priority service", "{\"priorityLevel\":8,\"preemptCap\":\"MAY_PREEMPT\"}")], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def defaultFlowIsNoWorseThanPriorityRules.watch : Watch defaultFlowIsNoWorseThanPriorityRules where read := policyDeeds "default flow is no worse than priority rules"

/-- What the PCF does, and when. -/
def priorityConnectivityIsInvokedTable : List CommonDuty := [
  ⟨"derives PCC rules with an ARP and a 5QI suited to the priority service", [["the priority PDU connectivity service is invoked"]]⟩,
  ⟨"sets the ARP of the default QoS flow for the priority service", [["the priority PDU connectivity service is invoked"]]⟩,
  ⟨"sets the 5QI of the default QoS flow for the priority service", [["the priority PDU connectivity service is invoked"]]⟩,
  ⟨"sets the ARP of the PCC rules installed before for the priority service", [["the priority PDU connectivity service is invoked"]]⟩,
  ⟨"sets the 5QI of the PCC rules installed before for the priority service", [["the priority PDU connectivity service is invoked", "the 5QI of the PCC rules has to be modified"]]⟩,
  ⟨"provisions the PCC rules of the priority service", [["the priority PDU connectivity service is invoked"], ["the priority PDU connectivity service is revoked"]]⟩,
  ⟨"provisions the QoS of the default QoS flow as 29.512 4.2.6.3 says", [["the priority PDU connectivity service is invoked"], ["the priority PDU connectivity service is revoked"]]⟩]

/-- When the priority PDU connectivity service is invoked, the PCF derives its PCC rules with a suitable ARP and 5QI, sets the ARP and the 5QI of the default QoS flow for it, and sets the ARP of the PCC rules installed before, with their 5QI where it has to change. QoS characteristics go with the 5QI where there are some. It provisions these PCC rules and, as 4.2.6.3 says, the QoS of the default QoS flow. (`priorityConnectivityIsInvokedTable`) -/
abbrev priorityConnectivityIsInvoked : Rule (PolicyDeed "priority connectivity is invoked") where
  sources := [⟨"29.512", "4.2.6.2.12.2"⟩, ⟨"29.512", "4.2.6.2.19.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled priorityConnectivityIsInvokedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "derives PCC rules with an ARP and a 5QI suited to the priority service", told := [("the priority PDU connectivity service is invoked", true)], done := true }
  broken := { nfType := "PCF", deed := "provisions the QoS of the default QoS flow as 29.512 4.2.6.3 says", told := [("the priority PDU connectivity service is revoked", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityConnectivityIsInvoked.watch : Watch priorityConnectivityIsInvoked where read := policyDeeds "priority connectivity is invoked"

/-- What the PCF does, and when. -/
def priorityConnectivityIsRevokedTable : List CommonDuty := [
  ⟨"deletes the PCC rules of the priority service", [["the priority PDU connectivity service is revoked", "PCC rules of the priority service were provided"]]⟩,
  ⟨"sets the ARP of the default QoS flow to the normal one", [["the priority PDU connectivity service is revoked"]]⟩,
  ⟨"sets the 5QI of the default QoS flow as it decides", [["the priority PDU connectivity service is revoked"]]⟩,
  ⟨"sets the ARP of all the active PCC rules as it decides", [["the priority PDU connectivity service is revoked"]]⟩,
  ⟨"sets the 5QI of the active PCC rules as it decides", [["the priority PDU connectivity service is revoked", "the 5QI of the PCC rules has to be modified"]]⟩]

/-- When the priority PDU connectivity service is revoked, the PCF deletes its PCC rules if there were some, sets the ARP of the default QoS flow back to the normal one and its 5QI as it decides, and sets the ARP of all the active PCC rules as it finds suitable, with their 5QI where it has to change. (`priorityConnectivityIsRevokedTable`) -/
abbrev priorityConnectivityIsRevoked : Rule (PolicyDeed "priority connectivity is revoked") where
  sources := [⟨"29.512", "4.2.6.2.12.2"⟩, ⟨"29.512", "4.2.6.2.19.2"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled priorityConnectivityIsRevokedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "deletes the PCC rules of the priority service", told := [("the priority PDU connectivity service is revoked", true), ("PCC rules of the priority service were provided", true)], done := true }
  broken := { nfType := "PCF", deed := "sets the 5QI of the active PCC rules as it decides", told := [("the priority PDU connectivity service is revoked", true), ("the 5QI of the PCC rules has to be modified", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def priorityConnectivityIsRevoked.watch : Watch priorityConnectivityIsRevoked where read := policyDeeds "priority connectivity is revoked"

/-- What the PCF does, and when. -/
def imsPriorityIsFollowedTable : List CommonDuty := [
  ⟨"derives the PCC rules of the IMS priority service with ARP and 5QI from the information of N5 or Rx", [["the P-CSCF gave an MPS or MCS session indication with the service priority level"], ["the PCF received the indication that IMS priority service is active for the PDU session"]]⟩,
  ⟨"sets ARP and 5QI of the default QoS flow for the IMS priority service", [["the P-CSCF gave an MPS or MCS session indication with the service priority level", "the priority service requires another QoS of the default QoS flow"], ["the PCF received the indication that IMS priority service is active for the PDU session", "the priority service requires another QoS of the default QoS flow"]]⟩,
  ⟨"sets ARP and 5QI of the PCC rules of the IMS signalling flow for the IMS priority service", [["the P-CSCF gave an MPS or MCS session indication with the service priority level", "the priority service requires another QoS of the IMS signalling flow"], ["the PCF received the indication that IMS priority service is active for the PDU session", "the priority service requires another QoS of the IMS signalling flow"]]⟩,
  ⟨"deletes the PCC rules of the IMS priority service", [["the P-CSCF released all the sessions of the priority service", "the IMS priority service was deactivated for the PDU session"]]⟩,
  ⟨"sets ARP and 5QI of the default QoS flow for an inactive IMS priority service", [["the P-CSCF released all the sessions of the priority service", "the IMS priority service was deactivated for the PDU session", "the end of the priority service requires another QoS of the default QoS flow"]]⟩,
  ⟨"replaces ARP and 5QI of the PCC rules of the IMS signalling flow for an inactive IMS priority service", [["the P-CSCF released all the sessions of the priority service", "the IMS priority service was deactivated for the PDU session"]]⟩]

/-- When the P-CSCF tells of an MPS or MCS session with its priority level, or the IMS priority service is active for the session, the PCF derives the PCC rules of the IMS priority service with an ARP and a 5QI from the information of N5 or Rx, and, where this is required, sets those of the default QoS flow and of the PCC rules of the IMS signalling flow for the service. When all these sessions are released and the IMS priority service is deactivated, it deletes these PCC rules, sets the ARP and the 5QI of the default QoS flow, where required, and replaces those of the PCC rules of the IMS signalling flow, by values for the service being inactive. (`imsPriorityIsFollowedTable`) -/
abbrev imsPriorityIsFollowed : Rule (PolicyDeed "ims priority is followed") where
  sources := [⟨"29.512", "4.2.6.2.12.3"⟩, ⟨"29.512", "4.2.6.2.19.3"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled imsPriorityIsFollowedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "derives the PCC rules of the IMS priority service with ARP and 5QI from the information of N5 or Rx", told := [("the P-CSCF gave an MPS or MCS session indication with the service priority level", true)], done := true }
  broken := { nfType := "PCF", deed := "replaces ARP and 5QI of the PCC rules of the IMS signalling flow for an inactive IMS priority service", told := [("the P-CSCF released all the sessions of the priority service", true), ("the IMS priority service was deactivated for the PDU session", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def imsPriorityIsFollowed.watch : Watch imsPriorityIsFollowed where read := policyDeeds "ims priority is followed"

/-- What the PCF does, and when. -/
def transportPriorityIsFollowedTable : List CommonDuty := [
  ⟨"sets the ARP of the default QoS flow for MPS for the data transport service", [[(feature "MPSforDTS"), "the AF invokes MPS for the data transport service"]]⟩,
  ⟨"sets the 5QI of the default QoS flow for MPS for the data transport service", [[(feature "MPSforDTS"), "the AF invokes MPS for the data transport service"]]⟩,
  ⟨"sets ARP and 5QI of the default QoS flow back as it decides", [[(feature "MPSforDTS"), "the AF revokes MPS for the data transport service"]]⟩,
  ⟨"provisions the QoS of the default QoS flow as 29.512 4.2.3.6 says", [[(feature "MPSforDTS"), "the AF invokes MPS for the data transport service", "the decisions change what the SMF has"], [(feature "MPSforDTS"), "the AF revokes MPS for the data transport service", "the decisions change what the SMF has"]]⟩,
  ⟨"provisions the trigger SUCC_QOS_UPDATE", [[(feature "MPSforDTS"), "the AF asks for a report of the successful outcome of MPS for the data transport service"]]⟩,
  ⟨"tells the AF that its action on MPS succeeded", [[(feature "MPSforDTS"), "the AF asks for a report of the successful outcome of MPS for the data transport service", "the SMF reported the trigger SUCC_QOS_UPDATE"]]⟩]

/-- With the feature MPSforDTS, when an AF invokes MPS for its data transport service, the PCF sets the ARP and the 5QI of the default QoS flow for it; when the AF revokes it, the PCF sets them as it decides. It then sends the changed QoS with the notification of 4.2.3.6, if there is a change. If the AF wants to know of the success, the PCF provisions the trigger SUCC_QOS_UPDATE, and tells the AF when the SMF reports this trigger. (`transportPriorityIsFollowedTable`) -/
abbrev transportPriorityIsFollowed : Rule (PolicyDeed "transport priority is followed") where
  sources := [⟨"29.512", "4.2.6.2.12.4"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled transportPriorityIsFollowedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "sets the ARP of the default QoS flow for MPS for the data transport service", told := [(feature "MPSforDTS", true), ("the AF invokes MPS for the data transport service", true)], done := true }
  broken := { nfType := "PCF", deed := "tells the AF that its action on MPS succeeded", told := [(feature "MPSforDTS", true), ("the AF asks for a report of the successful outcome of MPS for the data transport service", true), ("the SMF reported the trigger SUCC_QOS_UPDATE", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportPriorityIsFollowed.watch : Watch transportPriorityIsFollowed where read := policyDeeds "transport priority is followed"

/-- What the SMF does, and when. -/
def transportPriorityFailureIsReportedTable : List CommonDuty := [
  ⟨"reports the failure of MPS for the data transport service as 29.512 4.2.4.21 says", [[(feature "MPSforDTS"), "the AF asked for reports of the outcome of MPS for the data transport service", "the invocation or revocation failed"]]⟩]

/-- The SMF reports the failure of the invocation or the revocation of MPS for the data transport service as 4.2.4.21 says, when the AF asked for this. (`transportPriorityFailureIsReportedTable`) -/
abbrev transportPriorityFailureIsReported : Rule (PolicyDeed "transport priority failure is reported") where
  sources := [⟨"29.512", "4.2.6.2.12.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled transportPriorityFailureIsReportedTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "reports the failure of MPS for the data transport service as 29.512 4.2.4.21 says", told := [(feature "MPSforDTS", true), ("the AF asked for reports of the outcome of MPS for the data transport service", true), ("the invocation or revocation failed", true)], done := true }
  broken := { nfType := "SMF", deed := "reports the failure of MPS for the data transport service as 29.512 4.2.4.21 says", told := [(feature "MPSforDTS", true), ("the AF asked for reports of the outcome of MPS for the data transport service", true), ("the invocation or revocation failed", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportPriorityFailureIsReported.watch : Watch transportPriorityFailureIsReported where read := policyDeeds "transport priority failure is reported"

/-! ## Sponsored data -/

/-- What the PCF may do, and when. -/
def dataMayBeSponsoredTable : List CommonDuty := [
  ⟨"provisions sponsored data connectivity for PCC rules", [["the AF gave the sponsor and the application service provider", (notSo "the AF disables or does not enable sponsored data")]]⟩]

/-- Sponsored data connectivity may be used for the flows of PCC rules when the AF gave the sponsor and the application service provider, with usage thresholds or without, and did not say that it is disabled. (`dataMayBeSponsoredTable`) -/
abbrev dataMayBeSponsored : Rule (PolicyDeed "data may be sponsored") where
  sources := [⟨"29.512", "4.2.6.2.13"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled dataMayBeSponsoredTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "provisions sponsored data connectivity for PCC rules", told := [("the AF gave the sponsor and the application service provider", true), ("the AF disables or does not enable sponsored data", false)], done := true }
  broken := { nfType := "PCF", deed := "provisions sponsored data connectivity for PCC rules", told := [("the AF gave the sponsor and the application service provider", true), ("the AF disables or does not enable sponsored data", false)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataMayBeSponsored.watch : Watch dataMayBeSponsored where read := policyDeeds "data may be sponsored"

/-- What the PCF does not do, and when. -/
def sponsoringNeedsTheAfTable : List CommonDuty := [
  ⟨"provisions sponsored data connectivity for PCC rules", [[(notSo "the AF gave the sponsor and the application service provider")], ["the AF disables or does not enable sponsored data"]]⟩]

/-- The PCF does not provision sponsored data connectivity without the sponsor and the application service provider of the AF, or when the AF says that it is disabled or not enabled. (`sponsoringNeedsTheAfTable`) -/
abbrev sponsoringNeedsTheAf : Rule (PolicyDeed "sponsoring needs the af") where
  sources := [⟨"29.512", "4.2.6.2.13"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sponsoringNeedsTheAfTable
  demands x := x.done == false
  respected := { nfType := "PCF", deed := "provisions sponsored data connectivity for PCC rules", told := [("the AF gave the sponsor and the application service provider", false)], done := false }
  broken := { nfType := "PCF", deed := "provisions sponsored data connectivity for PCC rules", told := [("the AF disables or does not enable sponsored data", true)], done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sponsoringNeedsTheAf.watch : Watch sponsoringNeedsTheAf where read := policyDeeds "sponsoring needs the af"

/-- What a value has, and when. -/
def sponsoredDataNamesItsSponsorTable : List PolicyContent := [
  ⟨"ChargingData", ["its PCC rules have sponsored data connectivity", (notSo "the sponsor was supplied before")], [(["sponsorId"], "")]⟩,
  ⟨"ChargingData", ["its PCC rules have sponsored data connectivity", (notSo "the sponsor was supplied before")], [(["appSvcProvId"], "")]⟩,
  ⟨"ChargingData", [(gives "SPON_CON_LEVEL" "reportingLevel"), (notSo "the sponsor was supplied before")], [(["sponsorId"], "")]⟩,
  ⟨"ChargingData", [(gives "SPON_CON_LEVEL" "reportingLevel"), (notSo "the sponsor was supplied before")], [(["appSvcProvId"], "")]⟩]
example : contentsExist sponsoredDataNamesItsSponsorTable = true := by decide +kernel

/-- The charging data of a PCC rule for sponsored data has the sponsor in `sponsorId` and the application service provider in `appSvcProvId`. Both are there when `reportingLevel` is SPON_CON_LEVEL. (`sponsoredDataNamesItsSponsorTable`) -/
abbrev sponsoredDataNamesItsSponsor : Rule (CommonValue "sponsored data names its sponsor") where
  sources := [⟨"29.512", "4.2.6.2.13"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn sponsoredDataNamesItsSponsorTable x).isEmpty
  demands x := hasContents sponsoredDataNamesItsSponsorTable x
  respected := { type := "ChargingData", value := readJson "{\"chgId\":\"c1\",\"sponsorId\":\"x\",\"appSvcProvId\":\"x\"}", told := [("its PCC rules have sponsored data connectivity", true), ("the sponsor was supplied before", false)] }
  broken := { type := "ChargingData", value := readJson "{\"chgId\":\"c1\",\"reportingLevel\":\"SPON_CON_LEVEL\"}", told := [("the sponsor was supplied before", false)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sponsoredDataNamesItsSponsor.watch : Watch sponsoredDataNamesItsSponsor where read := valuesInMessages policyBook "sponsored data names its sponsor"

/-- What the PCF does, and when. -/
def sponsoredUsageIsMonitoredTable : List CommonDuty := [
  ⟨"generates umId from the identity of the sponsor", [["the AF gave usage thresholds for the sponsored data"]]⟩,
  ⟨"asks for usage monitoring of the sponsored data as 29.512 4.2.6.2.5 says", [["the AF gave usage thresholds for the sponsored data"]]⟩,
  ⟨"disables the usage monitoring of the sponsored data as 29.512 4.2.6.2.5 says", [["the AF disables the sponsoring of a service", "usage monitoring of the sponsored data is enabled"]]⟩]

/-- With usage thresholds of the AF, the PCF makes the identity `umId` of the usage monitoring data from the sponsor's identity and asks for usage monitoring as 4.2.6.2.5 says. When the AF disables the sponsoring, it ends this monitoring, if it was on. (`sponsoredUsageIsMonitoredTable`) -/
abbrev sponsoredUsageIsMonitored : Rule (PolicyDeed "sponsored usage is monitored") where
  sources := [⟨"29.512", "4.2.6.2.13"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled sponsoredUsageIsMonitoredTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "generates umId from the identity of the sponsor", told := [("the AF gave usage thresholds for the sponsored data", true)], done := true }
  broken := { nfType := "PCF", deed := "disables the usage monitoring of the sponsored data as 29.512 4.2.6.2.5 says", told := [("the AF disables the sponsoring of a service", true), ("usage monitoring of the sponsored data is enabled", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sponsoredUsageIsMonitored.watch : Watch sponsoredUsageIsMonitored where read := policyDeeds "sponsored usage is monitored"

/-- What a value may have, and when. -/
def endedSponsoringMayChangeTheChargingTable : List PolicyContent := [
  ⟨"ChargingData", ["the AF disables the sponsoring of a service", "the PCF changes the reporting level"], [(["reportingLevel"], "SER_ID_LEVEL"), (["reportingLevel"], "RAT_GR_LEVEL")]⟩,
  ⟨"ChargingData", ["the AF disables the sponsoring of a service", "the PCF changes the charging key"], [(["ratingGroup"], "")]⟩]
example : contentsExist endedSponsoringMayChangeTheChargingTable = true := by decide +kernel

/-- When the AF disables the sponsoring of a service, the PCF may change the charging data of its PCC rules: to the reporting level SER_ID_LEVEL or RAT_GR_LEVEL, and to a new charging key in `ratingGroup`. (`endedSponsoringMayChangeTheChargingTable`) -/
abbrev endedSponsoringMayChangeTheCharging : Rule (CommonValue "ended sponsoring may change the charging") where
  sources := [⟨"29.512", "4.2.6.2.13"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn endedSponsoringMayChangeTheChargingTable x).isEmpty
  demands x := hasContents endedSponsoringMayChangeTheChargingTable x
  respected := { type := "ChargingData", value := readJson "{\"chgId\":\"c1\",\"reportingLevel\":\"SER_ID_LEVEL\"}", told := [("the AF disables the sponsoring of a service", true), ("the PCF changes the reporting level", true)] }
  broken := { type := "ChargingData", value := readJson "{\"chgId\":\"c1\"}", told := [("the AF disables the sponsoring of a service", true), ("the PCF changes the charging key", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endedSponsoringMayChangeTheCharging.watch : Watch endedSponsoringMayChangeTheCharging where read := valuesInMessages policyBook "ended sponsoring may change the charging"

/-- What is not in a value, and when. -/
def endedSponsoringNamesNoSponsorTable : List PolicyContent := [
  ⟨"ChargingData", ["the AF disables the sponsoring of a service", "the PCF changes the reporting level"], [(["sponsorId"], ""), (["appSvcProvId"], "")]⟩]
example : contentsExist endedSponsoringNamesNoSponsorTable = true := by decide +kernel

/-- When the PCF changes the reporting level because the AF disabled the sponsoring, the charging data does not have the sponsor or the application service provider. (`endedSponsoringNamesNoSponsorTable`) -/
abbrev endedSponsoringNamesNoSponsor : Rule (CommonValue "ended sponsoring names no sponsor") where
  sources := [⟨"29.512", "4.2.6.2.13"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := !(contentsIn endedSponsoringNamesNoSponsorTable x).isEmpty
  demands x := lacksContents endedSponsoringNamesNoSponsorTable x
  respected := { type := "ChargingData", value := readJson "{\"chgId\":\"c1\"}", told := [("the AF disables the sponsoring of a service", true), ("the PCF changes the reporting level", true)] }
  broken := { type := "ChargingData", value := readJson "{\"chgId\":\"c1\",\"sponsorId\":\"x\"}", told := [("the AF disables the sponsoring of a service", true), ("the PCF changes the reporting level", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endedSponsoringNamesNoSponsor.watch : Watch endedSponsoringNamesNoSponsor where read := valuesInMessages policyBook "ended sponsoring names no sponsor"

/-! ## Versions of PCC rules -/

/-- What a value has, and when. -/
def rulesHaveTheirVersionTable : List PolicyContent := [
  ⟨"PccRule", [(feature "RuleVersioning"), "operator policies require versions of PCC rules", "it installs a dynamic PCC rule"], [(["contVer"], "")]⟩,
  ⟨"PccRule", [(feature "RuleVersioning"), "a content version was assigned to the PCC rule", "it modifies the PCC rule"], [(["contVer"], "")]⟩]
example : contentsExist rulesHaveTheirVersionTable = true := by decide +kernel

/-- With the feature RuleVersioning, if the operator requires it, every PCC rule that the PCF generates has its content version in `contVer`, and every modification of a rule that has a version brings a new one. (`rulesHaveTheirVersionTable`) -/
abbrev rulesHaveTheirVersion : Rule (CommonValue "rules have their version") where
  sources := [⟨"29.512", "4.2.6.2.14"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn rulesHaveTheirVersionTable x).isEmpty
  demands x := hasContents rulesHaveTheirVersionTable x
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"contVer\":2}", told := [(feature "RuleVersioning", true), ("operator policies require versions of PCC rules", true), ("it installs a dynamic PCC rule", true)] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\"}", told := [(feature "RuleVersioning", true), ("a content version was assigned to the PCC rule", true), ("it modifies the PCC rule", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rulesHaveTheirVersion.watch : Watch rulesHaveTheirVersion where read := valuesInMessages policyBook "rules have their version"

/-- When the PCF modifies a PCC rule that has a content version, the rule in the decision has all its attributes that apply, changed or not, with their values, and a version that the rule never had before, as a version is unique for the life of the rule. This is so too when only data to which the rule refers changes. `applicable attribute of the PCC rule`: the name and the value, as `key` and `value`; `content version used before`. -/
abbrev modifiedVersionIsWholeAndNew : Rule (CommonValue "modified version is whole and new") where
  sources := [⟨"29.512", "4.2.6.2.14"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "PccRule" && holdsIn x [feature "RuleVersioning", "a content version was assigned to the PCC rule", "it modifies the PCC rule"]
  demands x := (x.knows "applicable attribute of the PCC rule").all (addsEntry x.value) && x.value.has "contVer" && !(x.knows "content version used before").contains (x.text "contVer")
  respected := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"contVer\":3,\"appId\":\"video\",\"precedence\":10}", told := [(feature "RuleVersioning", true), ("a content version was assigned to the PCC rule", true), ("it modifies the PCC rule", true)], known := [("applicable attribute of the PCC rule", "{\"map\":\"\",\"key\":\"precedence\",\"value\":10}"), ("content version used before", "2")] }
  broken := { type := "PccRule", value := readJson "{\"pccRuleId\":\"r1\",\"contVer\":2,\"precedence\":10}", told := [(feature "RuleVersioning", true), ("a content version was assigned to the PCC rule", true), ("it modifies the PCC rule", true)], known := [("applicable attribute of the PCC rule", "{\"map\":\"\",\"key\":\"precedence\",\"value\":10}"), ("content version used before", "2")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modifiedVersionIsWholeAndNew.watch : Watch modifiedVersionIsWholeAndNew where read := valuesInMessages policyBook "modified version is whole and new"

/-- With the feature RuleVersioning, when the PCF changes decision data or condition data to which PCC rules with a content version refer, the decision has these PCC rules too, each with a version. `PCC rule with a version that refers to the modified data`: its identity. -/
abbrev rulesComeWithTheirModifiedData : Rule (CommonValue "rules come with their modified data") where
  sources := [⟨"29.512", "4.2.6.2.14"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && holdsIn x [feature "RuleVersioning"] && !(x.knows "PCC rule with a version that refers to the modified data").isEmpty
  demands x := (x.knows "PCC rule with a version that refers to the modified data").all fun r => (entryOf x.value "pccRules" (plainText (readJson r))).any (·.has "contVer")
  respected := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\",\"contVer\":3}},\"qosDecs\":{\"q1\":{\"qosId\":\"q1\",\"maxbrUl\":\"5 Mbps\"}}}", told := [(feature "RuleVersioning", true)], known := [("PCC rule with a version that refers to the modified data", "\"r1\"")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"qosDecs\":{\"q1\":{\"qosId\":\"q1\",\"maxbrUl\":\"5 Mbps\"}}}", told := [(feature "RuleVersioning", true)], known := [("PCC rule with a version that refers to the modified data", "\"r1\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rulesComeWithTheirModifiedData.watch : Watch rulesComeWithTheirModifiedData where read := valuesInMessages policyBook "rules come with their modified data"

/-- With the feature RuleVersioning, a report on PCC rules that were provisioned with a content version has `contVers`, and is for one PCC rule only, whose identity alone is in `pccRuleIds`: several rules have a report each. -/
abbrev reportedVersionsStandAlone : Rule (CommonValue "reported versions stand alone") where
  sources := [⟨"29.512", "4.2.6.2.14"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.type == "RuleReport" && holdsIn x [feature "RuleVersioning", "the PCC rules of the report were provisioned with a content version"]
  demands x := countIn x.value "contVers" != 0 && countIn x.value "pccRuleIds" == 1
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"contVers\":[3],\"ruleStatus\":\"ACTIVE\"}", told := [(feature "RuleVersioning", true), ("the PCC rules of the report were provisioned with a content version", true)] }
  broken := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\",\"r2\"],\"contVers\":[3],\"ruleStatus\":\"ACTIVE\"}", told := [(feature "RuleVersioning", true), ("the PCC rules of the report were provisioned with a content version", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def reportedVersionsStandAlone.watch : Watch reportedVersionsStandAlone where read := valuesInMessages policyBook "reported versions stand alone"

/-- A report may have more than one content version of its PCC rule, as when the SMF enforced several versions in one operation on the QoS flow. -/
abbrev severalVersionsMayBeReported : Rule (CommonValue "several versions may be reported") where
  sources := [⟨"29.512", "4.2.6.2.14"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.type == "RuleReport" && holdsIn x [feature "RuleVersioning", "the PCC rules of the report were provisioned with a content version", "the SMF reports several versions of the PCC rule"]
  demands x := 2 ≤ countIn x.value "contVers"
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"contVers\":[3,4],\"ruleStatus\":\"ACTIVE\"}", told := [(feature "RuleVersioning", true), ("the PCC rules of the report were provisioned with a content version", true), ("the SMF reports several versions of the PCC rule", true)] }
  broken := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"contVers\":[3],\"ruleStatus\":\"ACTIVE\"}", told := [(feature "RuleVersioning", true), ("the PCC rules of the report were provisioned with a content version", true), ("the SMF reports several versions of the PCC rule", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalVersionsMayBeReported.watch : Watch severalVersionsMayBeReported where read := valuesInMessages policyBook "several versions may be reported"

/-- What a value passes on of what its sender knows, and when. -/
def severalVersionsHaveOneFinalStatusTable : List PolicyGift := [
  ⟨"RuleReport", [(feature "RuleVersioning"), "the PCC rules of the report were provisioned with a content version", "the SMF reports several versions of the PCC rule", (has "contVers")], "final status of the PCC rule", [["ruleStatus"]]⟩]
example : giftsExist severalVersionsHaveOneFinalStatusTable = true := by decide +kernel

/-- `ruleStatus` of a report with several versions of a PCC rule is the final status of this rule. (`severalVersionsHaveOneFinalStatusTable`) -/
abbrev severalVersionsHaveOneFinalStatus : Rule (CommonValue "several versions have one final status") where
  sources := [⟨"29.512", "4.2.6.2.14"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := !(giftsIn severalVersionsHaveOneFinalStatusTable x).isEmpty
  demands x := passesOn severalVersionsHaveOneFinalStatusTable x
  respected := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"ACTIVE\",\"contVers\":[3,4]}", told := [(feature "RuleVersioning", true), ("the PCC rules of the report were provisioned with a content version", true), ("the SMF reports several versions of the PCC rule", true)], known := [("final status of the PCC rule", "\"ACTIVE\"")] }
  broken := { type := "RuleReport", value := readJson "{\"pccRuleIds\":[\"r1\"],\"ruleStatus\":\"INACTIVE\",\"contVers\":[3,4]}", told := [(feature "RuleVersioning", true), ("the PCC rules of the report were provisioned with a content version", true), ("the SMF reports several versions of the PCC rule", true)], known := [("final status of the PCC rule", "\"ACTIVE\"")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def severalVersionsHaveOneFinalStatus.watch : Watch severalVersionsHaveOneFinalStatus where read := valuesInMessages policyBook "several versions have one final status"

/-! ## Background data transfer -/

/-- What the PCF does, and when. -/
def transferPolicyIsFetchedTable : List CommonDuty := [
  ⟨"retrieves the transfer policy from the UDR as 29.519 says", [["the PCF received the reference of a background data transfer from the AF"], [(feature "EnhancedBackgroundDataTransfer"), "the PCF received the reference of a background data transfer in the subscription from the UDR"]]⟩,
  ⟨"uses the transfer policy for its policy decisions", [["the PCF received the reference of a background data transfer from the AF"], [(feature "EnhancedBackgroundDataTransfer"), "the PCF received the reference of a background data transfer in the subscription from the UDR"]]⟩]

/-- With the reference of a background data transfer, from the AF or, with the feature EnhancedBackgroundDataTransfer, from the subscription in the UDR, the PCF takes the transfer policy from the UDR as 29.519 says and uses it for its policy decisions. (`transferPolicyIsFetchedTable`) -/
abbrev transferPolicyIsFetched : Rule (PolicyDeed "transfer policy is fetched") where
  sources := [⟨"29.512", "4.2.6.2.15"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled transferPolicyIsFetchedTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "retrieves the transfer policy from the UDR as 29.519 says", told := [("the PCF received the reference of a background data transfer from the AF", true)], done := true }
  broken := { nfType := "PCF", deed := "uses the transfer policy for its policy decisions", told := [(feature "EnhancedBackgroundDataTransfer", true), ("the PCF received the reference of a background data transfer in the subscription from the UDR", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferPolicyIsFetched.watch : Watch transferPolicyIsFetched where read := policyDeeds "transfer policy is fetched"

/-- What the PCF may do, and when. -/
def transferPolicyMayEndTheSessionTable : List CommonDuty := [
  ⟨"rejects the request to create the policy association", [[(feature "EnhancedBackgroundDataTransfer"), "the validation condition of the background data transfer policy is not met"], [(feature "BDTPolicyRenegotiation"), "the background data transfer policy is not valid"]]⟩,
  ⟨"asks for the end of the PDU session as 29.512 4.2.3.3 says", [[(feature "EnhancedBackgroundDataTransfer"), "the validation condition of the background data transfer policy is not met", "the PDU session is established"]]⟩,
  ⟨"defers its policy decisions until the result of the new negotiation", [[(feature "BDTPolicyRenegotiation"), "the background data transfer policy is not valid"]]⟩,
  ⟨"makes its policy decisions by the result of the new negotiation", [[(feature "BDTPolicyRenegotiation"), "the PCF deferred its policy decisions"]]⟩,
  ⟨"ends the policy association by the result of the new negotiation", [[(feature "BDTPolicyRenegotiation"), "the PCF deferred its policy decisions"]]⟩]

/-- With the feature EnhancedBackgroundDataTransfer, when the time window or the place of the transfer policy does not fit, the PCF may refuse the policy association during the establishment of the session, and may ask for the end of the session afterwards, as 4.2.3.3 says. With BDTPolicyRenegotiation, when the transfer policy is INVALID, it may refuse the association, or wait with its decisions until it knows the result of the new negotiation; by this result it may then decide or end the association. (`transferPolicyMayEndTheSessionTable`) -/
abbrev transferPolicyMayEndTheSession : Rule (PolicyDeed "transfer policy may end the session") where
  sources := [⟨"29.512", "4.2.6.2.15"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled transferPolicyMayEndTheSessionTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "rejects the request to create the policy association", told := [(feature "EnhancedBackgroundDataTransfer", true), ("the validation condition of the background data transfer policy is not met", true)], done := true }
  broken := { nfType := "PCF", deed := "ends the policy association by the result of the new negotiation", told := [(feature "BDTPolicyRenegotiation", true), ("the PCF deferred its policy decisions", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferPolicyMayEndTheSession.watch : Watch transferPolicyMayEndTheSession where read := policyDeeds "transfer policy may end the session"

/-- A PCF that refuses the creation of a policy association because of the background data transfer policy answers 403 with `cause` VALIDATION_CONDITION_NOT_MET when a validation condition is not met, with the feature EnhancedBackgroundDataTransfer, or INVALID_BDT_POLICY when the policy is not valid, with BDTPolicyRenegotiation. -/
abbrev transferRefusalsNameTheirCause : Rule (PolicySent "transfer refusals name their cause") where
  sources := [⟨"29.512", "4.2.6.2.15"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.answersTo [.create] && x.byPcf && failsOnlyFor x ["VALIDATION_CONDITION_NOT_MET", "INVALID_BDT_POLICY"]
  demands x := refusesAsItShould x
  respected := { sent := policyAnswer .create 403 "{\"cause\":\"VALIDATION_CONDITION_NOT_MET\"}", told := [("the validation condition of the background data transfer policy is not met", true), (feature "EnhancedBackgroundDataTransfer", true)] }
  broken := { sent := policyAnswer .create 403 "{\"cause\":\"POLICY_CONTEXT_DENIED\"}", told := [("the background data transfer policy is not valid", true), (feature "BDTPolicyRenegotiation", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferRefusalsNameTheirCause.watch : Watch transferRefusalsNameTheirCause where read := policyMessages "transfer refusals name their cause"

/-- What a value has, and when. -/
def transferEndNamesItsCauseTable : List PolicyContent := [
  ⟨"TerminationNotification", [(feature "EnhancedBackgroundDataTransfer"), "the validation condition of the background data transfer policy is not met"], [(["cause"], "VALIDATION_CONDITION_NOT_MET")]⟩]
example : contentsExist transferEndNamesItsCauseTable = true := by decide +kernel

/-- When the PCF asks for the end of a session because the validation conditions of the transfer policy are no longer met, the TerminationNotification has `cause` VALIDATION_CONDITION_NOT_MET. (`transferEndNamesItsCauseTable`) -/
abbrev transferEndNamesItsCause : Rule (CommonValue "transfer end names its cause") where
  sources := [⟨"29.512", "4.2.6.2.15"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := !(contentsIn transferEndNamesItsCauseTable x).isEmpty
  demands x := hasContents transferEndNamesItsCauseTable x
  respected := { type := "TerminationNotification", value := readJson "{\"resourceUri\":\"https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7\",\"cause\":\"VALIDATION_CONDITION_NOT_MET\"}", told := [(feature "EnhancedBackgroundDataTransfer", true), ("the validation condition of the background data transfer policy is not met", true)] }
  broken := { type := "TerminationNotification", value := readJson "{\"resourceUri\":\"https://pcf1.example.com/npcf-smpolicycontrol/v1/sm-policies/p7\"}", told := [(feature "EnhancedBackgroundDataTransfer", true), ("the validation condition of the background data transfer policy is not met", true)] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transferEndNamesItsCause.watch : Watch transferEndNamesItsCause where read := valuesInMessages policyBook "transfer end names its cause"

/-- What the SMF does, and when. -/
def refusedTransferStopsTheSessionTable : List CommonDuty := [
  ⟨"rejects the setup of the PDU session", [[(feature "EnhancedBackgroundDataTransfer"), "the PCF answered with VALIDATION_CONDITION_NOT_MET"]]⟩]

/-- When the PCF refused the policy association with VALIDATION_CONDITION_NOT_MET, the SMF rejects the setup of the PDU session. (`refusedTransferStopsTheSessionTable`) -/
abbrev refusedTransferStopsTheSession : Rule (PolicyDeed "refused transfer stops the session") where
  sources := [⟨"29.512", "4.2.6.2.15"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.isNf ["SMF"] && x.isCalled refusedTransferStopsTheSessionTable
  demands x := x.done
  respected := { nfType := "SMF", deed := "rejects the setup of the PDU session", told := [(feature "EnhancedBackgroundDataTransfer", true), ("the PCF answered with VALIDATION_CONDITION_NOT_MET", true)], done := true }
  broken := { nfType := "SMF", deed := "rejects the setup of the PDU session", told := [(feature "EnhancedBackgroundDataTransfer", true), ("the PCF answered with VALIDATION_CONDITION_NOT_MET", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusedTransferStopsTheSession.watch : Watch refusedTransferStopsTheSession where read := policyDeeds "refused transfer stops the session"

/-! ## The number of packet filters -/

/-- How many packet filters of the PCC rules of a decision, of IP or of Ethernet, are to be signalled to the UE. -/
def signalledFilters (j : Json) : Nat := ((valuesThrough ["pccRules", "*", "flowInfos"] j).filter fun f => (f.has "flowDescription" || f.has "ethFlowDescription") && textIn f "packetFilterUsage" == "true").length

/-- When the SMF gave `numOfPackFilter` at the establishment of the PDU session, the packet filters of all its dynamic PCC rules in `flowDescription` or `ethFlowDescription` with `packetFilterUsage` true are not more than this number. `numOfPackFilter`: what the SMF gave; `signalled packet filters of the other PCC rules`: how many the rules that are not in the decision have. -/
abbrev packetFiltersAreNotTooMany : Rule (CommonValue "packet filters are not too many") where
  sources := [⟨"29.512", "4.2.6.2.16"⟩]
  strength := .must
  actors := ["PCF"]
  applies x := x.type == "SmPolicyDecision" && signalledFilters x.value != 0 && !(x.knows "numOfPackFilter").isEmpty
  demands x := (x.knows "numOfPackFilter").all fun n => (numberOf n).all fun most => signalledFilters x.value + ((x.knows "signalled packet filters of the other PCC rules").filterMap numberOf).sum ≤ most
  respected := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from 192.0.2.1 to assigned\",\"packetFilterUsage\":true},{\"flowDescription\":\"permit out ip from 192.0.2.2 to assigned\",\"packetFilterUsage\":true}]}}}", told := [], known := [("numOfPackFilter", "3"), ("signalled packet filters of the other PCC rules", "1")] }
  broken := { type := "SmPolicyDecision", value := readJson "{\"pccRules\":{\"r1\":{\"pccRuleId\":\"r1\",\"flowInfos\":[{\"flowDescription\":\"permit out ip from 192.0.2.1 to assigned\",\"packetFilterUsage\":true},{\"flowDescription\":\"permit out ip from 192.0.2.2 to assigned\",\"packetFilterUsage\":true},{\"flowDescription\":\"permit out ip from 192.0.2.3 to assigned\",\"packetFilterUsage\":true}]}}}", told := [], known := [("numOfPackFilter", "3"), ("signalled packet filters of the other PCC rules", "1")] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def packetFiltersAreNotTooMany.watch : Watch packetFiltersAreNotTooMany where read := valuesInMessages policyBook "packet filters are not too many"

/-- What the PCF may do, and when. -/
def filterShortageMayUsePrecedenceTable : List CommonDuty := [
  ⟨"sets precedences for the allocation of packet filters as 29.512 B.3.2.0, B.3.3.0 and B.3.4.0 say", [["the packet filters of the traffic flow template may run short", "interworking with N26 is supported", (feature "PackFiltAllocPrecedence")]]⟩]

/-- When the packet filters of the traffic flow template of the PDU session may run short, N26 interworking is supported and the feature PackFiltAllocPrecedence is in use, the PCF may act as B.3.2.0, B.3.3.0 and B.3.4.0 say. (`filterShortageMayUsePrecedenceTable`) -/
abbrev filterShortageMayUsePrecedence : Rule (PolicyDeed "filter shortage may use precedence") where
  sources := [⟨"29.512", "4.2.6.2.16"⟩]
  strength := .may
  actors := ["PCF"]
  applies x := x.isNf ["PCF"] && x.isCalled filterShortageMayUsePrecedenceTable
  demands x := x.done
  respected := { nfType := "PCF", deed := "sets precedences for the allocation of packet filters as 29.512 B.3.2.0, B.3.3.0 and B.3.4.0 say", told := [("the packet filters of the traffic flow template may run short", true), ("interworking with N26 is supported", true), (feature "PackFiltAllocPrecedence", true)], done := true }
  broken := { nfType := "PCF", deed := "sets precedences for the allocation of packet filters as 29.512 B.3.2.0, B.3.3.0 and B.3.4.0 say", told := [("the packet filters of the traffic flow template may run short", true), ("interworking with N26 is supported", true), (feature "PackFiltAllocPrecedence", true)], done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def filterShortageMayUsePrecedence.watch : Watch filterShortageMayUsePrecedence where read := policyDeeds "filter shortage may use precedence"

end FiveG.SmPolicy
