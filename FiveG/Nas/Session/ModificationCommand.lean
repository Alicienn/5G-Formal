import FiveG.Nas.Session.Vocabulary

/-! The start of the network-requested PDU session modification: what the PDU SESSION MODIFICATION COMMAND carries, and when (24.501 6.3.2.2). -/
namespace FiveG.Nas

def sendsModificationCommandCases : List StepCase :=
  [([], [], [sendsSmMessage modificationCommandName, starts t3591])]

/-- The SMF sends the PDU SESSION MODIFICATION COMMAND that it builds and starts T3591. -/
abbrev sendsModificationCommand : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase sendsModificationCommandCases
  demands x := x.done = true
  respected := { facts := [], deed := sendsSmMessage modificationCommandName, done := true }
  broken := { facts := [], deed := sendsSmMessage modificationCommandName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsModificationCommand.watch : Watch sendsModificationCommand where read := fun es => onlyAbout (sendsModificationCommandCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def givesChangedQosCases : List StepCase :=
  [([rulesModified], [], [commandHas authorizedRulesIe "the authorized QoS rules of the PDU session"]),
   ([rulesToSync], [], [commandHas authorizedRulesIe "the authorized QoS rules of the PDU session"]),
   ([descriptionsModified], [], [commandHas authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session"]),
   ([descriptionsToSync], [], [commandHas authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session"])]

/-- Authorized QoS rules that changed, or are marked to be synchronised with the UE, go in the command; so do authorized QoS flow descriptions in the same case. -/
abbrev givesChangedQos : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesChangedQosCases
  demands x := x.done = true
  respected := { facts := [(rulesModified, true)], deed := commandHas authorizedRulesIe "the authorized QoS rules of the PDU session", done := true }
  broken := { facts := [(rulesModified, true)], deed := commandHas authorizedRulesIe "the authorized QoS rules of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesChangedQos.watch : Watch givesChangedQos where read := fun es => onlyAbout (givesChangedQosCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def filtersWithinUeMaximumCases : List StepCase :=
  [([], [], [smDeed "packet filters of the authorized QoS rules no more than the UE supports for the PDU session"])]

/-- The authorized QoS rules of the PDU session use no more packet filters than the UE supports for it. -/
abbrev filtersWithinUeMaximum : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase filtersWithinUeMaximumCases
  demands x := x.done = true
  respected := { facts := [], deed := smDeed "packet filters of the authorized QoS rules no more than the UE supports for the PDU session", done := true }
  broken := { facts := [], deed := smDeed "packet filters of the authorized QoS rules no more than the UE supports for the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def filtersWithinUeMaximum.watch : Watch filtersWithinUeMaximum where read := fun es => onlyAbout (filtersWithinUeMaximumCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def mayBindToDedicatedFlowCases : List StepCase :=
  [([segregationAsked, dedicatedFlowPossible], [], [bindsSegregated "a dedicated QoS flow"])]

/-- Service data flows that the UE wants segregated may go to a dedicated QoS flow, where this is possible. -/
abbrev mayBindToDedicatedFlow : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayBindToDedicatedFlowCases
  demands x := x.done = true
  respected := { facts := [(segregationAsked, true), (dedicatedFlowPossible, true)], deed := bindsSegregated "a dedicated QoS flow", done := true }
  broken := { facts := [(segregationAsked, true), (dedicatedFlowPossible, true)], deed := bindsSegregated "a dedicated QoS flow", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayBindToDedicatedFlow.watch : Watch mayBindToDedicatedFlow where read := fun es => onlyAbout (mayBindToDedicatedFlowCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def mayBindToExistingFlowCases : List StepCase :=
  [([segregationAsked], [dedicatedFlowPossible], [bindsSegregated "an existing QoS flow"])]

/-- Where it is not, they may go to a QoS flow that exists. -/
abbrev mayBindToExistingFlow : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayBindToExistingFlowCases
  demands x := x.done = true
  respected := { facts := [(segregationAsked, true), (dedicatedFlowPossible, false)], deed := bindsSegregated "an existing QoS flow", done := true }
  broken := { facts := [(segregationAsked, true), (dedicatedFlowPossible, false)], deed := bindsSegregated "an existing QoS flow", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayBindToExistingFlow.watch : Watch mayBindToExistingFlow where read := fun es => onlyAbout (mayBindToExistingFlowCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def existingFlowOnlyIfNoDedicatedCases : List StepCase :=
  [([segregationAsked, dedicatedFlowPossible], [], [bindsSegregated "an existing QoS flow"])]

/-- The existing QoS flow is the choice only where a dedicated one is not possible. -/
abbrev existingFlowOnlyIfNoDedicated : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase existingFlowOnlyIfNoDedicatedCases
  demands x := x.done = false
  respected := { facts := [(segregationAsked, true), (dedicatedFlowPossible, true)], deed := bindsSegregated "an existing QoS flow", done := false }
  broken := { facts := [(segregationAsked, true), (dedicatedFlowPossible, true)], deed := bindsSegregated "an existing QoS flow", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def existingFlowOnlyIfNoDedicated.watch : Watch existingFlowOnlyIfNoDedicated where read := fun es => onlyAbout (existingFlowOnlyIfNoDedicatedCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def oneFlowForSegregationCases : List StepCase :=
  [([segregationAsked], [], [smDeed "at most one dedicated QoS flow for traffic segregation"]),
   ([segregationOfSeveral], [], [smDeed "all the segregated service data flows bound to a single QoS flow"])]

/-- Traffic segregation uses one dedicated QoS flow only; service data flows of different QoS handling to segregate all go to a single QoS flow. -/
abbrev oneFlowForSegregation : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase oneFlowForSegregationCases
  demands x := x.done = true
  respected := { facts := [(segregationAsked, true)], deed := smDeed "at most one dedicated QoS flow for traffic segregation", done := true }
  broken := { facts := [(segregationAsked, true)], deed := smDeed "at most one dedicated QoS flow for traffic segregation", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def oneFlowForSegregation.watch : Watch oneFlowForSegregation where read := fun es => onlyAbout (oneFlowForSegregationCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def ruleForSegregatedFlowsCases : List StepCase :=
  [([allowsSegregation], [], [smDeed "new authorized QoS rule for the segregated service data flows", smDeed "their packet filters deleted from the other authorized QoS rules"])]

/-- Allowing segregation of service data flows of a QoS rule, the SMF makes a new authorized QoS rule for them and removes their packet filters from the other authorized QoS rules. -/
abbrev ruleForSegregatedFlows : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase ruleForSegregatedFlowsCases
  demands x := x.done = true
  respected := { facts := [(allowsSegregation, true)], deed := smDeed "new authorized QoS rule for the segregated service data flows", done := true }
  broken := { facts := [(allowsSegregation, true)], deed := smDeed "new authorized QoS rule for the segregated service data flows", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ruleForSegregatedFlows.watch : Watch ruleForSegregatedFlows where read := fun es => onlyAbout (ruleForSegregatedFlowsCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def describesNewFlowCases : List StepCase :=
  [([newRuleForNewFlow, gbrFlow], [], [commandHas authorizedDescriptionsIe "the description of the new QoS flow"]),
   ([newRuleForNewFlow, qfiNot5qi], [], [commandHas authorizedDescriptionsIe "the description of the new QoS flow"]),
   ([newRuleForNewFlow, mappableToEps], [], [commandHas authorizedDescriptionsIe "the description of the new QoS flow"]),
   ([newRuleForNewFlow, forRelaying], [], [commandHas authorizedDescriptionsIe "the description of the new QoS flow"])]

/-- With a new authorized QoS rule for a new QoS flow, the description of this flow goes in the Authorized QoS flow descriptions IE when the flow is a GBR one, when its QFI is not its 5QI, when it can be mapped to an EPS bearer, or when it is for a PDU session used for relaying. In other cases the SMF chooses. -/
abbrev describesNewFlow : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase describesNewFlowCases
  demands x := x.done = true
  respected := { facts := [(newRuleForNewFlow, true), (gbrFlow, true)], deed := commandHas authorizedDescriptionsIe "the description of the new QoS flow", done := true }
  broken := { facts := [(newRuleForNewFlow, true), (gbrFlow, true)], deed := commandHas authorizedDescriptionsIe "the description of the new QoS flow", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def describesNewFlow.watch : Watch describesNewFlow where read := fun es => onlyAbout (describesNewFlowCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def givesChangedParametersCases : List StepCase :=
  [([ambrModified], [], [commandHas "Session-AMBR" "the session-AMBR of the PDU session"]),
   ([interworks, mappedModified], [], [commandHas "Mapped EPS bearer contexts" "the mapped EPS bearer contexts of the PDU session"]),
   ([associationChanged], [], [commandHas "EPS bearer identity parameter of the Authorized QoS flow descriptions" "the new EPS bearer identity of the QoS flow"])]

/-- A changed session-AMBR goes in the Session-AMBR IE; for a PDU session with interworking with EPS, changed mapped EPS bearer contexts in the Mapped EPS bearer contexts IE; a changed association of a QoS flow with a mapped EPS bearer context, as the new EPS bearer identity of the flow in its description. -/
abbrev givesChangedParameters : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesChangedParametersCases
  demands x := x.done = true
  respected := { facts := [(ambrModified, true)], deed := commandHas "Session-AMBR" "the session-AMBR of the PDU session", done := true }
  broken := { facts := [(ambrModified, true)], deed := commandHas "Session-AMBR" "the session-AMBR of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesChangedParameters.watch : Watch givesChangedParameters where read := fun es => onlyAbout (givesChangedParametersCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def learnsCapabilityOfRequestCases : List StepCase :=
  [([triggeredByUe, capabilityIs "RQoS" "supported"], [], [setsSm "reflective QoS of the UE for the PDU session" "supported"]),
   ([triggeredByUe, capabilityIs "RQoS" "not supported"], [], [setsSm "reflective QoS of the UE for the PDU session" "not supported"]),
   ([triggeredByUe, capabilityIs "MH6-PDU" "supported"], [], [setsSm "multiple IPv6 prefixes of the PDU session" "supported"]),
   ([triggeredByUe, capabilityIs "MH6-PDU" "not supported"], [], [setsSm "multiple IPv6 prefixes of the PDU session" "not supported"])]

/-- A 5GSM capability IE in the PDU SESSION MODIFICATION REQUEST that the command answers tells the SMF whether the UE supports reflective QoS, and whether the PDU session may use several IPv6 prefixes, as its RQoS and MH6-PDU bits say. -/
abbrev learnsCapabilityOfRequest : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase learnsCapabilityOfRequestCases
  demands x := x.done = true
  respected := { facts := [(triggeredByUe, true), (capabilityIs "RQoS" "supported", true)], deed := setsSm "reflective QoS of the UE for the PDU session" "supported", done := true }
  broken := { facts := [(triggeredByUe, true), (capabilityIs "RQoS" "supported", true)], deed := setsSm "reflective QoS of the UE for the PDU session" "supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def learnsCapabilityOfRequest.watch : Watch learnsCapabilityOfRequest where read := fun es => onlyAbout (learnsCapabilityOfRequestCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def mayGiveRqTimerCases : List StepCase :=
  [([rqosConsidered], [], [commandHas "RQ timer" "an RQ timer value"])]

/-- Where the SMF holds reflective QoS supported for the QoS flows of the PDU session, it may put an RQ timer value in the command. -/
abbrev mayGiveRqTimer : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveRqTimerCases
  demands x := x.done = true
  respected := { facts := [(rqosConsidered, true)], deed := commandHas "RQ timer" "an RQ timer value", done := true }
  broken := { facts := [(rqosConsidered, true)], deed := commandHas "RQ timer" "an RQ timer value", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveRqTimer.watch : Watch mayGiveRqTimer where read := fun es => onlyAbout (mayGiveRqTimerCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def noRqTimerWithoutRqosCases : List StepCase :=
  [([], [rqosConsidered], [commandHas "RQ timer" "an RQ timer value"])]

/-- Otherwise it puts none. -/
abbrev noRqTimerWithoutRqos : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noRqTimerWithoutRqosCases
  demands x := x.done = false
  respected := { facts := [(rqosConsidered, false)], deed := commandHas "RQ timer" "an RQ timer value", done := false }
  broken := { facts := [(rqosConsidered, false)], deed := commandHas "RQ timer" "an RQ timer value", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRqTimerWithoutRqos.watch : Watch noRqTimerWithoutRqos where read := fun es => onlyAbout (noRqTimerWithoutRqosCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def givesPortContainerCases : List StepCase :=
  [([portInfoToDeliver, tpmicSet], [], [commandHas "Port management information container" ""])]

/-- A port management information container to deliver to a UE that supports their transfer goes in the command. -/
abbrev givesPortContainer : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesPortContainerCases
  demands x := x.done = true
  respected := { facts := [(portInfoToDeliver, true), (tpmicSet, true)], deed := commandHas "Port management information container" "", done := true }
  broken := { facts := [(portInfoToDeliver, true), (tpmicSet, true)], deed := commandHas "Port management information container" "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesPortContainer.watch : Watch givesPortContainer where read := fun es => onlyAbout (givesPortContainerCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def firstModificationAfterS1Cases : List StepCase :=
  [([firstAfterS1, ipOrEthernet, filterNumberInRequest], [], [setsSm "maximum number of packet filters of the UE for the PDU session" "the number in the request"]),
   ([firstAfterS1], [filterNumberInRequest], [considers16Filters]),
   ([firstAfterS1], [ipOrEthernet], [considers16Filters]),
   ([firstAfterS1], [], [setsSm "maximum data rates of the UE for user-plane integrity protection" "valid for the lifetime of the PDU session"]),
   ([firstAfterS1, alwaysOnNeeded], [], [commandHas alwaysOnIe "Always-on PDU session required"]),
   ([firstAfterS1, alwaysOnAsked], [alwaysOnNeeded], [commandHas alwaysOnIe "Always-on PDU session not allowed"]),
   ([firstAfterS1, indicatedEdc, edcAllowed], [], [commandHas epcoIe "EDC usage allowed indicator"]),
   ([firstAfterS1, indicatedEdc, edcRequired], [], [commandHas epcoIe "EDC usage required indicator"])]

/-- Answering the first UE-requested modification of a PDN connection made in S1 mode, after its change to N1 mode: for an IP or Ethernet PDU session, the maximum number of packet filters in the request is the one of the UE, and without it the SMF takes 16; the maximum data rates of the UE for user-plane integrity protection hold for the lifetime of the PDU session; the command says always-on required if the SMF wants it, not allowed if the UE asked for it and the SMF does not want it; to a UE that supports EDC, it says EDC allowed or EDC required as the network does. -/
abbrev firstModificationAfterS1 : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase firstModificationAfterS1Cases
  demands x := x.done = true
  respected := { facts := [(firstAfterS1, true), (ipOrEthernet, true), (filterNumberInRequest, true)], deed := setsSm "maximum number of packet filters of the UE for the PDU session" "the number in the request", done := true }
  broken := { facts := [(firstAfterS1, true), (ipOrEthernet, true), (filterNumberInRequest, true)], deed := setsSm "maximum number of packet filters of the UE for the PDU session" "the number in the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def firstModificationAfterS1.watch : Watch firstModificationAfterS1 where read := fun es => onlyAbout (firstModificationAfterS1Cases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def noAlwaysOnUnaskedCases : List StepCase :=
  [([firstAfterS1], [alwaysOnNeeded, alwaysOnAsked, urllcFlowCreated], [commandHas alwaysOnIe "Always-on PDU session not allowed", commandHas alwaysOnIe "Always-on PDU session required"])]

/-- When the SMF does not want it always-on and the UE did not ask, the command has no always-on indication. -/
abbrev noAlwaysOnUnasked : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noAlwaysOnUnaskedCases
  demands x := x.done = false
  respected := { facts := [(firstAfterS1, true), (alwaysOnNeeded, false), (alwaysOnAsked, false), (urllcFlowCreated, false)], deed := commandHas alwaysOnIe "Always-on PDU session not allowed", done := false }
  broken := { facts := [(firstAfterS1, true), (alwaysOnNeeded, false), (alwaysOnAsked, false), (urllcFlowCreated, false)], deed := commandHas alwaysOnIe "Always-on PDU session not allowed", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAlwaysOnUnasked.watch : Watch noAlwaysOnUnasked where read := fun es => onlyAbout (noAlwaysOnUnaskedCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def alwaysOnForUrllcCases : List StepCase :=
  [([urllcFlowCreated], [alwaysOnRequiredGiven], [commandHas alwaysOnIe "Always-on PDU session required"])]

/-- Creating a QoS flow for URLLC in a PDU session not yet said to be always-on required, the SMF says so in the command. -/
abbrev alwaysOnForUrllc : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase alwaysOnForUrllcCases
  demands x := x.done = true
  respected := { facts := [(urllcFlowCreated, true), (alwaysOnRequiredGiven, false)], deed := commandHas alwaysOnIe "Always-on PDU session required", done := true }
  broken := { facts := [(urllcFlowCreated, true), (alwaysOnRequiredGiven, false)], deed := commandHas alwaysOnIe "Always-on PDU session required", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alwaysOnForUrllc.watch : Watch alwaysOnForUrllc where read := fun es => onlyAbout (alwaysOnForUrllcCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def mayGiveProtocolDescriptionCases : List StepCase :=
  [([firstAfterS1, single3gppIp, singleAccessIp], [], [commandHas "Protocol description" ""]),
   ([singleAccessIp, descriptionByPolicy], [], [commandHas "Protocol description" ""])]

/-- The SMF may give the protocol description of the PDU session: for a PDN connection after the change to N1 mode, at the first UE-requested modification of a single access PDU session over 3GPP access with an IP type; for UL PDU set based handling, in a single access PDU session of IP type, by operator policy. -/
abbrev mayGiveProtocolDescription : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveProtocolDescriptionCases
  demands x := x.done = true
  respected := { facts := [(firstAfterS1, true), (single3gppIp, true), (singleAccessIp, true)], deed := commandHas "Protocol description" "", done := true }
  broken := { facts := [(firstAfterS1, true), (single3gppIp, true), (singleAccessIp, true)], deed := commandHas "Protocol description" "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveProtocolDescription.watch : Watch mayGiveProtocolDescription where read := fun es => onlyAbout (mayGiveProtocolDescriptionCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def noProtocolDescriptionOtherwiseCases : List StepCase :=
  [([], [singleAccessIp], [commandHas "Protocol description" ""])]

/-- Not for another PDU session. -/
abbrev noProtocolDescriptionOtherwise : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noProtocolDescriptionOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(singleAccessIp, false)], deed := commandHas "Protocol description" "", done := false }
  broken := { facts := [(singleAccessIp, false)], deed := commandHas "Protocol description" "", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noProtocolDescriptionOtherwise.watch : Watch noProtocolDescriptionOtherwise where read := fun es => onlyAbout (noProtocolDescriptionOtherwiseCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def answersMbsJoinCases : List StepCase :=
  [([triggeredByUe, joinAsked, joinAllowed], [], [commandHas mbsContainerIe "TMGI of each multicast MBS session allowed, with the MBS decision MBS join is accepted"]),
   ([triggeredByUe, joinAsked, joinAllowed, mbsSecured], [], [commandHas mbsContainerIe "MBS security container for each session protected"]),
   ([triggeredByUe, joinAsked, joinAllowed, noMulticastFlows], [], [commandHas authorizedDescriptionsIe "separate QoS flows dedicated for multicast"]),
   ([triggeredByUe, joinAsked, joinAllowed, wantsMulticastFlows], [], [commandHas authorizedDescriptionsIe "separate QoS flows dedicated for multicast"]),
   ([triggeredByUe, joinAsked, joinRefused], [], [commandHas mbsContainerIe "TMGI of each multicast MBS session refused, with the MBS decision MBS join is rejected and the rejection cause"]),
   ([triggeredByUe, joinAsked, sourceSpecific], [], [commandHas mbsContainerIe "Source and Destination IP address information with the TMGI"])]

/-- To a request to join multicast MBS sessions, the command gives each session allowed by its TMGI, join accepted, with its MBS security container if it is protected by the control plane security procedure, and QoS flow descriptions of separate QoS flows for multicast when there are none or the SMF wants new ones; each session refused by its TMGI, join rejected, with the reason; and for a session asked by source specific IP multicast address, the source and destination addresses beside the TMGI. -/
abbrev answersMbsJoin : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase answersMbsJoinCases
  demands x := x.done = true
  respected := { facts := [(triggeredByUe, true), (joinAsked, true), (joinAllowed, true)], deed := commandHas mbsContainerIe "TMGI of each multicast MBS session allowed, with the MBS decision MBS join is accepted", done := true }
  broken := { facts := [(triggeredByUe, true), (joinAsked, true), (joinAllowed, true)], deed := commandHas mbsContainerIe "TMGI of each multicast MBS session allowed, with the MBS decision MBS join is accepted", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersMbsJoin.watch : Watch answersMbsJoin where read := fun es => onlyAbout (answersMbsJoinCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def mayGiveMbsDetailsCases : List StepCase :=
  [([triggeredByUe, joinAsked, joinAllowed], [], [commandHas mbsContainerIe "MBS start time"]),
   ([triggeredByUe, joinAsked, refusedNotStarted], [], [commandHas mbsContainerIe "MBS back-off timer value"]),
   ([triggeredByUe, joinAsked], [], [commandHas mbsContainerIe "MBS service area of each multicast MBS session, by MBS TAI list, NR CGI list or both"])]

/-- It may add the start time of a session allowed, an MBS back-off timer value for a session refused because it has not started or will not start soon, and the MBS service area of each session for the local MBS service. -/
abbrev mayGiveMbsDetails : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveMbsDetailsCases
  demands x := x.done = true
  respected := { facts := [(triggeredByUe, true), (joinAsked, true), (joinAllowed, true)], deed := commandHas mbsContainerIe "MBS start time", done := true }
  broken := { facts := [(triggeredByUe, true), (joinAsked, true), (joinAllowed, true)], deed := commandHas mbsContainerIe "MBS start time", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveMbsDetails.watch : Watch mayGiveMbsDetails where read := fun es => onlyAbout (mayGiveMbsDetailsCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def noMbsBackOffOtherwiseCases : List StepCase :=
  [([triggeredByUe, joinAsked, joinRefused], [refusedNotStarted], [commandHas mbsContainerIe "MBS back-off timer value"])]

/-- No MBS back-off timer value for a refusal of another reason. -/
abbrev noMbsBackOffOtherwise : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noMbsBackOffOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(triggeredByUe, true), (joinAsked, true), (joinRefused, true), (refusedNotStarted, false)], deed := commandHas mbsContainerIe "MBS back-off timer value", done := false }
  broken := { facts := [(triggeredByUe, true), (joinAsked, true), (joinRefused, true), (refusedNotStarted, false)], deed := commandHas mbsContainerIe "MBS back-off timer value", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMbsBackOffOtherwise.watch : Watch noMbsBackOffOtherwise where read := fun es => onlyAbout (noMbsBackOffOtherwiseCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def tellsMbsRemovalCases : List StepCase :=
  [([removesFromMbs], [], [commandHas mbsContainerIe "ID of each multicast MBS session left, with the MBS decision Remove UE from multicast MBS session and the reason as rejection cause"]),
   ([triggeredByUe, leaveAsked], [], [commandHas mbsContainerIe "ID of each multicast MBS session left, with the MBS decision Remove UE from multicast MBS session and the reason as rejection cause"]),
   ([removesFromMbs, mbsReleased], [], [commandHas mbsContainerIe "rejection cause multicast MBS session is released"])]

/-- Removing the UE from multicast MBS sessions, of its own or at the request of the UE to leave, the SMF lists each one with the decision to remove the UE and the reason as rejection cause; for a session released, this reason. -/
abbrev tellsMbsRemoval : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase tellsMbsRemovalCases
  demands x := x.done = true
  respected := { facts := [(removesFromMbs, true)], deed := commandHas mbsContainerIe "ID of each multicast MBS session left, with the MBS decision Remove UE from multicast MBS session and the reason as rejection cause", done := true }
  broken := { facts := [(removesFromMbs, true)], deed := commandHas mbsContainerIe "ID of each multicast MBS session left, with the MBS decision Remove UE from multicast MBS session and the reason as rejection cause", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsMbsRemoval.watch : Watch tellsMbsRemoval where read := fun es => onlyAbout (tellsMbsRemovalCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def mayUpdateAtRemovalCases : List StepCase :=
  [([removesFromMbs], [], [commandHas mbsContainerIe "updated MBS service area", commandHas authorizedDescriptionsIe "deletion of the QoS flows for multicast"]),
   ([triggeredByUe, leaveAsked], [], [commandHas mbsContainerIe "updated MBS service area", commandHas authorizedDescriptionsIe "deletion of the QoS flows for multicast"])]

/-- It may add the updated MBS service area of each, and delete the QoS flows for multicast in the Authorized QoS flow descriptions IE. -/
abbrev mayUpdateAtRemoval : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayUpdateAtRemovalCases
  demands x := x.done = true
  respected := { facts := [(removesFromMbs, true)], deed := commandHas mbsContainerIe "updated MBS service area", done := true }
  broken := { facts := [(removesFromMbs, true)], deed := commandHas mbsContainerIe "updated MBS service area", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUpdateAtRemoval.watch : Watch mayUpdateAtRemoval where read := fun es => onlyAbout (mayUpdateAtRemovalCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def updatesMbsSessionCases : List StepCase :=
  [([updatesMbsSecurity], [], [commandHas mbsContainerIe "multicast MBS session ID and MBS security container, with the MBS decision MBS security information update"]),
   ([updatesMbsArea], [], [commandHas mbsContainerIe "multicast MBS session ID and updated MBS service area, with the MBS decision MBS service area update"])]

/-- New MBS security information, or a new MBS service area, of a multicast MBS session joined goes in the command with the session ID and the matching MBS decision. -/
abbrev updatesMbsSession : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase updatesMbsSessionCases
  demands x := x.done = true
  respected := { facts := [(updatesMbsSecurity, true)], deed := commandHas mbsContainerIe "multicast MBS session ID and MBS security container, with the MBS decision MBS security information update", done := true }
  broken := { facts := [(updatesMbsSecurity, true)], deed := commandHas mbsContainerIe "multicast MBS session ID and MBS security container, with the MBS decision MBS security information update", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesMbsSession.watch : Watch updatesMbsSession where read := fun es => onlyAbout (updatesMbsSessionCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def givesAtsssUpdateCases : List StepCase :=
  [([updatesAtsss], [], [commandHas "ATSSS container" "the updates of ATSSS parameters of 24.193 5.2.4"])]

/-- Updates of ATSSS parameters go in the ATSSS container IE. -/
abbrev givesAtsssUpdate : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesAtsssUpdateCases
  demands x := x.done = true
  respected := { facts := [(updatesAtsss, true)], deed := commandHas "ATSSS container" "the updates of ATSSS parameters of 24.193 5.2.4", done := true }
  broken := { facts := [(updatesAtsss, true)], deed := commandHas "ATSSS container" "the updates of ATSSS parameters of 24.193 5.2.4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesAtsssUpdate.watch : Watch givesAtsssUpdate where read := fun es => onlyAbout (givesAtsssUpdateCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def asksSsc3ReactivationCases : List StepCase :=
  [([sscMode 3, relocatesSsc3], [], [commandHas smCauseIe "#39"]),
   ([sscMode 3, reestablishesOnAlternative], [], [commandHas smCauseIe "#39", commandHas alternativeIe ""]),
   ([sscMode 3, reestablishesOnReplaced], [], [commandHas smCauseIe "#39", commandHas alternativeIe "the replaced S-NSSAI"])]

/-- For an SSC mode 3 PDU session, the command has cause #39 when the SMF relocates the anchor with multiple PDU sessions; with an Alternative S-NSSAI IE when the session is to be made again on the alternative S-NSSAI; with the replaced S-NSSAI in this IE when it is to be made again on the replaced S-NSSAI. -/
abbrev asksSsc3Reactivation : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase asksSsc3ReactivationCases
  demands x := x.done = true
  respected := { facts := [(sscMode 3, true), (relocatesSsc3, true)], deed := commandHas smCauseIe "#39", done := true }
  broken := { facts := [(sscMode 3, true), (relocatesSsc3, true)], deed := commandHas smCauseIe "#39", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksSsc3Reactivation.watch : Watch asksSsc3Reactivation where read := fun es => onlyAbout (asksSsc3ReactivationCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def mayGiveAddressLifetimeCases : List StepCase :=
  [([sscMode 3, relocatesSsc3], [], [commandHas epcoIe "PDU session address lifetime"])]

/-- Relocating the anchor so, the SMF may give the PDU session address lifetime in the Extended protocol configuration options IE. -/
abbrev mayGiveAddressLifetime : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveAddressLifetimeCases
  demands x := x.done = true
  respected := { facts := [(sscMode 3, true), (relocatesSsc3, true)], deed := commandHas epcoIe "PDU session address lifetime", done := true }
  broken := { facts := [(sscMode 3, true), (relocatesSsc3, true)], deed := commandHas epcoIe "PDU session address lifetime", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveAddressLifetime.watch : Watch mayGiveAddressLifetime where read := fun es => onlyAbout (mayGiveAddressLifetimeCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def noAddressLifetimeOtherwiseCases : List StepCase :=
  [([], [relocatesSsc3], [commandHas epcoIe "PDU session address lifetime"])]

/-- Not otherwise. -/
abbrev noAddressLifetimeOtherwise : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noAddressLifetimeOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(relocatesSsc3, false)], deed := commandHas epcoIe "PDU session address lifetime", done := false }
  broken := { facts := [(relocatesSsc3, false)], deed := commandHas epcoIe "PDU session address lifetime", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAddressLifetimeOtherwise.watch : Watch noAddressLifetimeOtherwise where read := fun es => onlyAbout (noAddressLifetimeOtherwiseCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def mayRenegotiateCompressionCases : List StepCase :=
  [([cpCiotSession, ipCompressionAsked, smfIpCompression], [], [commandHas "IP header compression configuration" ""]),
   ([cpCiotSession, ethernetCompressionAsked, smfEthernetCompression], [], [commandHas "Ethernet header compression configuration" ""])]

/-- For a PDU session with control plane CIoT 5GS optimization whose UE gave an IP, or Ethernet, header compression configuration, an SMF supporting this compression for control plane CIoT may give a new configuration in the command. -/
abbrev mayRenegotiateCompression : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayRenegotiateCompressionCases
  demands x := x.done = true
  respected := { facts := [(cpCiotSession, true), (ipCompressionAsked, true), (smfIpCompression, true)], deed := commandHas "IP header compression configuration" "", done := true }
  broken := { facts := [(cpCiotSession, true), (ipCompressionAsked, true), (smfIpCompression, true)], deed := commandHas "IP header compression configuration" "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRenegotiateCompression.watch : Watch mayRenegotiateCompression where read := fun es => onlyAbout (mayRenegotiateCompressionCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def noCompressionRenegotiationOtherwiseCases : List StepCase :=
  [([], [cpCiotSession], [commandHas "IP header compression configuration" ""]),
   ([], [ipCompressionAsked], [commandHas "IP header compression configuration" ""]),
   ([], [smfIpCompression], [commandHas "IP header compression configuration" ""]),
   ([], [cpCiotSession], [commandHas "Ethernet header compression configuration" ""]),
   ([], [ethernetCompressionAsked], [commandHas "Ethernet header compression configuration" ""]),
   ([], [smfEthernetCompression], [commandHas "Ethernet header compression configuration" ""])]

/-- Without one of these three, it gives none. -/
abbrev noCompressionRenegotiationOtherwise : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noCompressionRenegotiationOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(cpCiotSession, false)], deed := commandHas "IP header compression configuration" "", done := false }
  broken := { facts := [(cpCiotSession, false)], deed := commandHas "IP header compression configuration" "", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCompressionRenegotiationOtherwise.watch : Watch noCompressionRenegotiationOtherwise where read := fun es => onlyAbout (noCompressionRenegotiationOtherwiseCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def givesC2ResultCases : List StepCase :=
  [([withC2Authorization], [], [commandHas slaaContainer "service-level-AA response with C2AR C2 authorization was successful"]),
   ([withC2Authorization, uasPayload], [], [commandHas slaaContainer "service-level-AA payload of the UAS-NF"]),
   ([withC2Authorization, uasPayloadType], [], [commandHas slaaContainer "service-level-AA payload type of the UAS-NF"]),
   ([withC2Authorization, caaUavId], [], [commandHas slaaContainer "service-level device ID set to the CAA-level UAV ID"])]

/-- A modification with a C2 authorization carries a Service-level-AA container: a response saying the C2 authorization succeeded, and what the UAS-NF gave of payload, payload type and CAA-level UAV ID. -/
abbrev givesC2Result : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesC2ResultCases
  demands x := x.done = true
  respected := { facts := [(withC2Authorization, true)], deed := commandHas slaaContainer "service-level-AA response with C2AR C2 authorization was successful", done := true }
  broken := { facts := [(withC2Authorization, true)], deed := commandHas slaaContainer "service-level-AA response with C2AR C2 authorization was successful", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesC2Result.watch : Watch givesC2Result where read := fun es => onlyAbout (givesC2ResultCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def givesUuaaResultCases : List StepCase :=
  [([uuaaReauthenticated], [], [commandHas slaaContainer "service-level-AA response with SLAR successful"]),
   ([uuaaReauthenticated, caaUavId], [], [commandHas slaaContainer "service-level device ID set to the CAA-level UAV ID"]),
   ([uuaaReauthenticated, uasPayload], [], [commandHas slaaContainer "service-level-AA payload of the UAS-NF"]),
   ([uuaaReauthenticated, uasPayloadType], [], [commandHas slaaContainer "service-level-AA payload type of the UAS-NF"])]

/-- After a successful re-authentication by UUAA-SM for UAS services, the command carries a Service-level-AA container: a response saying it succeeded, and what the UAS-NF gave of CAA-level UAV ID, payload and payload type. -/
abbrev givesUuaaResult : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesUuaaResultCases
  demands x := x.done = true
  respected := { facts := [(uuaaReauthenticated, true)], deed := commandHas slaaContainer "service-level-AA response with SLAR successful", done := true }
  broken := { facts := [(uuaaReauthenticated, true)], deed := commandHas slaaContainer "service-level-AA response with SLAR successful", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesUuaaResult.watch : Watch givesUuaaResult where read := fun es => onlyAbout (givesUuaaResultCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def ecsContentCases : List StepCase :=
  [([givesEcsInCommand], [], [commandHas epcoIe "an ECS IPv4 or IPv6 address or FQDN, and an ECSP identifier with it"])]

/-- ECS configuration information in the command has at least one ECS address or FQDN and at least one ECSP identifier; spatial validity conditions, authentication methods and supported PLMNs are optional. -/
abbrev ecsContent : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase ecsContentCases
  demands x := x.done = true
  respected := { facts := [(givesEcsInCommand, true)], deed := commandHas epcoIe "an ECS IPv4 or IPv6 address or FQDN, and an ECSP identifier with it", done := true }
  broken := { facts := [(givesEcsInCommand, true)], deed := commandHas epcoIe "an ECS IPv4 or IPv6 address or FQDN, and an ECSP identifier with it", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ecsContent.watch : Watch ecsContent where read := fun es => onlyAbout (ecsContentCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def givesDnsServersCases : List StepCase :=
  [([needsDns, dnsAsked], [], [commandHas epcoIe "DNS server IPv4 or IPv6 addresses"])]

/-- DNS server addresses for a UE that asked for them in its establishment or modification request go in the Extended protocol configuration options IE. -/
abbrev givesDnsServers : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesDnsServersCases
  demands x := x.done = true
  respected := { facts := [(needsDns, true), (dnsAsked, true)], deed := commandHas epcoIe "DNS server IPv4 or IPv6 addresses", done := true }
  broken := { facts := [(needsDns, true), (dnsAsked, true)], deed := commandHas epcoIe "DNS server IPv4 or IPv6 addresses", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesDnsServers.watch : Watch givesDnsServers where read := fun es => onlyAbout (givesDnsServersCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def givesRediscoveryCases : List StepCase :=
  [([triggersRediscovery, indicatedRediscovery], [], [commandHas epcoIe "EAS rediscovery indication"])]

/-- Triggering EAS rediscovery for a UE that indicated support of it, the command carries EAS rediscovery indications, without impact or with impacted EAS address ranges or FQDN. -/
abbrev givesRediscovery : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesRediscoveryCases
  demands x := x.done = true
  respected := { facts := [(triggersRediscovery, true), (indicatedRediscovery, true)], deed := commandHas epcoIe "EAS rediscovery indication", done := true }
  broken := { facts := [(triggersRediscovery, true), (indicatedRediscovery, true)], deed := commandHas epcoIe "EAS rediscovery indication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesRediscovery.watch : Watch givesRediscovery where read := fun es => onlyAbout (givesRediscoveryCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def rediscoveryImpactSupportedCases : List StepCase :=
  [([triggersRediscovery], [impactIpv4Supported], [commandHas epcoIe "EAS rediscovery indication with impacted EAS IPv4 address range"]),
   ([triggersRediscovery], [impactIpv6Supported], [commandHas epcoIe "EAS rediscovery indication with impacted EAS IPv6 address range"]),
   ([triggersRediscovery], [impactFqdnSupported], [commandHas epcoIe "EAS rediscovery indication with impacted EAS FQDN"])]

/-- An indication with an impacted EAS IPv4 range, IPv6 range or FQDN is only for a UE that supports this kind. -/
abbrev rediscoveryImpactSupported : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase rediscoveryImpactSupportedCases
  demands x := x.done = false
  respected := { facts := [(triggersRediscovery, true), (impactIpv4Supported, false)], deed := commandHas epcoIe "EAS rediscovery indication with impacted EAS IPv4 address range", done := false }
  broken := { facts := [(triggersRediscovery, true), (impactIpv4Supported, false)], deed := commandHas epcoIe "EAS rediscovery indication with impacted EAS IPv4 address range", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rediscoveryImpactSupported.watch : Watch rediscoveryImpactSupported where read := fun es => onlyAbout (rediscoveryImpactSupportedCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def restoresPcscfCases : List StepCase :=
  [([pcscfGiven, pcscfRestoration], [], [commandHas epcoIe "P-CSCF addresses as 23.380 5.8.2.2 says"])]

/-- A modification for P-CSCF restoration of a PDU session that got P-CSCF addresses at its establishment carries P-CSCF addresses. -/
abbrev restoresPcscf : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase restoresPcscfCases
  demands x := x.done = true
  respected := { facts := [(pcscfGiven, true), (pcscfRestoration, true)], deed := commandHas epcoIe "P-CSCF addresses as 23.380 5.8.2.2 says", done := true }
  broken := { facts := [(pcscfGiven, true), (pcscfRestoration, true)], deed := commandHas epcoIe "P-CSCF addresses as 23.380 5.8.2.2 says", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restoresPcscf.watch : Watch restoresPcscf where read := fun es => onlyAbout (restoresPcscfCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def retainsOnAlternativeSliceCases : List StepCase :=
  [([retainedOnAlternative], [], [commandHas alternativeIe ""]),
   ([retainedOnReplaced], [], [commandHas alternativeIe "the replaced S-NSSAI"])]

/-- Keeping a PDU session whose S-NSSAI is replaced, the SMF gives the Alternative S-NSSAI IE; keeping one when the replaced S-NSSAI is available again, it gives this replaced S-NSSAI there. -/
abbrev retainsOnAlternativeSlice : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase retainsOnAlternativeSliceCases
  demands x := x.done = true
  respected := { facts := [(retainedOnAlternative, true)], deed := commandHas alternativeIe "", done := true }
  broken := { facts := [(retainedOnAlternative, true)], deed := commandHas alternativeIe "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def retainsOnAlternativeSlice.watch : Watch retainsOnAlternativeSlice where read := fun es => onlyAbout (retainsOnAlternativeSliceCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def givesN3qaiIeCases : List StepCase :=
  [([givesN3qai], [], [commandHas "N3QAI" ""])]

/-- The N3QAI that the SMF gives with the authorized QoS flow descriptions goes in the N3QAI IE. -/
abbrev givesN3qaiIe : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesN3qaiIeCases
  demands x := x.done = true
  respected := { facts := [(givesN3qai, true)], deed := commandHas "N3QAI" "", done := true }
  broken := { facts := [(givesN3qai, true)], deed := commandHas "N3QAI" "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesN3qaiIe.watch : Watch givesN3qaiIe where read := fun es => onlyAbout (givesN3qaiIeCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def maySignalSrtpCases : List StepCase :=
  [([indicatedSrtp], [], [commandHas authorizedRulesIe "(S)RTP multiplexed media packet filter component"])]

/-- For a UE that indicated support of (S)RTP multiplexed media identification in its establishment or modification request, packet filters of the QoS rules may have the (S)RTP multiplexed media component. -/
abbrev maySignalSrtp : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase maySignalSrtpCases
  demands x := x.done = true
  respected := { facts := [(indicatedSrtp, true)], deed := commandHas authorizedRulesIe "(S)RTP multiplexed media packet filter component", done := true }
  broken := { facts := [(indicatedSrtp, true)], deed := commandHas authorizedRulesIe "(S)RTP multiplexed media packet filter component", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maySignalSrtp.watch : Watch maySignalSrtp where read := fun es => onlyAbout (maySignalSrtpCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def noSrtpOtherwiseCases : List StepCase :=
  [([], [indicatedSrtp], [commandHas authorizedRulesIe "(S)RTP multiplexed media packet filter component"])]

/-- Not for another UE. -/
abbrev noSrtpOtherwise : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noSrtpOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(indicatedSrtp, false)], deed := commandHas authorizedRulesIe "(S)RTP multiplexed media packet filter component", done := false }
  broken := { facts := [(indicatedSrtp, false)], deed := commandHas authorizedRulesIe "(S)RTP multiplexed media packet filter component", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSrtpOtherwise.watch : Watch noSrtpOtherwise where read := fun es => onlyAbout (noSrtpOtherwiseCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def mayGiveL4sCases : List StepCase :=
  [([singleAccessIp, overWireline, l4sByPolicy], [], [commandHas "ECN marking for L4S indication" ""])]

/-- For a single access PDU session of IP type over wireline access, with ECN marking for L4S of the 5G-RG set by operator policy as 23.316 4.17.2 says, the SMF may give the ECN marking for L4S indication. -/
abbrev mayGiveL4s : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveL4sCases
  demands x := x.done = true
  respected := { facts := [(singleAccessIp, true), (overWireline, true), (l4sByPolicy, true)], deed := commandHas "ECN marking for L4S indication" "", done := true }
  broken := { facts := [(singleAccessIp, true), (overWireline, true), (l4sByPolicy, true)], deed := commandHas "ECN marking for L4S indication" "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveL4s.watch : Watch mayGiveL4s where read := fun es => onlyAbout (mayGiveL4sCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

def noL4sOtherwiseCases : List StepCase :=
  [([], [singleAccessIp], [commandHas "ECN marking for L4S indication" ""]),
   ([], [overWireline], [commandHas "ECN marking for L4S indication" ""]),
   ([], [l4sByPolicy], [commandHas "ECN marking for L4S indication" ""])]

/-- Without these three, it gives none. -/
abbrev noL4sOtherwise : Rule (Step buildsModificationCommand) where
  sources := [⟨"24.501", "6.3.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noL4sOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(singleAccessIp, false)], deed := commandHas "ECN marking for L4S indication" "", done := false }
  broken := { facts := [(singleAccessIp, false)], deed := commandHas "ECN marking for L4S indication" "", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noL4sOtherwise.watch : Watch noL4sOtherwise where read := fun es => onlyAbout (noL4sOtherwiseCases.flatMap (·.2.2)) (networkSteps buildsModificationCommand .whole es)

end FiveG.Nas
