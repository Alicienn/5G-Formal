import FiveG.Nas.Session.Vocabulary

/-! The UE that receives a PDU SESSION MODIFICATION COMMAND, the stop of its back-off timers at any network-requested 5GSM procedure, and the end of the modification at the SMF (24.501 6.3.2.3). -/
namespace FiveG.Nas

def stopsBackOffOnCommandCases : List StepCase :=
  [([smMessageIs authCommandName, runsForSession t3396], [releasingIt, sessionState stateInactive, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs authCommandName, runsForSession t3584], [releasingIt, sessionState stateInactive, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3584]),
   ([smMessageIs authCommandName, runsForSession t3585], [releasingIt, sessionState stateInactive, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585]),
   ([smMessageIs slaCommandName, runsForSession t3396], [releasingIt, sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName], [stops t3396]),
   ([smMessageIs slaCommandName, runsForSession t3584], [releasingIt, sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName], [stops t3584]),
   ([smMessageIs slaCommandName, runsForSession t3585], [releasingIt, sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs releaseCommandName, smMessageIs remoteResponseName], [stops t3585]),
   ([smMessageIs modificationCommandName, runsForSession t3396, dnnProvided], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs modificationCommandName, runsForSession t3396], [dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs modificationCommandName, runsForSession t3584], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3584]),
   ([smMessageIs modificationCommandName, runsForSession t3585, sliceProvided], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585]),
   ([smMessageIs modificationCommandName, runsForSession t3585], [sliceProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585]),
   ([smMessageIs releaseCommandName, runsForSession t3396, dnnProvided], [backOffInMessage, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs releaseCommandName, runsForSession t3396], [backOffInMessage, dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs releaseCommandName, runsForSession t3584, dnnProvided], [backOffInMessage, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3584]),
   ([smMessageIs releaseCommandName, runsForSession t3584], [backOffInMessage, dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3584]),
   ([smMessageIs releaseCommandName, runsForSession t3585, sliceProvided], [backOffInMessage, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585]),
   ([smMessageIs releaseCommandName, runsForSession t3585], [backOffInMessage, sliceProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585]),
   ([smMessageIs releaseCommandName, smCauseIs 39, runsForSession t3396, dnnProvided], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs releaseCommandName, smCauseIs 39, runsForSession t3396], [dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs releaseCommandName, smCauseIs 39, runsForSession t3584, dnnProvided], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3584]),
   ([smMessageIs releaseCommandName, smCauseIs 39, runsForSession t3584], [dnnProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3584]),
   ([smMessageIs releaseCommandName, smCauseIs 39, runsForSession t3585, sliceProvided], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585]),
   ([smMessageIs releaseCommandName, smCauseIs 39, runsForSession t3585], [sliceProvided, emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585])]

/-- A network-requested 5GSM message stops each of T3396, T3584 and T3585 that runs for what the UE gave at the establishment of the PDU session, in any of their reaches, two of them if both run: a PDU SESSION AUTHENTICATION COMMAND or a SERVICE-LEVEL AUTHENTICATION COMMAND, unless the UE ignores it or answers it with a 5GSM STATUS; a PDU SESSION MODIFICATION COMMAND, and a PDU SESSION RELEASE COMMAND without back-off timer or with cause #39. For an emergency PDU session, given no DNN or no S-NSSAI, the timers of no DNN or no S-NSSAI are left out: T3396 and T3585, and at a release T3584 of no DNN. -/
abbrev stopsBackOffOnCommand : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.1.2.1"⟩, ⟨"24.501", "6.3.1A.2"⟩, ⟨"24.501", "6.3.2.3"⟩, ⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase stopsBackOffOnCommandCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs authCommandName, true), (runsForSession t3396, true), (releasingIt, false), (sessionState stateInactive, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := stops t3396, done := true }
  broken := { facts := [(smMessageIs authCommandName, true), (runsForSession t3396, true), (releasingIt, false), (sessionState stateInactive, false), (smMessageIs authResultName, false), (smMessageIs modificationCommandName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := stops t3396, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsBackOffOnCommand.watch : Watch stopsBackOffOnCommand where read := fun es => onlyAbout (stopsBackOffOnCommandCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def keepsEmergencyTimersCases : List StepCase :=
  [([smMessageIs modificationCommandName, runsForSession t3396, emergencySession], [dnnProvided, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs modificationCommandName, runsForSession t3585, emergencySession], [sliceProvided, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585]),
   ([smMessageIs releaseCommandName, runsForSession t3396, emergencySession], [backOffInMessage, dnnProvided, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs releaseCommandName, runsForSession t3584, emergencySession], [backOffInMessage, dnnProvided, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3584]),
   ([smMessageIs releaseCommandName, runsForSession t3585, emergencySession], [backOffInMessage, sliceProvided, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585]),
   ([smMessageIs releaseCommandName, smCauseIs 39, runsForSession t3396, emergencySession], [dnnProvided, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3396]),
   ([smMessageIs releaseCommandName, smCauseIs 39, runsForSession t3584, emergencySession], [dnnProvided, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3584]),
   ([smMessageIs releaseCommandName, smCauseIs 39, runsForSession t3585, emergencySession], [sliceProvided, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3585])]

/-- For an emergency PDU session, a PDU SESSION MODIFICATION COMMAND stops neither the T3396 of no DNN nor the T3585 of no S-NSSAI; such a PDU SESSION RELEASE COMMAND stops neither these nor a T3584 of no DNN. -/
abbrev keepsEmergencyTimers : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩, ⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsEmergencyTimersCases
  demands x := x.done = false
  respected := { facts := [(smMessageIs modificationCommandName, true), (runsForSession t3396, true), (emergencySession, true), (dnnProvided, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := stops t3396, done := false }
  broken := { facts := [(smMessageIs modificationCommandName, true), (runsForSession t3396, true), (emergencySession, true), (dnnProvided, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := stops t3396, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsEmergencyTimers.watch : Watch keepsEmergencyTimers where read := fun es => onlyAbout (keepsEmergencyTimersCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def processesCommandInOrderCases : List StepCase :=
  [([smMessageIs modificationCommandName, withIe authorizedRulesIe], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [processesInOrder]),
   ([smMessageIs modificationCommandName, withIe authorizedDescriptionsIe], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [processesInOrder]),
   ([smMessageIs modificationCommandName, withIe "Mapped EPS bearer contexts"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [processesMappedInOrder])]

/-- The UE takes the QoS rules, the QoS flow descriptions and the mapped EPS bearer contexts of the command one after the other, from the first. -/
abbrev processesCommandInOrder : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩, ⟨"24.501", "6.3.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase processesCommandInOrderCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (withIe authorizedRulesIe, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := processesInOrder, done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (withIe authorizedRulesIe, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := processesInOrder, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def processesCommandInOrder.watch : Watch processesCommandInOrder where read := fun es => onlyAbout (processesCommandInOrderCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def dropsWhatGoesWithDeletedRulesCases : List StepCase :=
  [([smMessageIs modificationCommandName, ieValue "Rule operation code" "Delete existing QoS rule"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [deletes "protocol descriptions of the QoS rules deleted"]),
   ([smMessageIs modificationCommandName, ieValue "Rule operation code" "Delete existing QoS rule", is5gRg], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [deletes "ECN marking for L4S indications of the QoS rules deleted"])]

/-- A QoS rule deleted by the command loses its protocol description; at a 5G-RG, its ECN marking for L4S indication too. -/
abbrev dropsWhatGoesWithDeletedRules : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsWhatGoesWithDeletedRulesCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (ieValue "Rule operation code" "Delete existing QoS rule", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := deletes "protocol descriptions of the QoS rules deleted", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (ieValue "Rule operation code" "Delete existing QoS rule", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := deletes "protocol descriptions of the QoS rules deleted", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsWhatGoesWithDeletedRules.watch : Watch dropsWhatGoesWithDeletedRules where read := fun es => onlyAbout (dropsWhatGoesWithDeletedRulesCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def keepsAssociationWithoutEbiCases : List StepCase :=
  [([smMessageIs modificationCommandName, flowAssociated, withIe authorizedDescriptionsIe], [newEbiForFlow, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "association of the QoS flow with its mapped EPS bearer context unchanged"])]

/-- A QoS flow description received without EPS bearer identity, for a flow associated with a mapped EPS bearer context, leaves this association as it was. -/
abbrev keepsAssociationWithoutEbi : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsAssociationWithoutEbiCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (flowAssociated, true), (withIe authorizedDescriptionsIe, true), (newEbiForFlow, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "association of the QoS flow with its mapped EPS bearer context unchanged", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (flowAssociated, true), (withIe authorizedDescriptionsIe, true), (newEbiForFlow, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "association of the QoS flow with its mapped EPS bearer context unchanged", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsAssociationWithoutEbi.watch : Watch keepsAssociationWithoutEbi where read := fun es => onlyAbout (keepsAssociationWithoutEbiCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def replacesStoredQosCases : List StepCase :=
  [([smMessageIs modificationCommandName], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "stored authorized QoS rules, QoS flow descriptions and session-AMBR replaced by those received"])]

/-- Authorized QoS rules, QoS flow descriptions and session-AMBR received replace those stored for the PDU session. -/
abbrev replacesStoredQos : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase replacesStoredQosCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "stored authorized QoS rules, QoS flow descriptions and session-AMBR replaced by those received", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "stored authorized QoS rules, QoS flow descriptions and session-AMBR replaced by those received", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def replacesStoredQos.watch : Watch replacesStoredQos where read := fun es => onlyAbout (replacesStoredQosCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def checksMappedContextsCases : List StepCase :=
  [([smMessageIs modificationCommandName, detects mappedSemantic 1, bearerOfThisSession], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, smDeed "old EPS bearer context deleted once the create request is processed"]),
   ([smMessageIs modificationCommandName, detects mappedSemantic 2], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, smDeed "mapped EPS bearer context considered deleted once the delete request is processed"]),
   ([smMessageIs modificationCommandName, detects mappedSemantic 1], [bearerOfThisSession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksMappedDeletion 85]),
   ([smMessageIs modificationCommandName, detects mappedSemantic 3], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksMappedDeletion 85]),
   ([smMessageIs modificationCommandName, detects mappedSemantic 4], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksMappedDeletion 85])]

/-- Errors in a mapped EPS bearer operation: creating with an identity that a mapped EPS bearer context of the same PDU session already has, or deleting one that does not exist, is no error, the request goes on, and the old context is deleted, or the context counts as deleted; creating with an identity of another PDU session, modifying one that does not exist, or a result with wrong or missing mandatory parameters, makes the UE ask after the PDU SESSION MODIFICATION COMPLETE to delete the context with #85. Such errors do not make the UE drop the QoS rules and QoS flow descriptions of the command. -/
abbrev checksMappedContexts : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase checksMappedContextsCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (detects mappedSemantic 1, true), (bearerOfThisSession, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := goesOn, done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (detects mappedSemantic 1, true), (bearerOfThisSession, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := goesOn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksMappedContexts.watch : Watch checksMappedContexts where read := fun es => onlyAbout (checksMappedContextsCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def checksTftOperationsCases : List StepCase :=
  [([smMessageIs modificationCommandName, detects tftSemantic 4], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksMappedDeletion 41]),
   ([smMessageIs modificationCommandName, detects tftSemantic 1], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, smDeed "old TFT deleted once the new one is created"]),
   ([smMessageIs modificationCommandName, detects tftSemantic 2, tftOperationIs "Delete existing TFT"], [laterTftError, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, smDeed "TFT considered deleted"]),
   ([smMessageIs modificationCommandName, detects tftSemantic 2, tftOperationIs "Delete packet filters from existing TFT"], [laterTftError, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, smDeed "TFT considered deleted"]),
   ([smMessageIs modificationCommandName, detects tftSemantic 2, tftOperationIs "Add packet filters to existing TFT"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, smDeed "request processed as an activation request"]),
   ([smMessageIs modificationCommandName, detects tftSemantic 2, tftOperationIs "Replace packet filters in existing TFT"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, smDeed "request processed as an activation request"]),
   ([smMessageIs modificationCommandName, detects tftSemantic 3], [ofDefaultBearer, laterTftError, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, asksMappedDeletion 41]),
   ([smMessageIs modificationCommandName, detects tftSemantic 3, ofDefaultBearer], [laterTftError, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, smDeed "existing TFT deleted: match-all packet filter for the default EPS bearer context"])]

/-- Semantic errors in a TFT operation of a mapped EPS bearer context: deleting the TFT of a dedicated EPS bearer context makes the UE ask after the PDU SESSION MODIFICATION COMPLETE to delete the context with #41. The others are no error: creating a TFT that exists replaces the old one; deleting from no TFT counts as deleted, adding or replacing in none is an activation; emptying the TFT of a dedicated bearer is processed, then the UE asks to delete the context with #41, and of the default bearer leaves it with a match-all filter. Where later checks find no error. -/
abbrev checksTftOperations : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase checksTftOperationsCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (detects tftSemantic 4, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := asksMappedDeletion 41, done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (detects tftSemantic 4, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := asksMappedDeletion 41, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksTftOperations.watch : Watch checksTftOperations where read := fun es => onlyAbout (checksTftOperationsCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def checksTftSyntaxCases : List StepCase :=
  [([smMessageIs modificationCommandName, detects tftSyntactic 3], [laterTftError, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, smDeed "packet filters received included in the existing TFT"]),
   ([smMessageIs modificationCommandName, detects tftSyntactic 4], [laterTftError, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, filterDeleted]),
   ([smMessageIs modificationCommandName, detects tftSyntactic 1], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksMappedDeletion 42]),
   ([smMessageIs modificationCommandName, detects tftSyntactic 2], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksMappedDeletion 42]),
   ([smMessageIs modificationCommandName, detects tftSyntactic 6], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksMappedDeletion 42])]

/-- Syntactical errors in a TFT operation: replacing, or deleting, a packet filter that the TFT does not have is no error, the filters received join the TFT, or the filter counts as deleted, where later checks find nothing; an empty filter list where one is needed, a list where none may be, or another coding error, makes the UE ask after the PDU SESSION MODIFICATION COMPLETE to delete the context with #42. -/
abbrev checksTftSyntax : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase checksTftSyntaxCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (detects tftSyntactic 3, true), (laterTftError, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := goesOn, done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (detects tftSyntactic 3, true), (laterTftError, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := goesOn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksTftSyntax.watch : Watch checksTftSyntax where read := fun es => onlyAbout (checksTftSyntaxCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def checksTftFiltersCases : List StepCase :=
  [([smMessageIs modificationCommandName, detects tftFilterSemantic 1], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksMappedDeletion 44]),
   ([smMessageIs modificationCommandName, detects tftFilterSemantic 2], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksMappedDeletion 44]),
   ([smMessageIs modificationCommandName, detects tftFilterSyntactic 1, idsTwiceInRequest], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksMappedDeletion 45]),
   ([smMessageIs modificationCommandName, detects tftFilterSyntactic 1], [idsTwiceInRequest, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, deletesOldFilters]),
   ([smMessageIs modificationCommandName, detects tftFilterSyntactic 2], [ofDefaultBearer, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [goesOn, smDeed "old packet filters of the same precedence deleted once the request is processed"]),
   ([smMessageIs modificationCommandName, detects tftFilterSyntactic 2, ofDefaultBearer], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksMappedDeletion 45]),
   ([smMessageIs modificationCommandName, detects tftFilterSyntactic 3], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [asksMappedDeletion 45])]

/-- Errors in the packet filters of a TFT: a filter that no packet can match, or a dedicated bearer left without uplink filter, makes the UE ask after the PDU SESSION MODIFICATION COMPLETE to delete the context with #44; two filters of one identifier in the request itself, two of one precedence where an old one is of the default bearer, or another coding error, with #45. One identifier shared with old filters, or one precedence with old filters of a dedicated bearer, is no error: the old filters go once the request is processed. -/
abbrev checksTftFilters : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase checksTftFiltersCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (detects tftFilterSemantic 1, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := asksMappedDeletion 44, done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (detects tftFilterSemantic 1, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := asksMappedDeletion 44, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksTftFilters.watch : Watch checksTftFilters where read := fun es => onlyAbout (checksTftFiltersCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def updatesEbiAssociationCases : List StepCase :=
  [([smMessageIs modificationCommandName, newEbiForFlow], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "association of the QoS flow with the mapped EPS bearer context of the new identity"]),
   ([smMessageIs modificationCommandName, bearerDeleteOp], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "association of the QoS flow with the deleted mapped EPS bearer context discarded", deletesMapped])]

/-- A new EPS bearer identity for a QoS flow that can go to EPS moves the association of the flow to the mapped EPS bearer context of this identity; a deleted mapped EPS bearer context loses its association with the flow and is deleted. -/
abbrev updatesEbiAssociation : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase updatesEbiAssociationCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (newEbiForFlow, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "association of the QoS flow with the mapped EPS bearer context of the new identity", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (newEbiForFlow, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "association of the QoS flow with the mapped EPS bearer context of the new identity", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesEbiAssociation.watch : Watch updatesEbiAssociation where read := fun es => onlyAbout (updatesEbiAssociationCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def mayAskOneDeletionCases : List StepCase :=
  [([smMessageIs modificationCommandName, mappedErrorsToDelete], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "one modification request after the complete to delete the erroneous mapped EPS bearer contexts"]),
   ([smMessageIs modificationCommandName, mappedErrorsToDelete, rulesErrorsToDelete], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "one modification request after the complete to delete the erroneous mapped EPS bearer contexts and QoS rules"]),
   ([smMessageIs modificationCommandName, rulesErrorsToDelete], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "one modification request after the complete to delete the erroneous QoS rules"])]

/-- Errors in several mapped EPS bearer contexts, or in QoS rules as 6.3.2.4 says, or both, may be answered after the PDU SESSION MODIFICATION COMPLETE by a single PDU SESSION MODIFICATION REQUEST deleting them all. -/
abbrev mayAskOneDeletion : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩, ⟨"24.501", "6.3.2.4"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskOneDeletionCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (mappedErrorsToDelete, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "one modification request after the complete to delete the erroneous mapped EPS bearer contexts", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (mappedErrorsToDelete, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "one modification request after the complete to delete the erroneous mapped EPS bearer contexts", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskOneDeletion.watch : Watch mayAskOneDeletion where read := fun es => onlyAbout (mayAskOneDeletionCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def causeInDeletionRequestCases : List StepCase :=
  [([smMessageIs modificationCommandName, mappedErrorsToDelete], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [setsSm (fieldOf modificationRequestName smCauseIe) "a 5GSM cause"]),
   ([smMessageIs modificationCommandName, rulesErrorsToDelete], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [setsSm (fieldOf modificationRequestName smCauseIe) "a 5GSM cause"])]

/-- This request has a 5GSM cause IE. -/
abbrev causeInDeletionRequest : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩, ⟨"24.501", "6.3.2.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase causeInDeletionRequestCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (mappedErrorsToDelete, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := setsSm (fieldOf modificationRequestName smCauseIe) "a 5GSM cause", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (mappedErrorsToDelete, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := setsSm (fieldOf modificationRequestName smCauseIe) "a 5GSM cause", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeInDeletionRequest.watch : Watch causeInDeletionRequest where read := fun es => onlyAbout (causeInDeletionRequestCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def completesModificationCases : List StepCase :=
  [([smMessageIs modificationCommandName, acceptsCommand], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [setsSm "PDU session" "modified", transportsSm modificationCompleteName])]

/-- Accepting the command, the UE holds the PDU session modified and transports a PDU SESSION MODIFICATION COMPLETE with the PDU session ID by the NAS transport of 5.4.5. -/
abbrev completesModification : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase completesModificationCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (acceptsCommand, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := setsSm "PDU session" "modified", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (acceptsCommand, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := setsSm "PDU session" "modified", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completesModification.watch : Watch completesModification where read := fun es => onlyAbout (completesModificationCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def endsOwnRequestCases : List StepCase :=
  [([smMessageIs modificationCommandName, ptiOfOwnRequest], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3581]),
   ([smMessageIs releaseCommandName, ptiOfOwnRelease], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stops t3582])]

/-- A PDU SESSION MODIFICATION COMMAND with the PTI of the UE-requested modification stops T3581; a PDU SESSION RELEASE COMMAND with the PTI of the UE-requested release stops T3582. -/
abbrev endsOwnRequest : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩, ⟨"24.501", "6.3.2.4"⟩, ⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase endsOwnRequestCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (ptiOfOwnRequest, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := stops t3581, done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (ptiOfOwnRequest, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := stops t3581, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsOwnRequest.watch : Watch endsOwnRequest where read := fun es => onlyAbout (endsOwnRequestCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def shouldKeepPtiCases : List StepCase :=
  [([smMessageIs modificationCommandName, ptiOfOwnRequest], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "PTI of the procedure kept for a while"]),
   ([smMessageIs releaseCommandName, ptiOfOwnRelease], [sessionState stateInactive, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "PTI of the procedure kept for a while"])]

/-- The UE should not release this PTI at once. -/
abbrev shouldKeepPti : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩, ⟨"24.501", "6.3.2.4"⟩, ⟨"24.501", "6.3.3.3"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldKeepPtiCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (ptiOfOwnRequest, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "PTI of the procedure kept for a while", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (ptiOfOwnRequest, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "PTI of the procedure kept for a while", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldKeepPti.watch : Watch shouldKeepPti where read := fun es => onlyAbout (shouldKeepPtiCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def modificationRetransmissionCases : List StepCase :=
  [([smMessageIs modificationCommandName, ptiStillKept], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "command regarded as a retransmission of the network, as 7.3.1 says"]),
   ([smMessageIs releaseCommandName, ptiStillKept], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs modificationCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "command regarded as a retransmission of the network, as 7.3.1 says"])]

/-- While it keeps the PTI, a PDU SESSION MODIFICATION COMMAND, or a PDU SESSION RELEASE COMMAND, with this PTI is a retransmission of the network. -/
abbrev modificationRetransmission : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩, ⟨"24.501", "6.3.2.4"⟩, ⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase modificationRetransmissionCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (ptiStillKept, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "command regarded as a retransmission of the network, as 7.3.1 says", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (ptiStillKept, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "command regarded as a retransmission of the network, as 7.3.1 says", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modificationRetransmission.watch : Watch modificationRetransmission where read := fun es => onlyAbout (modificationRetransmissionCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def mayGiveLifetimeUpCases : List StepCase :=
  [([smMessageIs modificationCommandName, sscMode 3, smCauseIs 39, lifetimeGiven], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [tellsUpper "PDU session address lifetime"])]

/-- An SSC mode 3 PDU session asked to reactivate with #39 may have the address lifetime received given to the upper layers. -/
abbrev mayGiveLifetimeUp : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGiveLifetimeUpCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (sscMode 3, true), (smCauseIs 39, true), (lifetimeGiven, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := tellsUpper "PDU session address lifetime", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (sscMode 3, true), (smCauseIs 39, true), (lifetimeGiven, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := tellsUpper "PDU session address lifetime", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveLifetimeUp.watch : Watch mayGiveLifetimeUp where read := fun es => onlyAbout (mayGiveLifetimeUpCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def shouldReestablishSsc3Cases : List StepCase :=
  [([smMessageIs modificationCommandName, sscMode 3, smCauseIs 39, maOverBoth, bothInSamePlmn], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [reestablishesOver "the access of the command"]),
   ([smMessageIs modificationCommandName, sscMode 3, smCauseIs 39, maOverBoth, bothInOtherPlmns], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [reestablishesOver "both accesses, the access of the command first"]),
   ([smMessageIs modificationCommandName, sscMode 3, smCauseIs 39, maSession], [maOverBoth, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [reestablishesOver "the access of its user plane resources"]),
   ([smMessageIs modificationCommandName, sscMode 3, smCauseIs 39], [maSession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [reestablishesOver "the access of the PDU session"])]

/-- After the modification, an SSC mode 3 PDU session asked to reactivate with #39 should be established again: an MA PDU session over both accesses, over the access of the command when registered over both in one PLMN, over both, this one first, in different PLMNs; an MA PDU session over one access, over it; a single access PDU session, over its access. -/
abbrev shouldReestablishSsc3 : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldReestablishSsc3Cases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (sscMode 3, true), (smCauseIs 39, true), (maOverBoth, true), (bothInSamePlmn, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := reestablishesOver "the access of the command", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (sscMode 3, true), (smCauseIs 39, true), (maOverBoth, true), (bothInSamePlmn, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := reestablishesOver "the access of the command", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldReestablishSsc3.watch : Watch shouldReestablishSsc3 where read := fun es => onlyAbout (shouldReestablishSsc3Cases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def shouldCopySsc3SessionCases : List StepCase :=
  [([smMessageIs modificationCommandName, sscMode 3, smCauseIs 39], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [reestablishedWith "PDU session ID" "a new one", reestablishedWith "PDU session type" "that of the present PDU session", reestablishedWith "SSC mode" "that of the present PDU session", reestablishedWith "DNN" "that of the present PDU session"]),
   ([smMessageIs modificationCommandName, sscMode 3, smCauseIs 39, withIe alternativeIe], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [reestablishedWith "alternative S-NSSAI" "the S-NSSAI received in the Alternative S-NSSAI IE, with its mapped S-NSSAI"])]

/-- The new establishment should have a new PDU session ID, the PDU session type, SSC mode and DNN of the present PDU session, and as alternative S-NSSAI the one received in the Alternative S-NSSAI IE, if any. -/
abbrev shouldCopySsc3Session : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldCopySsc3SessionCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (sscMode 3, true), (smCauseIs 39, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := reestablishedWith "PDU session ID" "a new one", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (sscMode 3, true), (smCauseIs 39, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := reestablishedWith "PDU session ID" "a new one", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldCopySsc3Session.watch : Watch shouldCopySsc3Session where read := fun es => onlyAbout (shouldCopySsc3SessionCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def ssc3SliceOfNewSessionCases : List StepCase :=
  [([smMessageIs modificationCommandName, sscMode 3, smCauseIs 39], [withIe alternativeIe, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [reestablishedWith "S-NSSAI" "that of the present PDU session, with its mapped S-NSSAI"]),
   ([smMessageIs modificationCommandName, sscMode 3, smCauseIs 39, ieValue alternativeIe "alternative S-NSSAI"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [reestablishedWith "S-NSSAI" "the S-NSSAI of the PDU SESSION ESTABLISHMENT ACCEPT of the existing PDU session"]),
   ([smMessageIs modificationCommandName, sscMode 3, smCauseIs 39, ieValue alternativeIe "replaced S-NSSAI"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [reestablishedWith "S-NSSAI" "the replaced S-NSSAI, with its mapped S-NSSAI"]),
   ([smMessageIs modificationCommandName, sscMode 3, smCauseIs 39], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [reestablishedWith "old PDU session ID of the UL NAS TRANSPORT" "the PDU session ID of the PDU session to release"])]

/-- Its S-NSSAI is that of the present PDU session without Alternative S-NSSAI IE; with one, the S-NSSAI of the PDU SESSION ESTABLISHMENT ACCEPT of the existing PDU session for an alternative S-NSSAI, the replaced S-NSSAI for a replaced one. The UL NAS TRANSPORT of its request names the old PDU session in the old PDU session ID IE. -/
abbrev ssc3SliceOfNewSession : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ssc3SliceOfNewSessionCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (sscMode 3, true), (smCauseIs 39, true), (withIe alternativeIe, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := reestablishedWith "S-NSSAI" "that of the present PDU session, with its mapped S-NSSAI", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (sscMode 3, true), (smCauseIs 39, true), (withIe alternativeIe, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := reestablishedWith "S-NSSAI" "that of the present PDU session, with its mapped S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ssc3SliceOfNewSession.watch : Watch ssc3SliceOfNewSession where read := fun es => onlyAbout (ssc3SliceOfNewSessionCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def storesRateControlOfCommandCases : List StepCase :=
  [([smMessageIs modificationCommandName, indicatedCiot, rateControlGiven], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stores "small data rate control parameters received, replacing those stored", smDeed "small data rate control parameters stored used as the limit of uplink user data"]),
   ([smMessageIs modificationCommandName, indicatedCiot, additionalParameters], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stores "small data rate control parameters for exception data received, replacing those stored", smDeed "those for exception data stored used as the limit of uplink exception data"]),
   ([smMessageIs modificationCommandName, servingRateGiven], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stores "serving PLMN rate control received, replacing the value stored", keepsServingRate])]

/-- A UE that indicated CIoT 5GS optimizations stores small data rate control parameters received in the command, and those for exception data, replacing older ones, and keeps its uplink user data, or exception data, within them as 23.501 says; any UE so stores a serving PLMN rate control received and keeps its uplink control plane user data within it. -/
abbrev storesRateControlOfCommand : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesRateControlOfCommandCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (indicatedCiot, true), (rateControlGiven, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := stores "small data rate control parameters received, replacing those stored", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (indicatedCiot, true), (rateControlGiven, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := stores "small data rate control parameters received, replacing those stored", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesRateControlOfCommand.watch : Watch storesRateControlOfCommand where read := fun es => onlyAbout (storesRateControlOfCommandCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def dropsUnusableEbisCases : List StepCase :=
  [([smMessageIs modificationCommandName, sessionType "Unstructured", supportsS1, descriptionsWithEbi], [ueNonIpS1, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "EPS bearer identities removed locally from the QoS flow descriptions received", asksMappedDeletion 85]),
   ([smMessageIs modificationCommandName, sessionType "Ethernet", supportsS1, descriptionsWithEbi], [ueNonIpS1, ueEthernetS1, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "EPS bearer identities removed locally from the QoS flow descriptions received", asksMappedDeletion 85]),
   ([smMessageIs modificationCommandName, sessionType "Ethernet", supportsS1, descriptionsWithEbi], [ueNonIpS1, nwEthernetS1, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "EPS bearer identities removed locally from the QoS flow descriptions received", asksMappedDeletion 85]),
   ([smMessageIs modificationCommandName, registeredForDisasterRoaming, descriptionsWithEbi], [emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "EPS bearer identities removed locally from the QoS flow descriptions received"]),
   ([smMessageIs modificationCommandName, registeredForDisasterRoaming, withIe "Mapped EPS bearer contexts"], [emergencySession, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "Mapped EPS bearer contexts received deleted locally"])]

/-- EPS bearer identities that cannot serve are removed from the QoS flow descriptions received: in an Unstructured PDU session of a UE that supports S1 mode but not the non-IP PDN type in S1 mode, and in an Ethernet one where moreover the UE or the network does not support the Ethernet PDN type in S1 mode, after which the UE asks after the complete to delete the mapped EPS bearer context with #85; and for a UE registered for disaster roaming services, outside an emergency PDU session, which also deletes locally the mapped EPS bearer contexts received. -/
abbrev dropsUnusableEbis : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dropsUnusableEbisCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (sessionType "Unstructured", true), (supportsS1, true), (descriptionsWithEbi, true), (ueNonIpS1, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "EPS bearer identities removed locally from the QoS flow descriptions received", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (sessionType "Unstructured", true), (supportsS1, true), (descriptionsWithEbi, true), (ueNonIpS1, false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "EPS bearer identities removed locally from the QoS flow descriptions received", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsUnusableEbis.watch : Watch dropsUnusableEbis where read := fun es => onlyAbout (dropsUnusableEbisCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def takesAlwaysOnOfCommandCases : List StepCase :=
  [([smMessageIs modificationCommandName, withIe alwaysOnIe, ieValue alwaysOnIe "Always-on PDU session required"], [ieValue alwaysOnIe "Always-on PDU session not allowed", smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [sessionGets "always-on"]),
   ([smMessageIs modificationCommandName, previouslyRequired], [withIe alwaysOnIe, firstAfterS1, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [sessionGets "always-on"])]

/-- Always-on required in the command makes the PDU session always-on; without the IE, it stays always-on if the UE was told so before, out of the first modification of a PDN connection after its change from S1 mode. -/
abbrev takesAlwaysOnOfCommand : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesAlwaysOnOfCommandCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (withIe alwaysOnIe, true), (ieValue alwaysOnIe "Always-on PDU session required", true), (ieValue alwaysOnIe "Always-on PDU session not allowed", false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := sessionGets "always-on", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (withIe alwaysOnIe, true), (ieValue alwaysOnIe "Always-on PDU session required", true), (ieValue alwaysOnIe "Always-on PDU session not allowed", false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := sessionGets "always-on", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesAlwaysOnOfCommand.watch : Watch takesAlwaysOnOfCommand where read := fun es => onlyAbout (takesAlwaysOnOfCommandCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def notAlwaysOnOtherwiseCases : List StepCase :=
  [([smMessageIs modificationCommandName, withIe alwaysOnIe, ieValue alwaysOnIe "Always-on PDU session not allowed"], [ieValue alwaysOnIe "Always-on PDU session required", smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [sessionGets "always-on"]),
   ([smMessageIs modificationCommandName, firstAfterS1], [withIe alwaysOnIe, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [sessionGets "always-on"]),
   ([smMessageIs modificationCommandName], [withIe alwaysOnIe, firstAfterS1, previouslyRequired, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [sessionGets "always-on"])]

/-- It is not always-on when the command says not allowed; nor, without the IE, at the first modification of a PDN connection after its change from S1 mode, or when the UE was never told required. -/
abbrev notAlwaysOnOtherwise : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase notAlwaysOnOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(smMessageIs modificationCommandName, true), (withIe alwaysOnIe, true), (ieValue alwaysOnIe "Always-on PDU session not allowed", true), (ieValue alwaysOnIe "Always-on PDU session required", false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := sessionGets "always-on", done := false }
  broken := { facts := [(smMessageIs modificationCommandName, true), (withIe alwaysOnIe, true), (ieValue alwaysOnIe "Always-on PDU session not allowed", true), (ieValue alwaysOnIe "Always-on PDU session required", false), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := sessionGets "always-on", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notAlwaysOnOtherwise.watch : Watch notAlwaysOnOtherwise where read := fun es => onlyAbout (notAlwaysOnOtherwiseCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def handsPortContainerDownCases : List StepCase :=
  [([smMessageIs modificationCommandName, withIe "Port management information container"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [passesTo "DS-TT" "port management information container"])]

/-- A port management information container in the command goes to the DS-TT, as 23.501 and 23.502 say. -/
abbrev handsPortContainerDown : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase handsPortContainerDownCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (withIe "Port management information container", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := passesTo "DS-TT" "port management information container", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (withIe "Port management information container", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := passesTo "DS-TT" "port management information container", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handsPortContainerDown.watch : Watch handsPortContainerDown where read := fun es => onlyAbout (handsPortContainerDownCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def takesMbsDecisionCases : List StepCase :=
  [([smMessageIs modificationCommandName, ieValue mbsContainerIe "MBS join is accepted"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [mbsOutcome "joined", stores mbsTmgi, stores "MBS service area received with the TMGI", tellsLower mbsTmgi]),
   ([smMessageIs modificationCommandName, ieValue mbsContainerIe "MBS join is rejected"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [mbsOutcome "join rejected", stores "MBS service area received with the TMGI"]),
   ([smMessageIs modificationCommandName, ieValue mbsContainerIe "MBS join is rejected", mbsNotStarted, mbsTimerIs "neither zero nor deactivated"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [startsAsReceived t3587]),
   ([smMessageIs modificationCommandName, ieValue mbsContainerIe "Remove UE from multicast MBS session"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [mbsOutcome "left", tellsLower "deletion of the stored TMGI"]),
   ([smMessageIs modificationCommandName, ieValue mbsContainerIe "Remove UE from multicast MBS session", mbsReleased], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [mbsOutcome "released"]),
   ([smMessageIs modificationCommandName, ieValue mbsContainerIe "MBS service area update"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stores "MBS service area received with the TMGI, replacing the current one"]),
   ([smMessageIs modificationCommandName, ieValue mbsContainerIe "MBS security information update"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stores "MBS security information received with the TMGI, replacing the current one"])]

/-- For each Received MBS information of the command: join accepted, the UE has joined, stores the TMGI to use it from then on and the MBS service area if any, and gives the TMGI to lower layers; join rejected, the join failed, the area if any is stored, and for a session not started or not starting soon a back-off timer value neither zero nor deactivated starts T3587 with it; removal, the UE has left, the session is released if the cause says so, and lower layers delete the TMGI; an area update, or a security information update, replaces the current one. -/
abbrev takesMbsDecision : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesMbsDecisionCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (ieValue mbsContainerIe "MBS join is accepted", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := mbsOutcome "joined", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (ieValue mbsContainerIe "MBS join is accepted", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := mbsOutcome "joined", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesMbsDecision.watch : Watch takesMbsDecision where read := fun es => onlyAbout (takesMbsDecisionCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def mayGiveMbsStartUpCases : List StepCase :=
  [([smMessageIs modificationCommandName, ieValue mbsContainerIe "MBS join is accepted", withIe "MBS start time"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [tellsUpper "MBS start time"])]

/-- It may give the MBS start time received to the upper layers. -/
abbrev mayGiveMbsStartUp : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGiveMbsStartUpCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (ieValue mbsContainerIe "MBS join is accepted", true), (withIe "MBS start time", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := tellsUpper "MBS start time", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (ieValue mbsContainerIe "MBS join is accepted", true), (withIe "MBS start time", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := tellsUpper "MBS start time", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveMbsStartUp.watch : Watch mayGiveMbsStartUp where read := fun es => onlyAbout (mayGiveMbsStartUpCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def noRefusedJoinCases : List StepCase :=
  [([sameAreaRefused], [], [joinsMbs]),
   ([sameTmgiHeldBack], [], [joinsMbs]),
   ([sameTmgiBarred], [], [joinsMbs])]

/-- The UE does not ask again to join a multicast MBS session refused as outside the local MBS service area while neither its TAI nor its cell is in the area received; nor one of the TMGI, or its source or destination address, of a running T3587; nor, after a deactivated MBS back-off timer, one of this TMGI until switch off, removal of the USIM or update of its entry of the list of subscriber data. -/
abbrev noRefusedJoin : Rule (Step wantsMbsJoin) where
  sources := [⟨"24.501", "6.3.2.3"⟩, ⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRefusedJoinCases
  demands x := x.done = false
  respected := { facts := [(sameAreaRefused, true)], deed := joinsMbs, done := false }
  broken := { facts := [(sameAreaRefused, true)], deed := joinsMbs, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRefusedJoin.watch : Watch noRefusedJoin where read := fun es => onlyAbout (noRefusedJoinCases.flatMap (·.2.2)) (ueSteps wantsMbsJoin .whole es)

def mayJoinAfterZeroTimerCases : List StepCase :=
  [([smMessageIs modificationCommandName, ieValue mbsContainerIe "MBS join is rejected", mbsTimerIs "zero"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [joinsMbs])]

/-- With a zero MBS back-off timer value, the UE may ask again to join the session of this TMGI. -/
abbrev mayJoinAfterZeroTimer : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayJoinAfterZeroTimerCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (ieValue mbsContainerIe "MBS join is rejected", true), (mbsTimerIs "zero", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := joinsMbs, done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (ieValue mbsContainerIe "MBS join is rejected", true), (mbsTimerIs "zero", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := joinsMbs, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayJoinAfterZeroTimer.watch : Watch mayJoinAfterZeroTimer where read := fun es => onlyAbout (mayJoinAfterZeroTimerCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def mayRestartT3587Cases : List StepCase :=
  [([t3587TimeLeft], [], [startsAsReceived "T3587 with the time left at switch off less the time switched off"])]

/-- Switched on with the same USIM after a switch off while T3587 ran, the UE may restart it with what was left minus the time switched off, when this is more than nothing; otherwise it need not restart it. -/
abbrev mayRestartT3587 : Rule (Step switchedOnT3587) where
  sources := [⟨"24.501", "6.3.2.3"⟩, ⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayRestartT3587Cases
  demands x := x.done = true
  respected := { facts := [(t3587TimeLeft, true)], deed := startsAsReceived "T3587 with the time left at switch off less the time switched off", done := true }
  broken := { facts := [(t3587TimeLeft, true)], deed := startsAsReceived "T3587 with the time left at switch off less the time switched off", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRestartT3587.watch : Watch mayRestartT3587 where read := fun es => onlyAbout (mayRestartT3587Cases.flatMap (·.2.2)) (ueSteps switchedOnT3587 .whole es)

def passesEdgeInformationUpCases : List StepCase :=
  [([smMessageIs modificationCommandName, indicatedEcs, withIe "ECS configuration information"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [tellsUpper "ECS configuration information"]),
   ([smMessageIs modificationCommandName, supportsDnsInPco, withIe "DNS server addresses"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [tellsUpper "DNS server addresses"]),
   ([smMessageIs modificationCommandName, ueSupportsRediscovery, withIe "EAS rediscovery indication"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [tellsUpper "EAS rediscovery indication, with the impacted EAS address ranges and FQDN it supports"]),
   ([smMessageIs modificationCommandName, triggeredByUe, withIe slaaContainer], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [tellsUpper "service-level-AA contents"]),
   ([smMessageIs modificationCommandName, supportsEdc, withIe "EDC usage allowed indicator"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [tellsUpper "use of EDC allowed by the network"]),
   ([smMessageIs modificationCommandName, supportsEdc, withIe "EDC usage required indicator"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [tellsUpper "use of EDC required by the network"])]

/-- To the upper layers go: the ECS configuration information received by a UE that indicated support of it in its establishment request or in S1 mode; the DNS server addresses received by one that supports them in protocol configuration options; the EAS rediscovery indication, with the impacted ranges and FQDN that the UE supports, for one that supports EAS rediscovery; the service-level-AA contents of a command that answers a UE-requested modification; whether the network allows or requires EDC, for one that supports EDC. -/
abbrev passesEdgeInformationUp : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase passesEdgeInformationUpCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (indicatedEcs, true), (withIe "ECS configuration information", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := tellsUpper "ECS configuration information", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (indicatedEcs, true), (withIe "ECS configuration information", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := tellsUpper "ECS configuration information", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def passesEdgeInformationUp.watch : Watch passesEdgeInformationUp where read := fun es => onlyAbout (passesEdgeInformationUpCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def takesAlternativeSliceCases : List StepCase :=
  [([smMessageIs modificationCommandName, withIe alternativeIe], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "S-NSSAI or mapped S-NSSAI of the PDU session replaced as the Alternative S-NSSAI IE says"])]

/-- An Alternative S-NSSAI IE replaces the S-NSSAI or mapped S-NSSAI of the PDU session; the S-NSSAI of the PDU session is then, for the UE, both the one to replace and the alternative one. -/
abbrev takesAlternativeSlice : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesAlternativeSliceCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (withIe alternativeIe, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "S-NSSAI or mapped S-NSSAI of the PDU session replaced as the Alternative S-NSSAI IE says", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (withIe alternativeIe, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "S-NSSAI or mapped S-NSSAI of the PDU session replaced as the Alternative S-NSSAI IE says", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesAlternativeSlice.watch : Watch takesAlternativeSlice where read := fun es => onlyAbout (takesAlternativeSliceCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def takesProtocolDescriptionsCases : List StepCase :=
  [([smMessageIs modificationCommandName, descriptionLength "1"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [deletes "stored protocol description of the QoS rule"]),
   ([smMessageIs modificationCommandName, descriptionLength "more than 1"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stores "protocol description received for the QoS rule, replacing any stored"])]

/-- For each existing QoS rule, a protocol description field of length 1 deletes its stored protocol description; a longer one is stored, in place of any stored. -/
abbrev takesProtocolDescriptions : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesProtocolDescriptionsCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (descriptionLength "1", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := deletes "stored protocol description of the QoS rule", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (descriptionLength "1", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := deletes "stored protocol description of the QoS rule", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesProtocolDescriptions.watch : Watch takesProtocolDescriptions where read := fun es => onlyAbout (takesProtocolDescriptionsCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def mayUseDescriptionsOfCommandCases : List StepCase :=
  [([smMessageIs modificationCommandName, withIe "Protocol description"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [usesProtocolDescription])]

/-- The UE may use these protocol descriptions to find the PDUs of PDU sets in the uplink. -/
abbrev mayUseDescriptionsOfCommand : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayUseDescriptionsOfCommandCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (withIe "Protocol description", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := usesProtocolDescription, done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (withIe "Protocol description", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := usesProtocolDescription, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayUseDescriptionsOfCommand.watch : Watch mayUseDescriptionsOfCommand where read := fun es => onlyAbout (mayUseDescriptionsOfCommandCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def takesL4sIndicationCases : List StepCase :=
  [([smMessageIs modificationCommandName, is5gRg, l4sLength "0"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [deletes "stored ECN marking for L4S indications of all QoS rules"]),
   ([smMessageIs modificationCommandName, is5gRg, l4sLength "more than 0", ruleInL4sEntry], [l4sStored, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [stores "ECN marking for L4S indication of the QoS rule"]),
   ([smMessageIs modificationCommandName, is5gRg, l4sLength "more than 0"], [ruleInL4sEntry, smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [deletes "stored ECN marking for L4S indication of the QoS rule"])]

/-- At a 5G-RG, ECN marking for L4S contents of length 0 delete those stored for all QoS rules; longer contents store the indication of a QoS rule named in the entry that had none, and delete the one stored for a QoS rule not named. -/
abbrev takesL4sIndication : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesL4sIndicationCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (is5gRg, true), (l4sLength "0", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := deletes "stored ECN marking for L4S indications of all QoS rules", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (is5gRg, true), (l4sLength "0", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := deletes "stored ECN marking for L4S indications of all QoS rules", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesL4sIndication.watch : Watch takesL4sIndication where read := fun es => onlyAbout (takesL4sIndicationCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def mayMarkL4sCases : List StepCase :=
  [([smMessageIs modificationCommandName, is5gRg, withIe "ECN marking for L4S indication"], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [performs "ECN marking for L4S of the QoS flow"])]

/-- The 5G-RG may then mark for L4S the QoS flow concerned. -/
abbrev mayMarkL4s : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayMarkL4sCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (is5gRg, true), (withIe "ECN marking for L4S indication", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := performs "ECN marking for L4S of the QoS flow", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (is5gRg, true), (withIe "ECN marking for L4S indication", true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := performs "ECN marking for L4S of the QoS flow", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayMarkL4s.watch : Watch mayMarkL4s where read := fun es => onlyAbout (mayMarkL4sCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def fixesMappedAfterCompleteCases : List StepCase :=
  [([smMessageIs modificationCommandName, bearerCreateOp, createdWithoutDescription], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "PDU SESSION MODIFICATION REQUEST after the complete deleting the mapped EPS bearer context created"]),
   ([smMessageIs modificationCommandName, mappedWithoutDefault], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [smDeed "mapped EPS bearer contexts deleted locally after the complete", smDeed "EPS bearer identities of the QoS flow descriptions deleted locally after the complete"])]

/-- After the complete, a mapped EPS bearer context created without any QoS flow description of its identity is deleted by a PDU SESSION MODIFICATION REQUEST; mapped EPS bearer contexts none of which is of the default QoS rule are deleted locally, with the EPS bearer identities stored in the QoS flow descriptions. -/
abbrev fixesMappedAfterComplete : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fixesMappedAfterCompleteCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (bearerCreateOp, true), (createdWithoutDescription, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "PDU SESSION MODIFICATION REQUEST after the complete deleting the mapped EPS bearer context created", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (bearerCreateOp, true), (createdWithoutDescription, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := smDeed "PDU SESSION MODIFICATION REQUEST after the complete deleting the mapped EPS bearer context created", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fixesMappedAfterComplete.watch : Watch fixesMappedAfterComplete where read := fun es => onlyAbout (fixesMappedAfterCompleteCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def givesPortContainerBackCases : List StepCase :=
  [([smMessageIs modificationCommandName, acceptsCommand, portInfoToDeliver], [smMessageIs authCommandName, smMessageIs authResultName, smMessageIs releaseCommandName, smMessageIs remoteResponseName, smMessageIs slaCommandName], [setsSm (fieldOf modificationCompleteName "Port management information container") "included"])]

/-- A port management information container to deliver goes in the PDU SESSION MODIFICATION COMPLETE. -/
abbrev givesPortContainerBack : Rule (Step getsNetworkSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesPortContainerBackCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCommandName, true), (acceptsCommand, true), (portInfoToDeliver, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := setsSm (fieldOf modificationCompleteName "Port management information container") "included", done := true }
  broken := { facts := [(smMessageIs modificationCommandName, true), (acceptsCommand, true), (portInfoToDeliver, true), (smMessageIs authCommandName, false), (smMessageIs authResultName, false), (smMessageIs releaseCommandName, false), (smMessageIs remoteResponseName, false), (smMessageIs slaCommandName, false)], deed := setsSm (fieldOf modificationCompleteName "Port management information container") "included", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesPortContainerBack.watch : Watch givesPortContainerBack where read := fun es => onlyAbout (givesPortContainerBackCases.flatMap (·.2.2)) (ueSteps getsNetworkSm .whole es)

def endsModificationAtSmfCases : List StepCase :=
  [([smMessageIs modificationCompleteName], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [stops t3591, setsSm "PDU session" "modified"]),
   ([smMessageIs modificationCompleteName, sscMode 3, smCauseIs 39, lifetimeGiven], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [startsAsReceived t3593]),
   ([smMessageIs modificationCompleteName, sscMode 3, smCauseIs 39], [lifetimeGiven, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [startsWithDefault t3593]),
   ([smMessageIs modificationCompleteName, withIe "Port management information container"], [smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationRequestName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [performs "handling of the port management information container of 23.501 and 23.502"])]

/-- At the PDU SESSION MODIFICATION COMPLETE the SMF stops T3591 and holds the PDU session modified; after a command with #39 for an SSC mode 3 PDU session it starts T3593, with the address lifetime sent if any, else with a default value; a port management information container received it handles as 23.501 and 23.502 say. -/
abbrev endsModificationAtSmf : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.3.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase endsModificationAtSmfCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationCompleteName, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := stops t3591, done := true }
  broken := { facts := [(smMessageIs modificationCompleteName, true), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationRequestName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := stops t3591, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsModificationAtSmf.watch : Watch endsModificationAtSmf where read := fun es => onlyAbout (endsModificationAtSmfCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

end FiveG.Nas
