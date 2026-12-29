import FiveG.Nas.CommonReading

/-! Unknown, unforeseen and erroneous protocol data (24.501 7). What is wrong with a message is read in its octets where they show it, otherwise it is a fact. -/
namespace FiveG.Nas

/-! ## The order of the checks -/

/-- For each clause, a message that has failed an earlier check. -/
def checksInOrderCases : List StepCase :=
  (checkClauses.drop 1).map fun c => ([], [passesUntil c], [appliesHandling c])

/-- The checks of 7.1 to 7.8 are applied in order of precedence: the error handling of a clause is not applied to a message that fails a check of an earlier clause. -/
abbrev checksInOrder : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.1"⟩]
  strength := .must
  actors := ["UE", "network"]
  applies x := x.inCase checksInOrderCases
  demands x := x.done = false
  respected := { facts := [(passesUntil "7.3.1", false)], deed := appliesHandling "7.3.1", done := false }
  broken := { facts := [(passesUntil "7.3.1", false)], deed := appliesHandling "7.3.1", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def checksInOrder.watch : Watch checksInOrder where read := commonOnBoth (checksInOrderCases.flatMap (·.2.2)) checksMessage

/-- When the reaction is implementation dependent. -/
def networkMayReactItsWayCases : List StepCase :=
  [([thresholdReached], [atUe], [reactsItsWay]),
   ([typeUnknown, unsolicited, passesUntil "7.4"], [atUe], [reactsItsWay]),
   ([hasFault wrongState, passesUntil "7.4"], [atUe], [reactsItsWay])]

/-- The reaction of the network is implementation dependent once the thresholds for errors are reached during a connection, when a message of an unknown type comes in a state where no unsolicited message is foreseen, and when a message is not compatible with the protocol state. -/
abbrev networkMayReactItsWay : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.1"⟩, ⟨"24.501", "7.4"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase networkMayReactItsWayCases
  demands x := x.done = true
  respected := { facts := [(thresholdReached, true), (atUe, false)], deed := reactsItsWay, done := true }
  broken := { facts := [(thresholdReached, true), (atUe, false)], deed := reactsItsWay, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkMayReactItsWay.watch : Watch networkMayReactItsWay where read := commonAbout (networkMayReactItsWayCases.flatMap (·.2.2)) isNetwork checksMessage

/-! ## The UE ignores the message -/

/-- The fault; for the unassigned PTI, the messages. -/
def ueIgnoresMessageCases : List StepCase :=
  [([atUe, tooShort], [], [ignores theMessage]), ([atUe, is5gsm, ptiIs reservedValue], [], [ignores theMessage]), ([atUe, is5gsm, passesUntil "7.3.2", sessionIs unassigned], [], [ignores theMessage]), ([atUe, is5gsm, passesUntil "7.3.2", sessionIs reservedValue], [], [ignores theMessage]), ([atUe, hasFault semanticFault, passesUntil "7.8"], [reactionForeseen], [ignores theMessage])]
    ++ [0xc2, 0xc3, 0xca, 0xd2].map (fun n => ([atUe, messageIs (smName n), ptiIs unassigned], [], [ignores theMessage]))
    ++ conditionalFaults.flatMap fun f => [([atUe, hasFault f, passesUntil "7.7"], [], [ignores theMessage]), ([atUe, hasFault (inContainer f), passesUntil "7.7"], [], [ignores theMessage])]

/-- The UE ignores a message that is too short for its message type; a 5GSM message with a reserved PTI, or with an unassigned PTI where it answers a request; a 5GSM message with an unassigned or reserved PDU session identity; a message with a conditional IE error; one with semantically incorrect contents for which no reaction is foreseen. -/
abbrev ueIgnoresMessage : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.2.1"⟩, ⟨"24.501", "7.3.1"⟩, ⟨"24.501", "7.3.2"⟩, ⟨"24.501", "7.7.2"⟩, ⟨"24.501", "7.7.3.2"⟩, ⟨"24.501", "7.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueIgnoresMessageCases
  demands x := x.done = true
  respected := { facts := [(atUe, true), (tooShort, true)], deed := ignores theMessage, done := true }
  broken := { facts := [(atUe, true), (tooShort, true)], deed := ignores theMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIgnoresMessage.watch : Watch ueIgnoresMessage where read := commonAbout (ueIgnoresMessageCases.flatMap (·.2.2)) isUe checksMessage

/-! ## The UE answers -/

/-- The message, its PTI or its PDU session identity, and the answer. -/
def ueAnswersIdentitiesCases : List StepCase :=
  [([atUe, messageIs (smName 0xcb), ptiIs assigned, repeatsAccepted], [ptiInUse], [comesToAnswer (smName 0xcc) 0]),
   ([atUe, messageIs (smName 0xcb), ptiIs assigned, repeatsRejected], [ptiInUse], [comesToAnswer (smName 0xcd) 0]),
   ([atUe, messageIs (smName 0xcb), ptiIs assigned], [ptiInUse, repeatsAccepted, repeatsRejected], [comesToAnswer (smName 0xd6) 47]),
   ([atUe, messageIs (smName 0xca), ptiIs assigned], [ptiInUse], [comesToAnswer (smName 0xd6) 47]),
   ([atUe, messageIs (smName 0xd3), ptiIs assigned, repeatsAccepted], [ptiInUse], [comesToAnswer (smName 0xd4) 0]),
   ([atUe, messageIs (smName 0xd3), ptiIs assigned], [ptiInUse, repeatsAccepted], [comesToAnswer (smName 0xd6) 47]),
   ([atUe, messageIs (smName 0xd2), ptiIs assigned], [ptiInUse], [comesToAnswer (smName 0xd6) 47]),
   ([atUe, messageIs (smName 0xc2), ptiIs assigned], [ptiInUse], [comesToAnswer (smName 0xd6) 47]),
   ([atUe, messageIs (smName 0xc3), ptiIs assigned], [ptiInUse], [comesToAnswer (smName 0xd6) 47]),
   ([atUe, messageIs (smName 0xc5), ptiIs assigned], [], [comesToAnswer (smName 0xd6) 81]),
   ([atUe, messageIs (smName 0xc7), ptiIs assigned], [], [comesToAnswer (smName 0xd6) 81]),
   ([atUe, messageIs (smName 0xd8), ptiIs assigned], [], [comesToAnswer (smName 0xd6) 81]),
   ([atUe, is5gsm, sessionInactive, sessionIs assigned, passesUntil "7.3.2"], [], [comesToAnswer (smName 0xd6) 43, givesReceivedSession]),
   ([atUe, messageIs dlTransportName, sessionInactive, sessionIs assigned], [], [comesToAnswer (smName 0xd6) 43, givesReceivedSession])]

/-- The UE answers a 5GSM message with a PTI that matches none in use: with 5GSM STATUS #47 or, for the network retransmission of an accepted or rejected request, with the message that was the answer. With 5GSM STATUS #81 if the PTI is assigned in a message that uses none. With 5GSM STATUS #43, in an UL NAS TRANSPORT with the same PDU session ID, if the PDU session is in the state PDU SESSION INACTIVE. -/
abbrev ueAnswersIdentities : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.3.1"⟩, ⟨"24.501", "7.3.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueAnswersIdentitiesCases
  demands x := x.done = true
  respected := { facts := [(atUe, true), (messageIs (smName 0xcb), true), (ptiIs assigned, true), (repeatsAccepted, true), (ptiInUse, false)], deed := comesToAnswer (smName 0xcc) 0, done := true }
  broken := { facts := [(atUe, true), (messageIs (smName 0xcb), true), (ptiIs assigned, true), (repeatsAccepted, true), (ptiInUse, false)], deed := comesToAnswer (smName 0xcc) 0, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAnswersIdentities.watch : Watch ueAnswersIdentities where read := commonAbout (ueAnswersIdentitiesCases.flatMap (·.2.2)) isUe checksMessage

/-- The fault, and the status message with its cause: for a 5GSM message, for a 5GMM message. -/
def ueReturnsStatusCases : List StepCase :=
  [([atUe, is5gsm, typeUnknown, passesUntil "7.4"], [], [comesToAnswer (smName 0xd6) 97]), ([atUe, typeUnknown, passesUntil "7.4"], [is5gsm], [comesToAnswer mmStatusName 97]), ([atUe, is5gsm, hasFault wrongState, passesUntil "7.4"], [typeUnknown], [comesToAnswer (smName 0xd6) 98]), ([atUe, hasFault wrongState, passesUntil "7.4"], [is5gsm, typeUnknown], [comesToAnswer mmStatusName 98]),
      ([atUe, is5gsm, hasFault semanticFault, passesUntil "7.8"], [reactionForeseen], [comesToAnswer (smName 0xd6) 95]), ([atUe, hasFault semanticFault, passesUntil "7.8"], [is5gsm, reactionForeseen], [comesToAnswer mmStatusName 95])]
    ++ mandatoryFaults.flatMap (fun f => [([atUe, is5gsm, hasFault f, passesUntil "7.5"], [messageIs (smName 0xc2), messageIs (smName 0xd3)], [comesToAnswer (smName 0xd6) 96]), ([atUe, hasFault f, passesUntil "7.5"], [is5gsm], [comesToAnswer mmStatusName 96])])
    ++ conditionalFaults.flatMap fun f => [([atUe, is5gsm, hasFault f, passesUntil "7.7"], [], [comesToAnswer (smName 0xd6) 100]), ([atUe, hasFault f, passesUntil "7.7"], [is5gsm], [comesToAnswer mmStatusName 100]), ([atUe, is5gsm, hasFault (inContainer f), passesUntil "7.7"], [], [comesToAnswer (smName 0xd6) 100]), ([atUe, hasFault (inContainer f), passesUntil "7.7"], [is5gsm], [comesToAnswer mmStatusName 100])]

/-- The UE returns a status message, 5GMM STATUS or 5GSM STATUS as the protocol of the message, with cause #97 for a message type not defined or not implemented, #98 for a message not compatible with the protocol state, #96 for an error with a mandatory information element in a message other than PDU SESSION ESTABLISHMENT ACCEPT and PDU SESSION RELEASE COMMAND, #100 for a conditional IE error, #95 for semantically incorrect contents without a foreseen reaction. -/
abbrev ueReturnsStatus : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.4"⟩, ⟨"24.501", "7.5.1"⟩, ⟨"24.501", "7.7.2"⟩, ⟨"24.501", "7.7.3.2"⟩, ⟨"24.501", "7.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueReturnsStatusCases
  demands x := x.done = true
  respected := { facts := [(atUe, true), (is5gsm, true), (typeUnknown, true), (passesUntil "7.4", true)], deed := comesToAnswer (smName 0xd6) 97, done := true }
  broken := { facts := [(atUe, true), (is5gsm, true), (typeUnknown, true), (passesUntil "7.4", true)], deed := comesToAnswer (smName 0xd6) 97, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueReturnsStatus.watch : Watch ueReturnsStatus where read := commonAbout (ueReturnsStatusCases.flatMap (·.2.2)) isUe checksMessage

/-- Each error, in each of the two messages. -/
def ueAnswersMandatoryFaultCases : List StepCase :=
  mandatoryFaults.flatMap fun f => [([atUe, messageIs (smName 0xc2), hasFault f, passesUntil "7.5"], [], [comesToAnswer (smName 0xd1) 96]), ([atUe, messageIs (smName 0xd3), hasFault f, passesUntil "7.5"], [], [comesToAnswer (smName 0xd4) 96])]

/-- If the error with a mandatory information element is in a PDU SESSION ESTABLISHMENT ACCEPT, the UE sends a PDU SESSION RELEASE REQUEST with 5GSM cause #96; if it is in a PDU SESSION RELEASE COMMAND, a PDU SESSION RELEASE COMPLETE with this cause. -/
abbrev ueAnswersMandatoryFault : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.5.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueAnswersMandatoryFaultCases
  demands x := x.done = true
  respected := { facts := [(atUe, true), (messageIs (smName 0xc2), true), (hasFault imperativeError, true), (passesUntil "7.5", true)], deed := comesToAnswer (smName 0xd1) 96, done := true }
  broken := { facts := [(atUe, true), (messageIs (smName 0xc2), true), (hasFault imperativeError, true), (passesUntil "7.5", true)], deed := comesToAnswer (smName 0xd1) 96, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueAnswersMandatoryFault.watch : Watch ueAnswersMandatoryFault where read := commonAbout (ueAnswersMandatoryFaultCases.flatMap (·.2.2)) isUe checksMessage

/-- To semantically incorrect contents, the UE has the reaction that clauses 5 and 6 foresee, if there is one. -/
abbrev ueReactsAsForeseen : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is atUe ∧ x.is (hasFault semanticFault) ∧ x.is reactionForeseen ∧ x.is (passesUntil "7.8") ∧ x.concerns [reactsAsForeseen]
  demands x := x.done = true
  respected := { facts := [(atUe, true), (hasFault semanticFault, true), (reactionForeseen, true), (passesUntil "7.8", true)], deed := reactsAsForeseen, done := true }
  broken := { facts := [(atUe, true), (hasFault semanticFault, true), (reactionForeseen, true), (passesUntil "7.8", true)], deed := reactsAsForeseen, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueReactsAsForeseen.watch : Watch ueReactsAsForeseen where read := commonAbout [reactsAsForeseen] isUe checksMessage

/-! ## The network ignores the message, answers it or tries to treat it -/

/-- The fault. -/
def networkIgnoresMessageCases : List StepCase :=
  [([tooShort], [atUe, thresholdReached], [ignores theMessage]),
   ([is5gsm, ptiIs reservedValue], [atUe, thresholdReached], [ignores theMessage]),
   ([is5gsm, sessionIs reservedValue, passesUntil "7.3.2"], [atUe, thresholdReached, messageIs (smName 0xc9), messageIs (smName 0xd1)], [ignores theMessage]),
   ([is5gsm, sessionUnforeseen, passesUntil "7.3.2"], [atUe, thresholdReached, messageIs (smName 0xc9), messageIs (smName 0xd1)], [ignores theMessage]),
   ([typeUnknown, passesUntil "7.4"], [atUe, thresholdReached, unsolicited], [ignores theMessage])]

/-- The network ignores a message that is too short for its message type; a 5GSM message with a reserved PTI; a 5GSM message other than PDU SESSION MODIFICATION REQUEST and PDU SESSION RELEASE REQUEST with a reserved PDU session identity, or with one that matches no PDU session although the message does not request a new one; a message whose type is not defined or not implemented, in a state where an unsolicited message is foreseen. -/
abbrev networkIgnoresMessage : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.2.1"⟩, ⟨"24.501", "7.3.1"⟩, ⟨"24.501", "7.3.2"⟩, ⟨"24.501", "7.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase networkIgnoresMessageCases
  demands x := x.done = true
  respected := { facts := [(tooShort, true), (atUe, false), (thresholdReached, false)], deed := ignores theMessage, done := true }
  broken := { facts := [(tooShort, true), (atUe, false), (thresholdReached, false)], deed := ignores theMessage, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkIgnoresMessage.watch : Watch networkIgnoresMessage where read := commonAbout (networkIgnoresMessageCases.flatMap (·.2.2)) isNetwork checksMessage

/-- The message, its PTI or its PDU session identity, and the answer. -/
def networkAnswersIdentitiesCases : List StepCase :=
  [([messageIs (smName 0xcc), ptiIs assigned], [atUe, thresholdReached, ptiInUse], [comesToAnswer (smName 0xd6) 47]),
   ([messageIs (smName 0xcc), ptiIs unassigned], [atUe, thresholdReached, ptiInUse], [comesToAnswer (smName 0xd6) 47]),
   ([messageIs (smName 0xd4), ptiIs assigned], [atUe, thresholdReached, ptiInUse], [comesToAnswer (smName 0xd6) 47]),
   ([messageIs (smName 0xd4), ptiIs unassigned], [atUe, thresholdReached, ptiInUse], [comesToAnswer (smName 0xd6) 47]),
   ([messageIs (smName 0xcd), ptiIs assigned], [atUe, thresholdReached, ptiInUse], [comesToAnswer (smName 0xd6) 47]),
   ([messageIs (smName 0xcd), ptiIs unassigned], [atUe, thresholdReached, ptiInUse], [comesToAnswer (smName 0xd6) 47]),
   ([messageIs (smName 0xc6), ptiIs assigned], [atUe, thresholdReached], [comesToAnswer (smName 0xd6) 81]),
   ([messageIs (smName 0xd9), ptiIs assigned], [atUe, thresholdReached], [comesToAnswer (smName 0xd6) 81]),
   ([messageIs (smName 0xc1), ptiIs unassigned], [atUe, thresholdReached], [comesToAnswer (smName 0xd6) 81]),
   ([messageIs (smName 0xc9), ptiIs unassigned], [atUe, thresholdReached], [comesToAnswer (smName 0xd6) 81]),
   ([messageIs (smName 0xd1), ptiIs unassigned], [atUe, thresholdReached], [comesToAnswer (smName 0xd6) 81]),
   ([messageIs (smName 0xc9), sessionIs unassigned, passesUntil "7.3.2"], [atUe, thresholdReached], [comesToAnswer (smName 0xca) 43]),
   ([messageIs (smName 0xc9), sessionIs reservedValue, passesUntil "7.3.2"], [atUe, thresholdReached], [comesToAnswer (smName 0xca) 43]),
   ([messageIs (smName 0xd1), sessionIs unassigned, passesUntil "7.3.2"], [atUe, thresholdReached], [comesToAnswer (smName 0xd2) 43]),
   ([messageIs (smName 0xd1), sessionIs reservedValue, passesUntil "7.3.2"], [atUe, thresholdReached], [comesToAnswer (smName 0xd2) 43]),
   ([messageIs ulTransportName, sessionIs reservedValue], [atUe, thresholdReached], [comesToAnswer dlTransportName 90]),
   ([messageIs ulTransportName, sessionIs unassigned], [atUe, thresholdReached], [comesToAnswer dlTransportName 90]),
   ([messageIs ulTransportName, sessionUnforeseen], [atUe, thresholdReached], [comesToAnswer dlTransportName 90])]

/-- The network answers a 5GSM message with 5GSM STATUS #47 if its PTI matches none in use in an answer to a command, #81 if the PTI is assigned in a message that uses none or unassigned in a request. It answers an unassigned or reserved PDU session identity with a PDU SESSION MODIFICATION REJECT or PDU SESSION RELEASE REJECT #43 or, in an UL NAS TRANSPORT, with a DL NAS TRANSPORT with 5GMM cause #90; this also if the identity matches no PDU session and no new one is requested. -/
abbrev networkAnswersIdentities : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.3.1"⟩, ⟨"24.501", "7.3.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase networkAnswersIdentitiesCases
  demands x := x.done = true
  respected := { facts := [(messageIs (smName 0xcc), true), (ptiIs assigned, true), (atUe, false), (thresholdReached, false), (ptiInUse, false)], deed := comesToAnswer (smName 0xd6) 47, done := true }
  broken := { facts := [(messageIs (smName 0xcc), true), (ptiIs assigned, true), (atUe, false), (thresholdReached, false), (ptiInUse, false)], deed := comesToAnswer (smName 0xd6) 47, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkAnswersIdentities.watch : Watch networkAnswersIdentities where read := commonAbout (networkAnswersIdentitiesCases.flatMap (·.2.2)) isNetwork checksMessage

/-- Each error, in each of the three requests. -/
def networkAnswersMandatoryFaultCases : List StepCase :=
  mandatoryFaults.flatMap fun f => [(0xc1, 0xc3), (0xc9, 0xca), (0xd1, 0xd2)].map fun (m, r) => ([messageIs (smName m), hasFault f, passesUntil "7.5"], [atUe, thresholdReached], [comesToAnswer (smName r) 96])

/-- If the error with a mandatory information element is in a PDU SESSION ESTABLISHMENT REQUEST, MODIFICATION REQUEST or RELEASE REQUEST, the network returns the reject message of this request with 5GSM cause #96. -/
abbrev networkAnswersMandatoryFault : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.5.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase networkAnswersMandatoryFaultCases
  demands x := x.done = true
  respected := { facts := [(messageIs (smName 0xc1), true), (hasFault imperativeError, true), (passesUntil "7.5", true), (atUe, false), (thresholdReached, false)], deed := comesToAnswer (smName 0xc3) 96, done := true }
  broken := { facts := [(messageIs (smName 0xc1), true), (hasFault imperativeError, true), (passesUntil "7.5", true), (atUe, false), (thresholdReached, false)], deed := comesToAnswer (smName 0xc3) 96, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkAnswersMandatoryFault.watch : Watch networkAnswersMandatoryFault where read := commonAbout (networkAnswersMandatoryFaultCases.flatMap (·.2.2)) isNetwork checksMessage

/-- Each error. -/
def networkTreatsOrIgnoresCases : List StepCase :=
  mandatoryFaults.map (fun f => ([hasFault f, passesUntil "7.5"], [atUe, thresholdReached, messageIs (smName 0xc1), messageIs (smName 0xc9), messageIs (smName 0xd1)], [treatsOrIgnores])) ++ conditionalFaults.flatMap fun f => [([hasFault f, passesUntil "7.7"], [atUe, thresholdReached], [treatsOrIgnores]), ([hasFault (inContainer f), passesUntil "7.7"], [atUe, thresholdReached], [treatsOrIgnores])]

/-- For any other message with an error with a mandatory information element, and for a conditional IE error, the network either tries to treat the message or ignores it. -/
abbrev networkTreatsOrIgnores : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.5.1"⟩, ⟨"24.501", "7.7.2"⟩, ⟨"24.501", "7.7.3.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase networkTreatsOrIgnoresCases
  demands x := x.done = true
  respected := { facts := [(hasFault imperativeError, true), (passesUntil "7.5", true), (atUe, false), (thresholdReached, false), (messageIs (smName 0xc1), false), (messageIs (smName 0xc9), false), (messageIs (smName 0xd1), false)], deed := treatsOrIgnores, done := true }
  broken := { facts := [(hasFault imperativeError, true), (passesUntil "7.5", true), (atUe, false), (thresholdReached, false), (messageIs (smName 0xc1), false), (messageIs (smName 0xc9), false), (messageIs (smName 0xd1), false)], deed := treatsOrIgnores, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkTreatsOrIgnores.watch : Watch networkTreatsOrIgnores where read := commonAbout (networkTreatsOrIgnoresCases.flatMap (·.2.2)) isNetwork checksMessage

/-- The fault, and the status message with its cause: for a 5GSM message, for a 5GMM message. -/
def networkShouldReturnStatusCases : List StepCase :=
  [([is5gsm, typeUnknown, passesUntil "7.4"], [atUe, thresholdReached, unsolicited], [comesToAnswer (smName 0xd6) 97]), ([typeUnknown, passesUntil "7.4"], [atUe, thresholdReached, is5gsm, unsolicited], [comesToAnswer mmStatusName 97])]
    ++ mandatoryFaults.flatMap (fun f => [([is5gsm, hasFault f, choseToIgnore, passesUntil "7.5"], [atUe, thresholdReached, messageIs (smName 0xc1), messageIs (smName 0xc9), messageIs (smName 0xd1)], [comesToAnswer (smName 0xd6) 96]), ([hasFault f, choseToIgnore, passesUntil "7.5"], [atUe, thresholdReached, is5gsm, messageIs (smName 0xc1), messageIs (smName 0xc9), messageIs (smName 0xd1)], [comesToAnswer mmStatusName 96])])
    ++ conditionalFaults.flatMap fun f => [([is5gsm, hasFault f, choseToIgnore, passesUntil "7.7"], [atUe, thresholdReached], [comesToAnswer (smName 0xd6) 100]), ([hasFault f, choseToIgnore, passesUntil "7.7"], [atUe, thresholdReached, is5gsm], [comesToAnswer mmStatusName 100]), ([is5gsm, hasFault (inContainer f), choseToIgnore, passesUntil "7.7"], [atUe, thresholdReached], [comesToAnswer (smName 0xd6) 100]), ([hasFault (inContainer f), choseToIgnore, passesUntil "7.7"], [atUe, thresholdReached, is5gsm], [comesToAnswer mmStatusName 100])]

/-- When it ignores the message for its type, the network should return a status message with cause #97; when it ignores it for an error with a mandatory information element, with #96; for a conditional IE error, with #100. -/
abbrev networkShouldReturnStatus : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.4"⟩, ⟨"24.501", "7.5.1"⟩, ⟨"24.501", "7.7.2"⟩, ⟨"24.501", "7.7.3.2"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.inCase networkShouldReturnStatusCases
  demands x := x.done = true
  respected := { facts := [(is5gsm, true), (typeUnknown, true), (passesUntil "7.4", true), (atUe, false), (thresholdReached, false), (unsolicited, false)], deed := comesToAnswer (smName 0xd6) 97, done := true }
  broken := { facts := [(is5gsm, true), (typeUnknown, true), (passesUntil "7.4", true), (atUe, false), (thresholdReached, false), (unsolicited, false)], deed := comesToAnswer (smName 0xd6) 97, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkShouldReturnStatus.watch : Watch networkShouldReturnStatus where read := commonAbout (networkShouldReturnStatusCases.flatMap (·.2.2)) isNetwork checksMessage

/-- Whether a reaction is foreseen. -/
def networkShouldFollowCases : List StepCase :=
  [([hasFault semanticFault, reactionForeseen, passesUntil "7.8"], [atUe, thresholdReached], [reactsAsForeseen]),
   ([hasFault semanticFault, passesUntil "7.8"], [atUe, thresholdReached, reactionForeseen], [ignores theMessage])]

/-- To semantically incorrect contents, the network should have the reaction that clauses 5 and 6 foresee and, if there is none, ignore the message. -/
abbrev networkShouldFollow : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.8"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.inCase networkShouldFollowCases
  demands x := x.done = true
  respected := { facts := [(hasFault semanticFault, true), (reactionForeseen, true), (passesUntil "7.8", true), (atUe, false), (thresholdReached, false)], deed := reactsAsForeseen, done := true }
  broken := { facts := [(hasFault semanticFault, true), (reactionForeseen, true), (passesUntil "7.8", true), (atUe, false), (thresholdReached, false)], deed := reactsAsForeseen, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkShouldFollow.watch : Watch networkShouldFollow where read := commonAbout (networkShouldFollowCases.flatMap (·.2.2)) isNetwork checksMessage

/-- It does not normally transmit a status message for them. -/
abbrev networkReturnsNoStatus : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.8"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.is (hasFault semanticFault) ∧ x.is (passesUntil "7.8") ∧ x.isNot atUe ∧ x.isNot thresholdReached ∧ x.isNot reactionForeseen ∧ x.concerns [comesToAnswer (smName 0xd6) 95, comesToAnswer mmStatusName 95]
  demands x := x.done = false
  respected := { facts := [(hasFault semanticFault, true), (passesUntil "7.8", true), (atUe, false), (thresholdReached, false), (reactionForeseen, false)], deed := comesToAnswer (smName 0xd6) 95, done := false }
  broken := { facts := [(hasFault semanticFault, true), (passesUntil "7.8", true), (atUe, false), (thresholdReached, false), (reactionForeseen, false)], deed := comesToAnswer (smName 0xd6) 95, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkReturnsNoStatus.watch : Watch networkReturnsNoStatus where read := commonAbout [comesToAnswer (smName 0xd6) 95, comesToAnswer mmStatusName 95] isNetwork checksMessage

/-- The AMF performs no semantical or syntactical diagnosis other than presence and length on the EPS NAS message container IE of a REGISTRATION REQUEST. -/
abbrev diagnosesNoContainer : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.5.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot atUe ∧ x.concerns [diagnosesContainer]
  demands x := x.done = false
  respected := { facts := [(atUe, false)], deed := diagnosesContainer, done := false }
  broken := { facts := [(atUe, false)], deed := diagnosesContainer, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def diagnosesNoContainer.watch : Watch diagnosesNoContainer where read := commonAbout [diagnosesContainer] isNetwork checksMessage

/-! ## Information elements -/

/-- The fault, and what the UE does with the IE. -/
def ueIgnoresElementsCases : List StepCase :=
  [([atUe, hasFault unknownIe, passesUntil "7.6"], [], [ignores (ieOf unknownIe)]),
    ([atUe, hasFault outOfSequenceIe, passesUntil "7.6"], [], [ignores (ieOf outOfSequenceIe)]),
    ([atUe, hasFault (inContainer unknownIe), passesUntil "7.6"], [], [ignores (ieOf (inContainer unknownIe))]),
    ([atUe, hasFault (inContainer outOfSequenceIe), passesUntil "7.6"], [], [ignores (ieOf (inContainer outOfSequenceIe))]),
    ([atUe, hasFault incorrectOptional, passesUntil "7.7"], [], [treatsAsAbsent incorrectOptional]),
    ([atUe, hasFault (inContainer incorrectOptional), passesUntil "7.7"], [], [treatsAsAbsent (inContainer incorrectOptional)]),
    ([atUe, hasFault repeatedIe, passesUntil "7.6"], [], [handlesOnly firstOccurrence, ignores laterRepetitions]),
    ([atUe, hasFault specifiedRepetition, passesUntil "7.6"], [], [handlesOnly specifiedRepetitions]),
    ([atUe, hasFault beyondLimit, passesUntil "7.6"], [], [handlesOnly upToLimit, ignores excessRepetitions]),
    ([atUe, hasFault (inContainer repeatedIe), passesUntil "7.6"], [], [handlesOnly firstOccurrence, ignores laterRepetitions]),
    ([atUe, hasFault (inContainer specifiedRepetition), passesUntil "7.6"], [], [handlesOnly specifiedRepetitions]),
    ([atUe, hasFault (inContainer beyondLimit), passesUntil "7.6"], [], [handlesOnly upToLimit, ignores excessRepetitions])]

/-- The UE ignores the IEs with an unknown IEI and the out of sequence IEs that are not encoded as "comprehension required", in a message and in a Type 6 IE container, and treats a syntactically incorrect optional IE as not present. Of an IE that is repeated without a specified repetition, it handles only the first one and ignores the others; of a specified repetition, only the specified ones and, beyond the limit, those that appear first up to the limit. -/
abbrev ueIgnoresElements : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.6.1"⟩, ⟨"24.501", "7.6.2"⟩, ⟨"24.501", "7.6.3"⟩, ⟨"24.501", "7.6.4.1"⟩, ⟨"24.501", "7.6.4.2"⟩, ⟨"24.501", "7.6.4.3"⟩, ⟨"24.501", "7.7.1"⟩, ⟨"24.501", "7.7.3.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase ueIgnoresElementsCases
  demands x := x.done = true
  respected := { facts := [(atUe, true), (hasFault unknownIe, true), (passesUntil "7.6", true)], deed := ignores (ieOf unknownIe), done := true }
  broken := { facts := [(atUe, true), (hasFault unknownIe, true), (passesUntil "7.6", true)], deed := ignores (ieOf unknownIe), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ueIgnoresElements.watch : Watch ueIgnoresElements where read := commonAbout (ueIgnoresElementsCases.flatMap (·.2.2)) isUe checksMessage

/-- The fault, and what the network does with the IE. -/
def networkIgnoresElementsCases : List StepCase :=
  [([hasFault unknownIe, passesUntil "7.6"], [atUe, thresholdReached], [ignores (ieOf unknownIe)]),
    ([hasFault (inContainer unknownIe), passesUntil "7.6"], [atUe, thresholdReached], [ignores (ieOf (inContainer unknownIe))]),
    ([hasFault incorrectOptional, passesUntil "7.7"], [atUe, thresholdReached], [treatsAsAbsent incorrectOptional]),
    ([hasFault (inContainer incorrectOptional), passesUntil "7.7"], [atUe, thresholdReached], [treatsAsAbsent (inContainer incorrectOptional)])]

/-- The network ignores the IEs with an unknown IEI that are not encoded as "comprehension required", and treats a syntactically incorrect optional IE as not present, in a message and in a Type 6 IE container. -/
abbrev networkIgnoresElements : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.6.1"⟩, ⟨"24.501", "7.6.4.1"⟩, ⟨"24.501", "7.7.1"⟩, ⟨"24.501", "7.7.3.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase networkIgnoresElementsCases
  demands x := x.done = true
  respected := { facts := [(hasFault unknownIe, true), (passesUntil "7.6", true), (atUe, false), (thresholdReached, false)], deed := ignores (ieOf unknownIe), done := true }
  broken := { facts := [(hasFault unknownIe, true), (passesUntil "7.6", true), (atUe, false), (thresholdReached, false)], deed := ignores (ieOf unknownIe), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkIgnoresElements.watch : Watch networkIgnoresElements where read := commonAbout (networkIgnoresElementsCases.flatMap (·.2.2)) isNetwork checksMessage

/-- The fault, and what the network does with the IE. -/
def networkShouldIgnoreElementsCases : List StepCase :=
  [([hasFault outOfSequenceIe, passesUntil "7.6"], [atUe, thresholdReached], [ignores (ieOf outOfSequenceIe)]),
    ([hasFault (inContainer outOfSequenceIe), passesUntil "7.6"], [atUe, thresholdReached], [ignores (ieOf (inContainer outOfSequenceIe))]),
    ([hasFault repeatedIe, passesUntil "7.6"], [atUe, thresholdReached], [handlesOnly firstOccurrence, ignores laterRepetitions]),
    ([hasFault specifiedRepetition, passesUntil "7.6"], [atUe, thresholdReached], [handlesOnly specifiedRepetitions]),
    ([hasFault beyondLimit, passesUntil "7.6"], [atUe, thresholdReached], [handlesOnly upToLimit, ignores excessRepetitions]),
    ([hasFault (inContainer repeatedIe), passesUntil "7.6"], [atUe, thresholdReached], [handlesOnly firstOccurrence, ignores laterRepetitions]),
    ([hasFault (inContainer specifiedRepetition), passesUntil "7.6"], [atUe, thresholdReached], [handlesOnly specifiedRepetitions]),
    ([hasFault (inContainer beyondLimit), passesUntil "7.6"], [atUe, thresholdReached], [handlesOnly upToLimit, ignores excessRepetitions])]

/-- For the out of sequence IEs that are not encoded as "comprehension required" and for the repeated IEs, the network should do as the UE. -/
abbrev networkShouldIgnoreElements : Rule (Step checksMessage) where
  sources := [⟨"24.501", "7.6.2"⟩, ⟨"24.501", "7.6.3"⟩, ⟨"24.501", "7.6.4.2"⟩, ⟨"24.501", "7.6.4.3"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.inCase networkShouldIgnoreElementsCases
  demands x := x.done = true
  respected := { facts := [(hasFault outOfSequenceIe, true), (passesUntil "7.6", true), (atUe, false), (thresholdReached, false)], deed := ignores (ieOf outOfSequenceIe), done := true }
  broken := { facts := [(hasFault outOfSequenceIe, true), (passesUntil "7.6", true), (atUe, false), (thresholdReached, false)], deed := ignores (ieOf outOfSequenceIe), done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkShouldIgnoreElements.watch : Watch networkShouldIgnoreElements where read := commonAbout (networkShouldIgnoreElementsCases.flatMap (·.2.2)) isNetwork checksMessage

/-! ## The status message -/

/-- The error detected, and the 5GMM cause of the status message. -/
def mayReportErrorCases : List StepCase :=
  [([typeUnknown], [is5gsm], [comesToAnswer mmStatusName 97]), ([hasFault wrongState], [is5gsm], [comesToAnswer mmStatusName 98]), ([hasFault semanticFault, atUe], [is5gsm], [comesToAnswer mmStatusName 95])]
    ++ mandatoryFaults.map (fun f => ([hasFault f], [is5gsm], [comesToAnswer mmStatusName 96])) ++ conditionalFaults.flatMap fun f => [([hasFault f], [is5gsm], [comesToAnswer mmStatusName 100]), ([hasFault (inContainer f)], [is5gsm], [comesToAnswer mmStatusName 100])]

/-- The UE and the AMF can report in a 5GMM STATUS, at any time, an error detected upon receipt of 5GMM protocol data. For a semantically incorrect message, 7.8 leaves this to the UE. -/
abbrev mayReportError : Rule (Step checksMessage) where
  sources := [⟨"24.501", "5.4.6.1"⟩, ⟨"24.501", "7.8"⟩]
  strength := .may
  actors := ["UE", "AMF"]
  applies x := x.inCase mayReportErrorCases
  demands x := x.done = true
  respected := { facts := [(typeUnknown, true), (is5gsm, false)], deed := comesToAnswer mmStatusName 97, done := true }
  broken := { facts := [(typeUnknown, true), (is5gsm, false)], deed := comesToAnswer mmStatusName 97, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReportError.watch : Watch mayReportError where read := commonOnBoth (mayReportErrorCases.flatMap (·.2.2)) checksMessage

end FiveG.Nas
