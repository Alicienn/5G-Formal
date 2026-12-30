import FiveG.Pfcp.Multicast

/-! The delivery of multicast MBS data to PDU sessions over N4: 29.244 5.34.3. -/
namespace FiveG.Pfcp
open FiveG.NrRlc (Octets octets)

/-! ## 5.34.3.2 Associating a PDU session -/

/-- To associate a PDU session with a multicast MBS session, also in a combined UPF and MB-UPF, the SMF sends an MBS Session N4 Control Information with the MBS Session Identifier, the Area Session ID for a location dependent service, and, with multicast transport over N19mb, the Multicast Transport Information for the first PDU session of the UPF. -/
abbrev multicastSessionIsNamed : Rule (GoalSeen [.multicastAssociated]) where
  sources := [⟨"29.244", "5.34.3.2"⟩, ⟨"29.244", "5.34.3.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := (x.request.inside 310).has 305 = true ∧ (x.request.inside 310).has 314 = x.wishes 3 ∧ (x.wishes 1 = true ∧ x.wishes 2 = true → (x.request.inside 310).has 306 = true) ∧ (x.wishes 1 = false → (x.request.inside 310).has 306 = false)
  respected := wished .multicastAssociated [1] [3] [group 310 [ie 305 [1, 1], ie 306 [1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]]
  broken := wished .multicastAssociated [1] [7] [group 310 [ie 305 [1, 1], ie 306 [1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastSessionIsNamed.watch : Watch multicastSessionIsNamed where read := observe (goalsSeen [.multicastAssociated])

/-- The new downlink PDRs, or their Traffic Endpoint, have the MBS Session Identifier and, for a location dependent service, the Area Session ID; with unicast transport over N19mb, the F-TEID of the tunnel that the SMF knows, or else one with CHOOSE. They have no Local Ingress Tunnel and no IP Multicast Addressing Info, which only the session with the MB-UPF has. -/
abbrev multicastPdrsHaveTheirEntry : Rule (GoalSeen [.multicastAssociated]) where
  sources := [⟨"29.244", "5.34.3.2"⟩, ⟨"29.244", "5.34.3.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachDownlink (fun p => let d := detection x.after p; d.has 305 && d.has 314 == x.wishes 3 && !d.has 308 && !d.has 188 && if x.wishes 1 then !d.has 21 else d.has 21 && d.bit 21 3 == !x.wishes 4) = true
  respected := wished .multicastAssociated [1] [3] [group 310 [ie 305 [1, 1], ie 306 [1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]]
  broken := wished .multicastAssociated [1] [14] [group 310 [ie 305 [1, 1], ie 314 [0, 1]], pdr 1 9 [fromSide 1, ie 305 [1, 1], ie 314 [0, 1], ie 21 [5]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastPdrsHaveTheirEntry.watch : Watch multicastPdrsHaveTheirEntry where read := observe (goalsSeen [.multicastAssociated])

/-- The SMF may give the Multicast Transport Information also when other PDU sessions of the UPF are already associated with the MBS session. -/
abbrev transportMayBeGivenAgain : Rule (GoalSeen [.multicastAssociated]) where
  sources := [⟨"29.244", "5.34.3.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies x := x.wishes 1 = true ∧ x.wishes 2 = false
  demands x := (x.request.inside 310).has 306 = true
  respected := wished .multicastAssociated [1] [1] [group 310 [ie 305 [1, 1], ie 306 [1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]]
  broken := wished .multicastAssociated [1] [1] [group 310 [ie 305 [1, 1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportMayBeGivenAgain.watch : Watch transportMayBeGivenAgain where read := observe (goalsSeen [.multicastAssociated])

/-- The SMF may associate the new PDRs with a FAR that forwards the data to the terminal over the downlink tunnel, or, to go on receiving the data without delivering them, with a FAR that drops them. -/
abbrev multicastMayBeForwardedOrSuspended : Rule (GoalSeen [.multicastToTerminal, .multicastSuspended]) where
  sources := [⟨"29.244", "5.34.3.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.eachDownlink (fun p => (detection x.after p).has 305 && (farsOf x.after p).any fun f => if x.goal = .multicastToTerminal then acts f 1 2 && (forwardingOf f).has 84 else acts f 1 1) = true
  respected := wished .multicastToTerminal [1] [3] [group 310 [ie 305 [1, 1], ie 306 [1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]]
  broken := wished .multicastSuspended [1] [3] [group 310 [ie 305 [1, 1], ie 306 [1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastMayBeForwardedOrSuspended.watch : Watch multicastMayBeForwardedOrSuspended where read := observe (goalsSeen [.multicastToTerminal, .multicastSuspended])

/-- The SMF may provision several downlink PDRs for an MBS session, with different QERs for its multicast QoS flows; and it may change the QFI of a flow, with a PDR that detects the QFI of the multicast QoS flow and a QER with the QFI of the associated flow. -/
abbrev multicastFlowsMayDiffer : Rule (GoalSeen [.multicastFlows, .multicastFlowRenamed]) where
  sources := [⟨"29.244", "5.34.3.2"⟩]
  strength := .may
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := if x.goal = .multicastFlows then 2 ≤ x.ids.length ∧ x.eachDownlink (fun p => (detection x.after p).has 305 && p.elements.has 109) = true ∧ someTwo (fun (a b : Octets) => a != b) (x.ids.filterMap fun i => (x.pdrOf i).bind (·.elements.first 109)) = true else x.eachDownlink (fun p => (detection x.after p).first 124 == some (x.value.take 1) && (qersOf x.after p).any fun q => q.elements.first 124 == some (x.value.drop 1)) = true
  respected := wished .multicastFlowRenamed [1] [5, 7] [pdr 1 9 [fromSide 1, ie 305 [1, 1], ie 124 [5]] [farId 1, qerId 1], far 1 2, qer 1 [ie 124 [7]]]
  broken := wished .multicastFlowRenamed [1] [5, 8] [pdr 1 9 [fromSide 1, ie 305 [1, 1], ie 124 [5]] [farId 1, qerId 1], far 1 2, qer 1 [ie 124 [7]]]
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastFlowsMayDiffer.watch : Watch multicastFlowsMayDiffer where read := observe (goalsSeen [.multicastFlows, .multicastFlowRenamed])

/-! ## 5.34.3.2 Leaving, deactivation, activation and restoration -/

/-- When a PDU session leaves an MBS session, or this one is deactivated, the SMF removes the downlink PDRs that received its data; if it wants the UPF to go on receiving them, it associates these PDRs with a FAR that drops the packets. -/
abbrev multicastPdrsAreRemovedOrDrop : Rule (GoalSeen [.multicastLeft]) where
  sources := [⟨"29.244", "5.34.3.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = false ∧ x.ids ≠ [] ∧ if x.value = [1] then x.eachFar (acts · 1 1) = true else x.ids.all (fun i => (x.pdrOf i).isNone) = true
  respected := wished .multicastLeft [1] [0] [group 310 [ie 305 [1, 1], ie 306 [1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]] (some [group 15 [pdrId 1]])
  broken := wished .multicastLeft [1] [1] [group 310 [ie 305 [1, 1], ie 306 [1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]] (some [])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastPdrsAreRemovedOrDrop.watch : Watch multicastPdrsAreRemovedOrDrop where read := observe (goalsSeen [.multicastLeft])

/-- When the MBS session is activated again, the SMF associates the PDRs that it had kept with the FAR that forwards packets to the downlink tunnel. -/
abbrev keptPdrsForwardAgain : Rule (GoalSeen [.multicastResumed]) where
  sources := [⟨"29.244", "5.34.3.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = false ∧ x.eachFar (fun f => acts f 1 2 && (forwardingOf f).has 84) = true
  respected := wished .multicastResumed [1] [] [pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 1 [group 4 [towards 0, headerTo 1]]] (some [group 10 [farId 1, ie 44 [2, 0]]])
  broken := wished .multicastResumed [1] [] [pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 1 [group 4 [towards 0, headerTo 1]]] (some [])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keptPdrsForwardAgain.watch : Watch keptPdrsForwardAgain where read := observe (goalsSeen [.multicastResumed])

/-- When an MB-UPF is replaced after a failure, the SMF sends the new low layer multicast address and the common TEID in the MBS Session N4 Control Information of a PFCP Session Modification Request, with the MBS Session Identifier and, for a location dependent service, the Area Session ID. -/
abbrev newTransportIsGiven : Rule (GoalSeen [.multicastSourceReplaced]) where
  sources := [⟨"29.244", "5.34.3.2"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies _ := True
  demands x := x.establishes = false ∧ (x.request.inside 310).has 305 = true ∧ (x.request.inside 310).has 314 = x.wishes 1 ∧ (x.request.inside 310).first 306 = some (x.value.drop 1)
  respected := wished .multicastSourceReplaced [] [0, 7, 8] [group 310 [ie 305 [1, 1], ie 306 [1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]] (some [group 310 [ie 305 [1, 1], ie 306 [7, 8]]])
  broken := wished .multicastSourceReplaced [] [0, 7, 8] [group 310 [ie 305 [1, 1], ie 306 [1]], pdr 1 9 [fromSide 1, ie 305 [1, 1]] [farId 1], far 1 2 [group 4 [towards 0, headerTo 1]]] (some [group 310 [ie 305 [1, 1]]])
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newTransportIsGiven.watch : Watch newTransportIsGiven where read := observe (goalsSeen [.multicastSourceReplaced])

/-! ## 5.34.3.1, 5.34.3.2 What the UPF does -/

/-- What the rule below is about, and when. -/
def upfReceivesOneCopy.table : List (RuleDeed × List Circumstance) := [(.allocatesOneMbsTunnel, [.n19mbUnicast]), (.joinsTheMulticastGroup, [.n19mbMulticast]), (.givesTheTunnelItHas, [.n19mbUnicast, .tunnelExists]), (.distributesToTheSessions, [.mbsDataArrives]), (.keepsTheMbsSequence, [.mbsDataArrives]), (.forgetsTheMbsSession, [.multicastPdrsGone]), (.joinsTheMulticastGroup, [.newTransport]), (.leavesTheOldGroup, [.newTransport])]
/-- The UPF receives one copy of the data of an MBS session: over one N19mb tunnel, the same for all PDU sessions, or as a member of the multicast group. It replicates the packets to all the associated PFCP sessions and leaves their sequence number unchanged. With a new transport address it joins the new group and leaves the old one. A PFCP session from which all the PDRs for the data were removed is no longer associated. -/
abbrev upfReceivesOneCopy : Rule (Handling [.allocatesOneMbsTunnel, .joinsTheMulticastGroup, .givesTheTunnelItHas, .distributesToTheSessions, .keepsTheMbsSequence, .forgetsTheMbsSession, .leavesTheOldGroup]) where
  sources := [⟨"29.244", "5.34.3.1"⟩, ⟨"29.244", "5.34.3.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.due upfReceivesOneCopy.table = true
  demands x := x.done = true
  respected := ⟨.allocatesOneMbsTunnel, [.n19mbUnicast], true⟩
  broken := ⟨.leavesTheOldGroup, [.newTransport], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def upfReceivesOneCopy.watch : Watch upfReceivesOneCopy where read := observe (handlings [.allocatesOneMbsTunnel, .joinsTheMulticastGroup, .givesTheTunnelItHas, .distributesToTheSessions, .keepsTheMbsSequence, .forgetsTheMbsSession, .leavesTheOldGroup])

/-- When the SMF asks for an N19mb tunnel, the UPF returns it in the MBS Session N4 Information of its response. -/
abbrev mbsTunnelIsReturned : Rule SessionAccepted where
  sources := [⟨"29.244", "5.34.3.2"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := ∃ o ∈ x.request.contents 1, ((elementsOf o).inside 2).has 305 = true ∧ ((elementsOf o).inside 2).bit 21 3 = true
  demands x := (x.answer.inside 311).has 21 = true
  respected := { request := [(1, group 2 [fromSide 1, ie 305 [1, 1], ie 21 [5]])], answer := [(19, [1]), (311, fteidIs 4 ++ ie 312 [1])] }
  broken := { request := [(1, group 2 [fromSide 1, ie 305 [1, 1], ie 21 [5]])], answer := [(19, [1])] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsTunnelIsReturned.watch : Watch mbsTunnelIsReturned where read := observe sessionsAccepted



/-- When a UPF sets each flag, and when it does not. -/
def mbsFlagIsSet : List (RuleDeed × List Circumstance) := [(.setsNn19dt, [.tunnelNew]), (.setsJmti, [.joinedWithTransport]), (.setsN19dtr, [.lastSessionOfTheTunnel])]
def mbsFlagIsNotSet : List (RuleDeed × List Circumstance) := [(.setsNn19dt, [.tunnelOld]), (.setsJmti, [.notJoined]), (.setsN19dtr, [.otherSessionsOfTheTunnel])]

/-- The UPF says in its response, with NN19DT, that the N19mb tunnel is new; with JMTI, that it has joined the multicast tree; and with N19DTR, in a Modification or Deletion Response, that the tunnel is to be removed because its last PFCP session has gone. It leaves the flag at 0 when the tunnel existed before, when it has not joined the tree, or while the tunnel still serves another session. -/
abbrev mbsFlagsTellTheTunnel : Rule (Handling [.setsNn19dt, .setsJmti, .setsN19dtr]) where
  sources := [⟨"29.244", "5.34.3.2"⟩, ⟨"29.244", "7.5.3.1"⟩]
  strength := .must
  actors := ["UPF", "UP function"]
  applies x := x.due mbsFlagIsSet = true ∨ x.due mbsFlagIsNotSet = true
  demands x := x.done = x.due mbsFlagIsSet
  respected := ⟨.setsNn19dt, [.tunnelNew], true⟩
  broken := ⟨.setsNn19dt, [.tunnelOld], true⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsFlagsTellTheTunnel.watch : Watch mbsFlagsTellTheTunnel where read := observe (handlings [.setsNn19dt, .setsJmti, .setsN19dtr])

/-- What the rule below is about, and when. -/
def smfFollowsTheMbsFlags.table : List (RuleDeed × List Circumstance) := [(.takesTheTunnelAsOld, [.nn19dtMissing]), (.hasTheCopiesStopped, [.removalTold]), (.hasTheCopiesStarted, [.combinedTellsNewTunnel])]
/-- Without NN19DT, the SMF assumes that the tunnel existed before its request. With N19DTR, it asks the MB-SMF to have the copies to this tunnel stopped. When a combined UPF and MB-UPF says that the tunnel is new, it asks the MB-SMF to have the data sent there, as if the two were apart. -/
abbrev smfFollowsTheMbsFlags : Rule (Handling [.takesTheTunnelAsOld, .hasTheCopiesStopped, .hasTheCopiesStarted]) where
  sources := [⟨"29.244", "5.34.3.2"⟩, ⟨"29.244", "5.34.3.3"⟩]
  strength := .must
  actors := ["SMF", "CP function"]
  applies x := x.due smfFollowsTheMbsFlags.table = true
  demands x := x.done = true
  respected := ⟨.takesTheTunnelAsOld, [.nn19dtMissing], true⟩
  broken := ⟨.hasTheCopiesStarted, [.combinedTellsNewTunnel], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfFollowsTheMbsFlags.watch : Watch smfFollowsTheMbsFlags where read := observe (handlings [.takesTheTunnelAsOld, .hasTheCopiesStopped, .hasTheCopiesStarted])

/-! ## 5.34.3.3 Combined UPF and MB-UPF -/

/-- What the rule below is about, and when. -/
def combinedMbUpfMayChoose.table : List (RuleDeed × List Circumstance) := [(.findsItsMbsSession, [.combinedMbUpf]), (.choosesTunnelOrGroup, [.combinedMbUpf])]
/-- A combined UPF and MB-UPF may find out by the PFCP session of the MBS session that it serves it itself, and it is free to allocate a tunnel or to say that it has joined the multicast group. -/
abbrev combinedMbUpfMayChoose : Rule (Handling [.findsItsMbsSession, .choosesTunnelOrGroup]) where
  sources := [⟨"29.244", "5.34.3.3"⟩]
  strength := .may
  actors := ["UPF", "UP function"]
  applies x := x.due combinedMbUpfMayChoose.table = true
  demands x := x.done = true
  respected := ⟨.findsItsMbsSession, [.combinedMbUpf], true⟩
  broken := ⟨.choosesTunnelOrGroup, [.combinedMbUpf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def combinedMbUpfMayChoose.watch : Watch combinedMbUpfMayChoose where read := observe (handlings [.findsItsMbsSession, .choosesTunnelOrGroup])

/-- With a combined UPF and MB-UPF, the SMF instructs and the UPF responds as if they were not combined. -/
abbrev combinedActsAsIfApart : Rule (Handling [.actsAsIfApart]) where
  sources := [⟨"29.244", "5.34.3.3"⟩]
  strength := .must
  actors := ["SMF", "UPF", "CP function", "UP function"]
  applies x := .combinedMbUpf ∈ x.known
  demands x := x.done = true
  respected := ⟨.actsAsIfApart, [.combinedMbUpf], true⟩
  broken := ⟨.actsAsIfApart, [.combinedMbUpf], false⟩
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def combinedActsAsIfApart.watch : Watch combinedActsAsIfApart where read := observe (handlings [.actsAsIfApart])

end FiveG.Pfcp
