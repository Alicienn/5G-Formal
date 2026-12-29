import FiveG.NrIdle.Reading

/-! Reception of system information and of MBS in RRC_IDLE and RRC_INACTIVE (38.304 6.1, 6.2). That NAS is informed of changes in its system information is `nasIsInformedOfChanges`. -/
namespace FiveG.NrIdle
open FiveG.NrRlc (Octets)
open FiveG.Nas
open FiveG.Gtpu (unpack)

/-! ## System information (6.1) -/

/-- The UE monitors the POs as clause 7.1 says to receive System Information change notifications in RRC_IDLE and RRC_INACTIVE. An L2 U2N Remote UE connected with a Parent UE is apart. -/
abbrev monitorsForChanges : Rule (IdleDeed [monitorsPosForChanges]) where
  sources := [⟨"38.304", "6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is rrcIdle ∨ x.is inactive) ∧ ¬ (x.is l2RemoteUe ∧ x.is connectedToParent)
  demands x := x.done = true
  respected := { deed := monitorsPosForChanges, known := [rrcIdle] }
  broken := { deed := monitorsPosForChanges, done := false, known := [rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def monitorsForChanges.watch : Watch monitorsForChanges where read := occasions [monitorsPosForChanges]

/-- An L2 U2N Remote UE in RRC_IDLE or RRC_INACTIVE need not monitor the POs to receive Short Messages when it is connected with a Parent UE. -/
abbrev remoteNeedNotMonitor : Rule (IdleDeed [monitorsPosForChanges]) where
  sources := [⟨"38.304", "6.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := (x.is rrcIdle ∨ x.is inactive) ∧ x.is l2RemoteUe ∧ x.is connectedToParent
  demands x := x.done = false
  respected := { deed := monitorsPosForChanges, done := false, known := [l2RemoteUe, connectedToParent, rrcIdle] }
  broken := { deed := monitorsPosForChanges, known := [l2RemoteUe, connectedToParent, rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def remoteNeedNotMonitor.watch : Watch remoteNeedNotMonitor where read := occasions [monitorsPosForChanges]

/-- When the Short Message notifies system information changes, the UE acquires or re-acquires the concerned system information as 38.331 says. -/
abbrev acquiresWhatChanged : Rule (IdleDeed [acquiresChangedInformation]) where
  sources := [⟨"38.304", "6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is changeNotified
  demands x := x.done = true
  respected := { deed := acquiresChangedInformation, known := [changeNotified] }
  broken := { deed := acquiresChangedInformation, done := false, known := [changeNotified] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acquiresWhatChanged.watch : Watch acquiresWhatChanged where read := occasions [acquiresChangedInformation]

/-- An L2 U2N Remote UE in RRC_IDLE or RRC_INACTIVE does not receive Short Messages from an L2 Parent UE. -/
abbrev noShortMessageOverRelay : Rule (IdleDeed [shortMessageFromParent]) where
  sources := [⟨"38.304", "6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is rrcIdle ∨ x.is inactive) ∧ x.is l2RemoteUe
  demands x := x.done = false
  respected := { deed := shortMessageFromParent, done := false, known := [l2RemoteUe, rrcIdle] }
  broken := { deed := shortMessageFromParent, known := [l2RemoteUe, rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noShortMessageOverRelay.watch : Watch noShortMessageOverRelay where read := occasions [shortMessageFromParent]

/-- When it receives a Short Message, the L2 U2N Relay UE may forward Public Warning System information, such as SIB6, SIB7 and SIB8, to the L2 U2N Remote UE. -/
abbrev relayMayForwardWarnings : Rule (IdleDeed [forwardsWarnings, forwardsOthers]) where
  sources := [⟨"38.304", "6.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.deed = forwardsWarnings ∧ x.is l2RelayUe ∧ (x.is otherShortMessage ∨ x.is changeNotified)
  demands x := x.done = true
  respected := { deed := forwardsWarnings, known := [otherShortMessage, l2RelayUe] }
  broken := { deed := forwardsWarnings, done := false, known := [otherShortMessage, l2RelayUe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayMayForwardWarnings.watch : Watch relayMayForwardWarnings where read := occasions [forwardsWarnings, forwardsOthers]

/-- Because of a Short Message, the L2 U2N Relay UE forwards nothing else than Public Warning System information to the L2 U2N Remote UE. A Short Message that notifies a change of system information is apart: the same clause wants the changed system information to be forwarded. -/
abbrev relayForwardsOnlyWarnings : Rule (IdleDeed [forwardsWarnings, forwardsOthers]) where
  sources := [⟨"38.304", "6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.deed = forwardsOthers ∧ x.is l2RelayUe ∧ x.is otherShortMessage
  demands x := x.done = false
  respected := { deed := forwardsOthers, done := false, known := [otherShortMessage, l2RelayUe] }
  broken := { deed := forwardsOthers, known := [otherShortMessage, l2RelayUe] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayForwardsOnlyWarnings.watch : Watch relayForwardsOnlyWarnings where read := occasions [forwardsWarnings, forwardsOthers]

/-- When system information changes, the L2 U2N Remote UE relies on the L2 U2N Relay UE or L2 Last U2N Relay UE to acquire and forward it when in RRC_IDLE or RRC_INACTIVE, and on the network to receive it when in RRC_CONNECTED. -/
abbrev remoteReliesOnOthers : Rule (IdleDeed [reliesOnRelay, reliesOnNetwork]) where
  sources := [⟨"38.304", "6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is systemInformationChanges ∧ x.is l2RemoteUe ∧ ((x.deed = reliesOnRelay ∧ (x.is rrcIdle ∨ x.is inactive)) ∨ (x.deed = reliesOnNetwork ∧ x.is rrcConnected))
  demands x := x.done = true
  respected := { deed := reliesOnRelay, known := [systemInformationChanges, l2RemoteUe, inactive] }
  broken := { deed := reliesOnRelay, done := false, known := [systemInformationChanges, l2RemoteUe, inactive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def remoteReliesOnOthers.watch : Watch remoteReliesOnOthers where read := occasions [reliesOnRelay, reliesOnNetwork]

/-- When system information changes, the L2 U2N Relay UE or L2 Last U2N Relay UE on which an L2 U2N Remote UE in RRC_IDLE or RRC_INACTIVE relies acquires or re-acquires the concerned system information and forwards it. -/
abbrev relayActsForRemote : Rule (IdleDeed [acquiresForRemote, forwardsChanged]) where
  sources := [⟨"38.304", "6.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is systemInformationChanges ∧ (x.is l2RelayUe ∨ x.is l2LastRelayUe) ∧ x.is servesRemote
  demands x := x.done = true
  respected := { deed := forwardsChanged, known := [systemInformationChanges, l2LastRelayUe, servesRemote] }
  broken := { deed := forwardsChanged, done := false, known := [systemInformationChanges, l2LastRelayUe, servesRemote] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayActsForRemote.watch : Watch relayActsForRemote where read := occasions [acquiresForRemote, forwardsChanged]

/-- When system information changes, the L2 Intermediate U2N Relay UE in RRC_IDLE or RRC_INACTIVE may rely on its L2 Parent U2N Relay UE, or, if in coverage, on direct reception on the Uu interface, to acquire what it forwards to the L2 U2N Remote UE. -/
abbrev intermediateRelayMayRely : Rule (IdleDeed [reliesOnParent, reliesOnUu]) where
  sources := [⟨"38.304", "6.1"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is systemInformationChanges ∧ x.is l2IntermediateRelayUe ∧ (x.is rrcIdle ∨ x.is inactive) ∧ (x.deed = reliesOnParent ∨ x.is inUuCoverage)
  demands x := x.done = true
  respected := { deed := reliesOnParent, known := [systemInformationChanges, l2IntermediateRelayUe, rrcIdle] }
  broken := { deed := reliesOnParent, done := false, known := [systemInformationChanges, l2IntermediateRelayUe, rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def intermediateRelayMayRely.watch : Watch intermediateRelayMayRely where read := occasions [reliesOnParent, reliesOnUu]

/-! ## MBS (6.2) -/

/-- A UE that receives MBS broadcast services, or is interested to, applies the MCCH information acquisition procedure of 38.331. -/
abbrev broadcastMcchAcquired : Rule (IdleDeed [mcchAcquisition]) where
  sources := [⟨"38.304", "6.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is wantsMbs ∨ x.is interestedInBroadcast
  demands x := x.done = true
  respected := { deed := mcchAcquisition, known := [interestedInBroadcast] }
  broken := { deed := mcchAcquisition, done := false, known := [interestedInBroadcast] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastMcchAcquired.watch : Watch broadcastMcchAcquired where read := occasions [mcchAcquisition]

/-- A UE interested to receive MBS broadcast services identifies by the MCCH information whether a service of interest is started or ongoing. It then receives the MTCH, with the Broadcast MRB establishment procedure of 38.331 and the DL-SCH reception and MBS broadcast DRX procedure of 38.321. -/
abbrev broadcastServiceReceived : Rule (IdleDeed [identifiesBroadcastService, broadcastMrbEstablishment, broadcastReception]) where
  sources := [⟨"38.304", "6.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is interestedInBroadcast ∧ (x.deed = identifiesBroadcastService ∨ x.is broadcastServiceRuns)
  demands x := x.done = true
  respected := { deed := broadcastReception, known := [interestedInBroadcast, broadcastServiceRuns] }
  broken := { deed := broadcastReception, done := false, known := [interestedInBroadcast, broadcastServiceRuns] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def broadcastServiceReceived.watch : Watch broadcastServiceReceived where read := occasions [identifiesBroadcastService, broadcastMrbEstablishment, broadcastReception]

/-- A UE that has joined a multicast session and is configured to receive MBS multicast services in RRC_INACTIVE applies the multicast MCCH information acquisition procedure of 38.331 when it is in RRC_INACTIVE and the multicast MCCH is configured in the cell. -/
abbrev multicastMcchAcquired : Rule (IdleDeed [multicastMcchAcquisition]) where
  sources := [⟨"38.304", "6.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is joinedMulticast ∧ x.is multicastInInactive ∧ x.is inactive ∧ x.is multicastMcchConfigured
  demands x := x.done = true
  respected := { deed := multicastMcchAcquisition, known := [joinedMulticast, multicastInInactive, multicastMcchConfigured, inactive] }
  broken := { deed := multicastMcchAcquisition, done := false, known := [joinedMulticast, multicastInInactive, multicastMcchConfigured, inactive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastMcchAcquired.watch : Watch multicastMcchAcquired where read := occasions [multicastMcchAcquisition]

/-- Such a UE identifies whether a session is active by the indication in RRCRelease, by the multicast MCCH information or by the group notification in a paging message, and by nothing else. -/
abbrev multicastSessionIdentified : Rule (IdleDeed [identifiesMulticastSession]) where
  sources := [⟨"38.304", "6.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is joinedMulticast ∧ x.is multicastInInactive ∧ x.is inactive
  demands x := x.done = true ↔ (x.is multicastInRelease ∨ x.is multicastInMcch ∨ x.is multicastInPaging)
  respected := { deed := identifiesMulticastSession, known := [multicastInPaging, joinedMulticast, multicastInInactive, inactive] }
  broken := { deed := identifiesMulticastSession, done := false, known := [multicastInPaging, joinedMulticast, multicastInInactive, inactive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastSessionIdentified.watch : Watch multicastSessionIdentified where read := occasions [identifiesMulticastSession]

/-- Such a UE receives the multicast MTCH of an active session in RRC_INACTIVE, with the multicast MRB configuration procedure of 38.331 and the DL-SCH reception and MBS multicast DRX procedure of 38.321. -/
abbrev multicastReceived : Rule (IdleDeed [multicastMrbConfiguration, multicastReception]) where
  sources := [⟨"38.304", "6.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is joinedMulticast ∧ x.is multicastInInactive ∧ x.is inactive ∧ x.is multicastSessionActive
  demands x := x.done = true
  respected := { deed := multicastMrbConfiguration, known := [joinedMulticast, multicastInInactive, multicastSessionActive, inactive] }
  broken := { deed := multicastMrbConfiguration, done := false, known := [joinedMulticast, multicastInInactive, multicastSessionActive, inactive] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multicastReceived.watch : Watch multicastReceived where read := occasions [multicastMrbConfiguration, multicastReception]

/-- A UE that has joined a multicast session and is in RRC_IDLE or RRC_INACTIVE applies the reception of the paging message procedure of 38.331 when it expects MBS group notification as 38.300 16.10.5.2 says. -/
abbrev groupNotificationExpected : Rule (IdleDeed [pagingMessageReception]) where
  sources := [⟨"38.304", "6.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is joinedMulticast ∧ (x.is rrcIdle ∨ x.is inactive) ∧ x.is expectsGroupNotification
  demands x := x.done = true
  respected := { deed := pagingMessageReception, known := [joinedMulticast, expectsGroupNotification, rrcIdle] }
  broken := { deed := pagingMessageReception, done := false, known := [joinedMulticast, expectsGroupNotification, rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def groupNotificationExpected.watch : Watch groupNotificationExpected where read := occasions [pagingMessageReception]

/-- When upper layers provide an MBS start time or scheduled activation times and the UE has joined the session indicated by the TMGI, the UE in RRC_IDLE or RRC_INACTIVE monitors paging as clause 7.1 says with the TMGI during these times. -/
abbrev pagingWithTmgi : Rule (IdleDeed [monitorsPagingWithTmgi]) where
  sources := [⟨"38.304", "6.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is mbsTimesProvided ∧ x.is joinedMulticast ∧ (x.is rrcIdle ∨ x.is inactive) ∧ x.is duringMbsTimes
  demands x := x.done = true
  respected := { deed := monitorsPagingWithTmgi, known := [mbsTimesProvided, joinedMulticast, duringMbsTimes, rrcIdle] }
  broken := { deed := monitorsPagingWithTmgi, done := false, known := [mbsTimesProvided, joinedMulticast, duringMbsTimes, rrcIdle] }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def pagingWithTmgi.watch : Watch pagingWithTmgi where read := occasions [monitorsPagingWithTmgi]

/-- One UE for each situation that puts a rule above at work, in the order of the rules. -/
def broadcastScenario : List Event :=
  story 1 "ue 1" [(.fact, isUe), (.fact, rrcIdle), (.deed, monitorsPosForChanges)] ++
  story 4 "ue 2" [(.fact, isUe), (.fact, l2RemoteUe), (.fact, connectedToParent), (.fact, rrcIdle), (.omission, monitorsPosForChanges)] ++
  story 9 "ue 3" [(.fact, isUe), (.cause, changeNotified), (.deed, acquiresChangedInformation)] ++
  story 12 "ue 4" [(.fact, isUe), (.fact, l2RemoteUe), (.fact, rrcIdle), (.omission, shortMessageFromParent)] ++
  story 16 "ue 5" [(.fact, isUe), (.fact, l2RelayUe), (.cause, otherShortMessage), (.deed, forwardsWarnings)] ++
  story 20 "ue 6" [(.fact, isUe), (.fact, l2RelayUe), (.cause, otherShortMessage), (.omission, forwardsOthers)] ++
  story 24 "ue 7" [(.fact, isUe), (.fact, l2RemoteUe), (.fact, inactive), (.cause, systemInformationChanges), (.deed, reliesOnRelay)] ++
  story 29 "ue 8" [(.fact, isUe), (.fact, l2LastRelayUe), (.fact, servesRemote), (.cause, systemInformationChanges), (.deed, forwardsChanged)] ++
  story 34 "ue 9" [(.fact, isUe), (.fact, l2IntermediateRelayUe), (.fact, rrcIdle), (.cause, systemInformationChanges), (.deed, reliesOnParent)] ++
  story 39 "ue 10" [(.fact, isUe), (.fact, interestedInBroadcast), (.deed, mcchAcquisition)] ++
  story 42 "ue 11" [(.fact, isUe), (.fact, interestedInBroadcast), (.fact, broadcastServiceRuns), (.deed, broadcastReception)] ++
  story 46 "ue 12" [(.fact, isUe), (.fact, joinedMulticast), (.fact, multicastInInactive), (.fact, multicastMcchConfigured), (.fact, inactive), (.deed, multicastMcchAcquisition)] ++
  story 52 "ue 13" [(.fact, isUe), (.fact, joinedMulticast), (.fact, multicastInInactive), (.fact, inactive), (.cause, multicastInPaging), (.deed, identifiesMulticastSession)] ++
  story 58 "ue 14" [(.fact, isUe), (.fact, joinedMulticast), (.fact, multicastInInactive), (.fact, multicastSessionActive), (.fact, inactive), (.deed, multicastMrbConfiguration)] ++
  story 64 "ue 15" [(.fact, isUe), (.fact, joinedMulticast), (.fact, expectsGroupNotification), (.fact, rrcIdle), (.deed, pagingMessageReception)] ++
  story 69 "ue 16" [(.fact, isUe), (.fact, mbsTimesProvided), (.fact, joinedMulticast), (.fact, duringMbsTimes), (.fact, rrcIdle), (.deed, monitorsPagingWithTmgi)]

def broadcastSubject : Subject where
  title := "38.304: reception of system information and MBS"
  members := [⟨monitorsForChanges.watch⟩, ⟨remoteNeedNotMonitor.watch⟩, ⟨acquiresWhatChanged.watch⟩, ⟨noShortMessageOverRelay.watch⟩,
    ⟨relayMayForwardWarnings.watch⟩, ⟨relayForwardsOnlyWarnings.watch⟩, ⟨remoteReliesOnOthers.watch⟩, ⟨relayActsForRemote.watch⟩,
    ⟨intermediateRelayMayRely.watch⟩, ⟨broadcastMcchAcquired.watch⟩, ⟨broadcastServiceReceived.watch⟩, ⟨multicastMcchAcquired.watch⟩,
    ⟨multicastSessionIdentified.watch⟩, ⟨multicastReceived.watch⟩, ⟨groupNotificationExpected.watch⟩, ⟨pagingWithTmgi.watch⟩]
  scenario := broadcastScenario
  together := Or.inr (by decide +kernel)

end FiveG.NrIdle
