import FiveG.Nas.Session.Vocabulary

/-! The interaction of the 5GSM entities with the upper layers, 3GPP PS data off and multi-homed IPv6 PDU sessions (24.501 6.2.9 to 6.2.11). -/
namespace FiveG.Nas

def givesNewSessionAttributesCases : List StepCase :=
  [([], [], [indicatesAttributes])]

/-- Each 5GSM entity of the UE, a ProSe layer-3 relay included, gives the upper layers the attributes of a new PDU session, such as its identity, SSC mode, S-NSSAI, DNN, type, access type and PDU address. -/
abbrev givesNewSessionAttributes : Rule (Step sessionEstablished) where
  sources := [⟨"24.501", "6.2.9.2"⟩, ⟨"24.501", "6.2.9.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesNewSessionAttributesCases
  demands x := x.done = true
  respected := { facts := [], deed := indicatesAttributes, done := true }
  broken := { facts := [], deed := indicatesAttributes, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesNewSessionAttributes.watch : Watch givesNewSessionAttributes where read := fun es => onlyAbout (givesNewSessionAttributesCases.flatMap (·.2.2)) (ueSteps sessionEstablished .whole es)

def givesReleasedSessionIdCases : List StepCase :=
  [([], [], [informsReleasedId])]

/-- The 5GSM entity of a released PDU session gives its identity to the upper layers. -/
abbrev givesReleasedSessionId : Rule (Step sessionReleased) where
  sources := [⟨"24.501", "6.2.9.2"⟩, ⟨"24.501", "6.2.9.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesReleasedSessionIdCases
  demands x := x.done = true
  respected := { facts := [], deed := informsReleasedId, done := true }
  broken := { facts := [], deed := informsReleasedId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesReleasedSessionId.watch : Watch givesReleasedSessionId where read := fun es => onlyAbout (givesReleasedSessionIdCases.flatMap (·.2.2)) (ueSteps sessionReleased .whole es)

def urspMayAskSessionsCases : List StepCase :=
  [([], [], [asksEstablishment, asksSmRelease, asksBoth])]

/-- For the URSP, the upper layers may ask a 5GSM entity to establish a PDU session with some attributes, to release one, or both. -/
abbrev urspMayAskSessions : Rule (Step appliesUrsp) where
  sources := [⟨"24.501", "6.2.9.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase urspMayAskSessionsCases
  demands x := x.done = true
  respected := { facts := [], deed := asksEstablishment, done := true }
  broken := { facts := [], deed := asksEstablishment, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urspMayAskSessions.watch : Watch urspMayAskSessions where read := fun es => onlyAbout (urspMayAskSessionsCases.flatMap (·.2.2)) (ueSteps appliesUrsp .whole es)

def prosepMayAskSessionsCases : List StepCase :=
  [([relayUe], [], [asksEstablishment, asksSmRelease, asksBoth])]

/-- For the ProSeP, the upper layers of a ProSe layer-3 relay may ask its 5GSM entity the same. -/
abbrev prosepMayAskSessions : Rule (Step appliesProsep) where
  sources := [⟨"24.501", "6.2.9.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase prosepMayAskSessionsCases
  demands x := x.done = true
  respected := { facts := [(relayUe, true)], deed := asksEstablishment, done := true }
  broken := { facts := [(relayUe, true)], deed := asksEstablishment, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def prosepMayAskSessions.watch : Watch prosepMayAskSessions where read := fun es => onlyAbout (prosepMayAskSessionsCases.flatMap (·.2.2)) (ueSteps appliesProsep .whole es)

def choosesExemptListWhereItIsCases : List StepCase :=
  [([supportsDataOff, inHomePlmn], [snpnMode], [uses homeList]),
   ([supportsDataOff, hasVisitedList], [snpnMode, inHomePlmn], [uses visitedList]),
   ([supportsDataOff], [snpnMode, inHomePlmn, hasVisitedList], [uses homeList]),
   ([supportsDataOff, snpnMode, inSubscribedSnpn], [], [uses subscribedList]),
   ([supportsDataOff, snpnMode, hasEntryList], [inSubscribedSnpn, usesPlmnSubscription], [uses entryList]),
   ([supportsDataOff, snpnMode], [inSubscribedSnpn, usesPlmnSubscription, hasEntryList], [uses subscribedList]),
   ([supportsDataOff, snpnMode, usesPlmnSubscription], [inSubscribedSnpn], [uses plmnSubscriptionList])]

/-- The UE uses the exempt list for its HPLMN or EHPLMN there; in a VPLMN, the one for the VPLMN, or the one for the home network if no other is configured; in its subscribed SNPN, the one for it; in a non-subscribed SNPN, the one of the selected entry for it, or the one for the subscribed SNPN if no other is configured, or with a PLMN subscription the one of this subscription. -/
abbrev choosesExemptListWhereItIs : Rule (Step choosesExemptList) where
  sources := [⟨"24.501", "6.2.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase choosesExemptListWhereItIsCases
  demands x := x.done = true
  respected := { facts := [(supportsDataOff, true), (inHomePlmn, true), (snpnMode, false)], deed := uses homeList, done := true }
  broken := { facts := [(supportsDataOff, true), (inHomePlmn, true), (snpnMode, false)], deed := uses homeList, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def choosesExemptListWhereItIs.watch : Watch choosesExemptListWhereItIs where read := fun es => onlyAbout (choosesExemptListWhereItIsCases.flatMap (·.2.2)) (ueSteps choosesExemptList .whole es)

def givesDataOffStatusInRequestsCases : List StepCase :=
  [([supportsDataOff, buildsEstablishment], [forTransferTo3gpp, forMaOtherAccess], [givesDataOffStatus]),
   ([supportsDataOff], [buildsEstablishment], [givesDataOffStatus]),
   ([supportsDataOff, buildsEstablishment, forTransferTo3gpp, dataOffChanged], [], [givesDataOffStatus]),
   ([supportsDataOff, buildsEstablishment, forMaOtherAccess, dataOffChanged], [], [givesDataOffStatus])]

/-- A UE that supports 3GPP PS data off gives its status in the Extended protocol configuration options of a PDU session establishment or modification request, whatever the access; for an establishment that moves a PDU session from non-3GPP access to 3GPP access, or adds user plane resources on the other access of an MA PDU session, only if the status changed since it last gave it. -/
abbrev givesDataOffStatusInRequests : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.2.10"⟩, ⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesDataOffStatusInRequestsCases
  demands x := x.done = true
  respected := { facts := [(supportsDataOff, true), (buildsEstablishment, true), (forTransferTo3gpp, false), (forMaOtherAccess, false)], deed := givesDataOffStatus, done := true }
  broken := { facts := [(supportsDataOff, true), (buildsEstablishment, true), (forTransferTo3gpp, false), (forMaOtherAccess, false)], deed := givesDataOffStatus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesDataOffStatusInRequests.watch : Watch givesDataOffStatusInRequests where read := fun es => onlyAbout (givesDataOffStatusInRequestsCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def mayLeaveOutUnchangedStatusCases : List StepCase :=
  [([supportsDataOff, buildsEstablishment, forTransferTo3gpp], [dataOffChanged], [leavesOutDataOffStatus]),
   ([supportsDataOff, buildsEstablishment, forMaOtherAccess], [dataOffChanged], [leavesOutDataOffStatus])]

/-- For these two establishments, an unchanged status may be left out. -/
abbrev mayLeaveOutUnchangedStatus : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.2.10"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayLeaveOutUnchangedStatusCases
  demands x := x.done = true
  respected := { facts := [(supportsDataOff, true), (buildsEstablishment, true), (forTransferTo3gpp, true), (dataOffChanged, false)], deed := leavesOutDataOffStatus, done := true }
  broken := { facts := [(supportsDataOff, true), (buildsEstablishment, true), (forTransferTo3gpp, true), (dataOffChanged, false)], deed := leavesOutDataOffStatus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayLeaveOutUnchangedStatus.watch : Watch mayLeaveOutUnchangedStatus where read := fun es => onlyAbout (mayLeaveOutUnchangedStatusCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def networkHandlesDataOffCases : List StepCase :=
  [([], [], [handlesDataOff])]

/-- The network supports 3GPP PS data off. -/
abbrev networkHandlesDataOff : Rule (Step getsDataOffStatus) where
  sources := [⟨"24.501", "6.2.10"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase networkHandlesDataOffCases
  demands x := x.done = true
  respected := { facts := [], deed := handlesDataOff, done := true }
  broken := { facts := [], deed := handlesDataOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkHandlesDataOff.watch : Watch networkHandlesDataOff where read := fun es => onlyAbout (networkHandlesDataOffCases.flatMap (·.2.2)) (networkSteps getsDataOffStatus .whole es)

def dataOffChangeByModificationCases : List StepCase :=
  [([], [], [initiates ueModificationProc])]

/-- The UE gives a change of its 3GPP PS data off UE status for a PDU session with a UE-requested PDU session modification. -/
abbrev dataOffChangeByModification : Rule (Step dataOffChanges .session) where
  sources := [⟨"24.501", "6.2.10"⟩, ⟨"24.501", "6.4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dataOffChangeByModificationCases
  demands x := x.done = true
  respected := { facts := [], deed := initiates ueModificationProc, done := true }
  broken := { facts := [], deed := initiates ueModificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataOffChangeByModification.watch : Watch dataOffChangeByModification where read := fun es => onlyAbout (dataOffChangeByModificationCases.flatMap (·.2.2)) (ueSteps dataOffChanges .session es)

def dataOffHoldsUplinkCases : List StepCase :=
  [([dataOffActive, viaGpp, packetKind "IP", exemptListIs homeList], [listedIn homeList, listedIn usimList, imsTraffic, xcapTraffic], [sendsUplink]),
   ([dataOffActive, viaGpp, packetKind "IP", exemptListIs visitedList], [listedIn visitedList, listedIn usimList, imsTraffic, xcapTraffic], [sendsUplink]),
   ([dataOffActive, viaGpp, packetKind "IP", exemptListIs subscribedList], [listedIn subscribedList, listedIn usimList, imsTraffic, xcapTraffic], [sendsUplink]),
   ([dataOffActive, viaGpp, packetKind "IP", exemptListIs entryList], [listedIn entryList, listedIn usimList, imsTraffic, xcapTraffic], [sendsUplink]),
   ([dataOffActive, viaGpp, packetKind "IP", exemptListIs plmnSubscriptionList], [listedIn plmnSubscriptionList, listedIn usimList, imsTraffic, xcapTraffic], [sendsUplink]),
   ([dataOffActive, viaGpp, packetKind "IP"], [exemptListIs homeList, exemptListIs visitedList, exemptListIs subscribedList, exemptListIs entryList, exemptListIs plmnSubscriptionList, listedIn usimList, imsTraffic, xcapTraffic], [sendsUplink]),
   ([dataOffActive, viaGpp, packetKind "Ethernet"], [packetKind "IP"], [sendsUplink]),
   ([dataOffActive, viaGpp, packetKind "Unstructured"], [packetKind "IP"], [sendsUplink])]

/-- With 3GPP PS data off activated, the UE sends over 3GPP access no uplink IP packet of a service out of the exempt list that holds where it is, out of the USIM file and out of the procedures of 24.229 and 24.623, and, when no exempt list holds for it, none beyond the last three; and no uplink Ethernet or Unstructured packet. -/
abbrev dataOffHoldsUplink : Rule (Step getsUplinkPacket) where
  sources := [⟨"24.501", "6.2.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dataOffHoldsUplinkCases
  demands x := x.done = false
  respected := { facts := [(dataOffActive, true), (viaGpp, true), (packetKind "IP", true), (exemptListIs homeList, true), (listedIn homeList, false), (listedIn usimList, false), (imsTraffic, false), (xcapTraffic, false)], deed := sendsUplink, done := false }
  broken := { facts := [(dataOffActive, true), (viaGpp, true), (packetKind "IP", true), (exemptListIs homeList, true), (listedIn homeList, false), (listedIn usimList, false), (imsTraffic, false), (xcapTraffic, false)], deed := sendsUplink, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataOffHoldsUplink.watch : Watch dataOffHoldsUplink where read := fun es => onlyAbout (dataOffHoldsUplinkCases.flatMap (·.2.2)) (ueSteps getsUplinkPacket .whole es)

def dataOffLetsExemptGoCases : List StepCase :=
  [([dataOffActive, viaGpp, packetKind "IP", exemptListIs homeList, listedIn homeList], [exemptListIs visitedList, exemptListIs subscribedList, exemptListIs entryList, exemptListIs plmnSubscriptionList], [sendsUplink]),
   ([dataOffActive, viaGpp, packetKind "IP", exemptListIs visitedList, listedIn visitedList], [exemptListIs homeList, exemptListIs subscribedList, exemptListIs entryList, exemptListIs plmnSubscriptionList], [sendsUplink]),
   ([dataOffActive, viaGpp, packetKind "IP", exemptListIs subscribedList, listedIn subscribedList], [exemptListIs homeList, exemptListIs visitedList, exemptListIs entryList, exemptListIs plmnSubscriptionList], [sendsUplink]),
   ([dataOffActive, viaGpp, packetKind "IP", exemptListIs entryList, listedIn entryList], [exemptListIs homeList, exemptListIs visitedList, exemptListIs subscribedList, exemptListIs plmnSubscriptionList], [sendsUplink]),
   ([dataOffActive, viaGpp, packetKind "IP", exemptListIs plmnSubscriptionList, listedIn plmnSubscriptionList], [exemptListIs homeList, exemptListIs visitedList, exemptListIs subscribedList, exemptListIs entryList], [sendsUplink]),
   ([dataOffActive, viaGpp, packetKind "IP", listedIn usimList], [], [sendsUplink]),
   ([dataOffActive, viaGpp, packetKind "IP", imsTraffic], [], [sendsUplink]),
   ([dataOffActive, viaGpp, packetKind "IP", xcapTraffic], [], [sendsUplink])]

/-- It may still send IP packets of a service of this list or of the USIM file, and uplink traffic of the procedures of 24.229 and 24.623. -/
abbrev dataOffLetsExemptGo : Rule (Step getsUplinkPacket) where
  sources := [⟨"24.501", "6.2.10"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase dataOffLetsExemptGoCases
  demands x := x.done = true
  respected := { facts := [(dataOffActive, true), (viaGpp, true), (packetKind "IP", true), (exemptListIs homeList, true), (listedIn homeList, true), (exemptListIs visitedList, false), (exemptListIs subscribedList, false), (exemptListIs entryList, false), (exemptListIs plmnSubscriptionList, false)], deed := sendsUplink, done := true }
  broken := { facts := [(dataOffActive, true), (viaGpp, true), (packetKind "IP", true), (exemptListIs homeList, true), (listedIn homeList, true), (exemptListIs visitedList, false), (exemptListIs subscribedList, false), (exemptListIs entryList, false), (exemptListIs plmnSubscriptionList, false)], deed := sendsUplink, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataOffLetsExemptGo.watch : Watch dataOffLetsExemptGo where read := fun es => onlyAbout (dataOffLetsExemptGoCases.flatMap (·.2.2)) (ueSteps getsUplinkPacket .whole es)

def noDataOffOtherwiseCases : List StepCase :=
  [([], [dataOffActive], [sendsUplink]),
   ([dataOffActive], [viaGpp], [sendsUplink])]

/-- Without 3GPP PS data off activated, and over non-3GPP access of a single access or MA PDU session, uplink packets go without this restriction. -/
abbrev noDataOffOtherwise : Rule (Step getsUplinkPacket) where
  sources := [⟨"24.501", "6.2.10"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase noDataOffOtherwiseCases
  demands x := x.done = true
  respected := { facts := [(dataOffActive, false)], deed := sendsUplink, done := true }
  broken := { facts := [(dataOffActive, false)], deed := sendsUplink, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noDataOffOtherwise.watch : Watch noDataOffOtherwise where read := fun es => onlyAbout (noDataOffOtherwiseCases.flatMap (·.2.2)) (ueSteps getsUplinkPacket .whole es)

def multiHomedAsTypeCCases : List StepCase :=
  [([supportsMultiHomed, sessionType "IPv6"], [], [actsAsTypeC]),
   ([supportsMultiHomed, sessionType "IPv4v6"], [], [actsAsTypeC])]

/-- A UE that supports multi-homed IPv6 PDU sessions can act as a type C host of RFC 4191. -/
abbrev multiHomedAsTypeC : Rule (Step sessionEstablished) where
  sources := [⟨"24.501", "6.2.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase multiHomedAsTypeCCases
  demands x := x.done = true
  respected := { facts := [(supportsMultiHomed, true), (sessionType "IPv6", true)], deed := actsAsTypeC, done := true }
  broken := { facts := [(supportsMultiHomed, true), (sessionType "IPv6", true)], deed := actsAsTypeC, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def multiHomedAsTypeC.watch : Watch multiHomedAsTypeC where read := fun es => onlyAbout (multiHomedAsTypeCCases.flatMap (·.2.2)) (ueSteps sessionEstablished .whole es)

def indicatesMultiHomingCases : List StepCase :=
  [([supportsMultiHomed, buildsEstablishment, sessionType "IPv6"], [], [indicatesMultiHomed]),
   ([supportsMultiHomed, buildsEstablishment, sessionType "IPv4v6"], [], [indicatesMultiHomed]),
   ([supportsMultiHomed, afterChangeToN1, establishedInS1, singleRegistration, networkSupportsN26, sessionType "IPv6"], [buildsEstablishment, multiHomedGiven], [indicatesMultiHomed]),
   ([supportsMultiHomed, afterChangeToN1, establishedInS1, singleRegistration, networkSupportsN26, sessionType "IPv4v6"], [buildsEstablishment, multiHomedGiven], [indicatesMultiHomed])]

/-- Such a UE indicates this support when it establishes an IPv6 or IPv4v6 PDU session, and in the modification after a change from S1 mode to N1 mode of such a PDU session of a PDN connection made in S1 mode, in single-registration mode with N26, unless an earlier successful modification already gave it. -/
abbrev indicatesMultiHoming : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.2.11"⟩, ⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesMultiHomingCases
  demands x := x.done = true
  respected := { facts := [(supportsMultiHomed, true), (buildsEstablishment, true), (sessionType "IPv6", true)], deed := indicatesMultiHomed, done := true }
  broken := { facts := [(supportsMultiHomed, true), (buildsEstablishment, true), (sessionType "IPv6", true)], deed := indicatesMultiHomed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesMultiHoming.watch : Watch indicatesMultiHoming where read := fun es => onlyAbout (indicatesMultiHomingCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

end FiveG.Nas
