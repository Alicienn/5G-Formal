import FiveG.Nas.Messages.Vocabulary

/-! What the UE and the SMF put in the 5GSM messages (24.501 8.3). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-- The cases of `establishmentRequestIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def establishmentRequestIesCases : List StepCase :=
  [([writtenType 0xc1, newSession], [], [putsIe 0xc1 0x90]),
   ([writtenType 0xc1, sessionTypeIs 1, moreThan16Filters], [], [putsIe 0xc1 0x55]),
   ([writtenType 0xc1, sessionTypeIs 2, moreThan16Filters], [], [putsIe 0xc1 0x55]),
   ([writtenType 0xc1, sessionTypeIs 3, moreThan16Filters], [], [putsIe 0xc1 0x55]),
   ([writtenType 0xc1, sessionTypeIs 5, moreThan16Filters], [], [putsIe 0xc1 0x55]),
   ([writtenType 0xc1, wantsAlwaysOnSession], [], [putsIe 0xc1 0xb0]),
   ([writtenType 0xc1, sessionTypeIs 1, ueIndicatedIpCompression, networkIndicatedIpCompression], [], [putsIe 0xc1 0x66]),
   ([writtenType 0xc1, sessionTypeIs 2, ueIndicatedIpCompression, networkIndicatedIpCompression], [], [putsIe 0xc1 0x66]),
   ([writtenType 0xc1, sessionTypeIs 3, ueIndicatedIpCompression, networkIndicatedIpCompression], [], [putsIe 0xc1 0x66]),
   ([writtenType 0xc1, sessionTypeIs 5, ueIndicatedEthernetCompression, networkIndicatedEthernetCompression], [], [putsIe 0xc1 0x1f]),
   ([writtenType 0xc1, supportsPortTransfer, newSession, sessionTypeIs 5], [], [putsIe 0xc1 0x6e]),
   ([writtenType 0xc1, supportsPortTransfer, residenceTimeAvailable], [], [putsIe 0xc1 0x6f]),
   ([writtenType 0xc1, supportsPortTransfer], [], [putsIe 0xc1 0x74]),
   ([writtenType 0xc1, sessionForUas], [], [putsIe 0xc1 0x72]),
   ([writtenType 0xc1, needsPairId], [], [putsIe 0xc1 0x34]),
   ([writtenType 0xc1, needsRsn], [], [putsIe 0xc1 0x35])]
/-- What the UE puts in PDU SESSION ESTABLISHMENT REQUEST: the PDU session type for a new PDU session; the Maximum number of supported packet filters when the type is IPv4, IPv6, IPv4v6 or Ethernet and it can support more than 16 packet filters for the session; the Always-on PDU session requested when it wants an always-on session; the IP header compression configuration for a type IPv4, IPv6 or IPv4v6, and the Ethernet header compression configuration for a type Ethernet, when its 5GMM capability IE and the 5GS network feature support IE of the network both said control plane CIoT 5GS optimization and this compression for it; when it supports transfer of port management information containers, the Port management information container, the DS-TT Ethernet port MAC address for a new Ethernet PDU session, and the UE-DS-TT residence time when it knows it; the Service-level-AA container for a PDU session for UAS services; the PDU session pair ID or the RSN when it needs one. -/
abbrev establishmentRequestIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.3.1.2"⟩, ⟨"24.501", "8.3.1.4"⟩, ⟨"24.501", "8.3.1.7"⟩, ⟨"24.501", "8.3.1.10"⟩, ⟨"24.501", "8.3.1.11"⟩, ⟨"24.501", "8.3.1.12"⟩, ⟨"24.501", "8.3.1.13"⟩, ⟨"24.501", "8.3.1.14"⟩, ⟨"24.501", "8.3.1.16"⟩, ⟨"24.501", "8.3.1.18"⟩, ⟨"24.501", "8.3.1.19"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase establishmentRequestIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0xc1, true), (newSession, true)], deed := putsIe 0xc1 0x90, done := true }
  broken := { facts := [(writtenType 0xc1, true), (newSession, true)], deed := putsIe 0xc1 0x90, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentRequestIes.watch : Watch establishmentRequestIes where read := fun es => onlyAbout (establishmentRequestIesCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `modificationRequestIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def modificationRequestIesCases : List StepCase :=
  [([writtenType 0xc9, pdnFromS1, singleRegistration, networkSupportsN26, capabilityNotYetGiven], [], [putsIe 0xc9 0x13]),
   ([writtenType 0xc9, pdnFromS1, singleRegistration, networkSupportsN26, capabilityNotYetGiven, ipOrEthernetSession, moreThan16Filters], [], [putsIe 0xc9 0x55]),
   ([writtenType 0xc9, pdnFromS1, singleRegistration, networkSupportsN26, capabilityNotYetGiven, wantsAlwaysOnIn5gs], [], [putsIe 0xc9 0xb0]),
   ([writtenType 0xc9, conveysPortInfo], [], [putsIe 0xc9 0x74]),
   ([writtenType 0xcc, conveysPortInfo], [], [putsIe 0xcc 0x74]),
   ([writtenType 0xc9, modifiesForC2], [], [putsIe 0xc9 0x72]),
   ([writtenType 0xc9, asksDeviceQos], [], [putsIe 0xc9 0x7c])]
/-- What the UE puts in PDU SESSION MODIFICATION REQUEST and COMPLETE: for a PDN connection set up in S1 mode, after a change from S1 mode to N1 mode, in single-registration mode in a network supporting N26, when it did not yet give this capability by a successful modification, the Integrity protection maximum data rate, the Maximum number of supported packet filters for a session of type IPv4, IPv6, IPv4v6 or Ethernet when it can support more than 16 of them, and the Always-on PDU session requested when it wants the session always-on in the 5GS; the Port management information container when it has one to convey, in either message; the Service-level-AA container to modify the session for C2 communication; the Non-3GPP device information when it asks for QoS differentiation of traffic of non-3GPP devices behind it or for its suspension. -/
abbrev modificationRequestIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.3.7.4"⟩, ⟨"24.501", "8.3.7.5"⟩, ⟨"24.501", "8.3.7.6"⟩, ⟨"24.501", "8.3.7.11"⟩, ⟨"24.501", "8.3.7.15"⟩, ⟨"24.501", "8.3.7.18"⟩, ⟨"24.501", "8.3.10.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase modificationRequestIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0xc9, true), (pdnFromS1, true), (singleRegistration, true), (networkSupportsN26, true), (capabilityNotYetGiven, true)], deed := putsIe 0xc9 0x13, done := true }
  broken := { facts := [(writtenType 0xc9, true), (pdnFromS1, true), (singleRegistration, true), (networkSupportsN26, true), (capabilityNotYetGiven, true)], deed := putsIe 0xc9 0x13, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def modificationRequestIes.watch : Watch modificationRequestIes where read := fun es => onlyAbout (modificationRequestIesCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `interfaceIdentifierMay`: the message type and the facts that hold, those known not to hold, the deeds. -/
def interfaceIdentifierMayCases : List StepCase :=
  [([writtenType 0xc1, wagfForFnRg], [], [putsIe 0xc1 0x29])]
/-- The W-AGF acting on behalf of the FN-RG may put the Suggested interface identifier in PDU SESSION ESTABLISHMENT REQUEST. -/
abbrev interfaceIdentifierMay : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.3.1.15"⟩]
  strength := .may
  actors := ["W-AGF"]
  applies x := x.inCase interfaceIdentifierMayCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0xc1, true), (wagfForFnRg, true)], deed := putsIe 0xc1 0x29, done := true }
  broken := { facts := [(writtenType 0xc1, true), (wagfForFnRg, true)], deed := putsIe 0xc1 0x29, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interfaceIdentifierMay.watch : Watch interfaceIdentifierMay where read := fun es => onlyAbout (interfaceIdentifierMayCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `interfaceIdentifierOnlyWagf`: the message type and the facts that hold, those known not to hold, the deeds. -/
def interfaceIdentifierOnlyWagfCases : List StepCase :=
  [([writtenType 0xc1], [wagfForFnRg], [putsIe 0xc1 0x29])]
/-- Another UE leaves the Suggested interface identifier out of PDU SESSION ESTABLISHMENT REQUEST. -/
abbrev interfaceIdentifierOnlyWagf : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.3.1.15"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase interfaceIdentifierOnlyWagfCases
  demands x := x.done = false
  respected := { facts := [(writtenType 0xc1, true), (wagfForFnRg, false)], deed := putsIe 0xc1 0x29, done := false }
  broken := { facts := [(writtenType 0xc1, true), (wagfForFnRg, false)], deed := putsIe 0xc1 0x29, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def interfaceIdentifierOnlyWagf.watch : Watch interfaceIdentifierOnlyWagf where read := fun es => onlyAbout (interfaceIdentifierOnlyWagfCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `establishmentAcceptIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def establishmentAcceptIesCases : List StepCase :=
  [([writtenType 0xc2, sliceFromAmf], [emergencySession, registeredForOnboarding], [putsIe 0xc2 0x22]),
   ([writtenType 0xc2], [emergencySession, registeredForOnboarding], [putsIe 0xc2 0x25]),
   ([writtenType 0xc2, maSession], [], [putsIe 0xc2 0x77]),
   ([writtenType 0xc2, cpOnlyDecided], [], [putsIe 0xc2 0xc0]),
   ([writtenType 0xc2, slaaSucceeded], [], [putsIe 0xc2 0x72]),
   ([writtenType 0xc2, joinAsked], [], [putsIe 0xc2 0x71])]
/-- What the SMF puts in PDU SESSION ESTABLISHMENT ACCEPT: the S-NSSAI when the AMF gave one with the request, the session is not an emergency one and the UE is not registered for onboarding services in SNPN; the DNN when the session is not an emergency one and the UE is not registered for onboarding services in SNPN; the ATSSS container for an MA PDU session; the Control plane only indication when the session is only for control plane CIoT 5GS optimization; the Service-level-AA container when the external DN completed the service-level authentication and authorization with success; the Received MBS container when the UE asked to join multicast MBS sessions. -/
abbrev establishmentAcceptIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.3.2.5"⟩, ⟨"24.501", "8.3.2.11"⟩, ⟨"24.501", "8.3.2.15"⟩, ⟨"24.501", "8.3.2.16"⟩, ⟨"24.501", "8.3.2.19"⟩, ⟨"24.501", "8.3.2.20"⟩]
  strength := .must
  actors := ["SMF", "network"]
  applies x := x.inCase establishmentAcceptIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0xc2, true), (sliceFromAmf, true), (emergencySession, false), (registeredForOnboarding, false)], deed := putsIe 0xc2 0x22, done := true }
  broken := { facts := [(writtenType 0xc2, true), (sliceFromAmf, true), (emergencySession, false), (registeredForOnboarding, false)], deed := putsIe 0xc2 0x22, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def establishmentAcceptIes.watch : Watch establishmentAcceptIes where read := fun es => onlyAbout (establishmentAcceptIesCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

/-- The cases of `sessionCommonIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def sessionCommonIesCases : List StepCase :=
  [([writtenType 0xc2, tellsAlwaysOn], [], [putsIe 0xc2 0x80]),
   ([writtenType 0xcb, tellsAlwaysOn], [], [putsIe 0xcb 0x80]),
   ([writtenType 0xc2, limitsCpUplink], [], [putsIe 0xc2 0x18]),
   ([writtenType 0xcb, limitsCpUplink], [], [putsIe 0xcb 0x1e]),
   ([writtenType 0xcb, conveysPortInfo], [], [putsIe 0xcb 0x74])]
/-- What the network puts in more than one 5GSM message: the Always-on PDU session indication in PDU SESSION ESTABLISHMENT ACCEPT or MODIFICATION COMMAND when it decides to tell the UE whether the session is always-on; the Serving PLMN rate control in these two messages when it has to give the limit of uplink control plane user data per 6 minutes; the Port management information container in PDU SESSION MODIFICATION COMMAND when it has one to convey. -/
abbrev sessionCommonIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.3.2.6"⟩, ⟨"24.501", "8.3.2.14"⟩, ⟨"24.501", "8.3.9.5"⟩, ⟨"24.501", "8.3.9.13"⟩, ⟨"24.501", "8.3.9.14"⟩]
  strength := .must
  actors := ["SMF", "network"]
  applies x := x.inCase sessionCommonIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0xc2, true), (tellsAlwaysOn, true)], deed := putsIe 0xc2 0x80, done := true }
  broken := { facts := [(writtenType 0xc2, true), (tellsAlwaysOn, true)], deed := putsIe 0xc2 0x80, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionCommonIes.watch : Watch sessionCommonIes where read := fun es => onlyAbout (sessionCommonIesCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

/-- The cases of `sessionOutcomeIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def sessionOutcomeIesCases : List StepCase :=
  [([writtenType 0xc3, slaaFailed, writtenSmCause 29], [], [putsIe 0xc3 0x72]),
   ([writtenType 0xc3, slaaFailed, writtenSmCause 29, slaaResponseFromDn], [], [givesSlaaResponse]),
   ([writtenType 0xc7, dnEapSucceeded], [], [putsIe 0xc7 0x78]),
   ([writtenType 0xcb, joinOrLeaveAsked], [], [putsIe 0xcb 0x71]),
   ([writtenType 0xcb, removesFromMulticast], [], [putsIe 0xcb 0x71]),
   ([writtenType 0xcb, updatesMbsArea], [], [putsIe 0xcb 0x71]),
   ([writtenType 0xcb, updatesMbsSecurity], [], [putsIe 0xcb 0x71]),
   ([writtenType 0xcb, slaaReauthSucceeded], [], [putsIe 0xcb 0x72]),
   ([writtenType 0xcb, replacesSliceSsc13], [], [putsIe 0xcb 0x5a]),
   ([writtenType 0xd3, slaaReauthFailed], [], [putsIe 0xd3 0x72]),
   ([writtenType 0xd3, reestablishesWithAlternative], [], [putsIe 0xd3 0x5a])]
/-- What the network puts in a 5GSM message after an authentication or with a change: in PDU SESSION ESTABLISHMENT REJECT, the Service-level-AA container when the service-level authentication and authorization failed and the 5GSM cause is #29, with the service-level-AA response if the DN gave one; in PDU SESSION AUTHENTICATION RESULT, the EAP message when the external DN authenticated the UE by EAP with success; in PDU SESSION MODIFICATION COMMAND, the Received MBS container when the UE asked to join or leave multicast MBS sessions, or the network wants to remove it from some, or to update the MBS service area or security information of one it joined, the Service-level-AA container when a re-authentication succeeded at the external DN, the Alternative S-NSSAI when it has to replace the S-NSSAI of an SSC mode 1 or 3 session; in PDU SESSION RELEASE COMMAND, the Service-level-AA container when a re-authentication failed at the external DN, the Alternative S-NSSAI when the session is to be established again with it in SSC mode 2 or 1. -/
abbrev sessionOutcomeIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.3.3.7"⟩, ⟨"24.501", "8.3.6.2"⟩, ⟨"24.501", "8.3.9.16"⟩, ⟨"24.501", "8.3.9.17"⟩, ⟨"24.501", "8.3.9.18"⟩, ⟨"24.501", "8.3.14.7"⟩, ⟨"24.501", "8.3.14.8"⟩]
  strength := .must
  actors := ["SMF", "network"]
  applies x := x.inCase sessionOutcomeIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0xc3, true), (slaaFailed, true), (writtenSmCause 29, true)], deed := putsIe 0xc3 0x72, done := true }
  broken := { facts := [(writtenType 0xc3, true), (slaaFailed, true), (writtenSmCause 29, true)], deed := putsIe 0xc3 0x72, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionOutcomeIes.watch : Watch sessionOutcomeIes where read := fun es => onlyAbout (sessionOutcomeIesCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

/-- The cases of `sessionMayIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def sessionMayIesCases : List StepCase :=
  [([writtenType 0xc2, sessionTypeIs 1, cpCiotSelected, ipCompressionCame], [], [putsIe 0xc2 0x66]),
   ([writtenType 0xc2, sessionTypeIs 2, cpCiotSelected, ipCompressionCame], [], [putsIe 0xc2 0x66]),
   ([writtenType 0xc2, sessionTypeIs 3, cpCiotSelected, ipCompressionCame], [], [putsIe 0xc2 0x66]),
   ([writtenType 0xc2, sessionTypeIs 5, cpCiotSelected, ethernetCompressionCame], [], [putsIe 0xc2 0x1f]),
   ([writtenType 0xc3, givesBackOff], [writtenSmCause 28, writtenSmCause 39, writtenSmCause 46, writtenSmCause 50, writtenSmCause 51, writtenSmCause 54, writtenSmCause 57, writtenSmCause 58, writtenSmCause 61, writtenSmCause 68, writtenSmCause 86], [putsIe 0xc3 0x37]),
   ([writtenType 0xca, givesBackOff], [writtenSmCause 26, writtenSmCause 37, writtenSmCause 44, writtenSmCause 45, writtenSmCause 46, writtenSmCause 59, writtenSmCause 67, writtenSmCause 69, writtenSmCause 83, writtenSmCause 84, writtenSmCause 87], [putsIe 0xca 0x37]),
   ([writtenType 0xd3, givesBackOff], [], [putsIe 0xd3 0x37]),
   ([writtenType 0xc3, carriesIe 0x37, writtenSmCause 67], [], [putsIe 0xc3 0x61]),
   ([writtenType 0xc3, carriesIe 0x37, writtenSmCause 69], [], [putsIe 0xc3 0x61]),
   ([writtenType 0xca, carriesIe 0x37, writtenSmCause 67], [], [putsIe 0xca 0x61]),
   ([writtenType 0xca, carriesIe 0x37, writtenSmCause 69], [], [putsIe 0xca 0x61]),
   ([writtenType 0xd3, carriesIe 0x37, writtenSmCause 67], [], [putsIe 0xd3 0x61]),
   ([writtenType 0xd3, carriesIe 0x37, writtenSmCause 69], [], [putsIe 0xd3 0x61]),
   ([writtenType 0xc3, carriesIe 0x37], [writtenSmCause 26, writtenSmCause 28, writtenSmCause 39, writtenSmCause 46, writtenSmCause 54, writtenSmCause 67, writtenSmCause 68, writtenSmCause 69], [putsIe 0xc3 0x1d]),
   ([writtenType 0xca, carriesIe 0x37], [writtenSmCause 26, writtenSmCause 37, writtenSmCause 44, writtenSmCause 45, writtenSmCause 46, writtenSmCause 59, writtenSmCause 67, writtenSmCause 69, writtenSmCause 83, writtenSmCause 84, writtenSmCause 87], [putsIe 0xca 0x1d]),
   ([writtenType 0xc3, explainsMaFailure], [], [putsIe 0xc3 0x77])]
/-- What the network may put in a 5GSM message: in PDU SESSION ESTABLISHMENT ACCEPT, the IP header compression configuration when it accepts an IP session type, control plane CIoT 5GS optimization is selected and the request had this IE, and the same for Ethernet; the Back-off timer value in PDU SESSION ESTABLISHMENT REJECT and MODIFICATION REJECT with a 5GSM cause outside the list of each clause, and in PDU SESSION RELEASE COMMAND; the 5GSM congestion re-attempt indicator with the Back-off timer value and the 5GSM cause #67 or #69 in these three messages; the Re-attempt indicator with the Back-off timer value and a 5GSM cause outside the list of each clause, in the two rejects; the ATSSS container in PDU SESSION ESTABLISHMENT REJECT to tell why the MA PDU session establishment failed. -/
abbrev sessionMayIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.3.2.17"⟩, ⟨"24.501", "8.3.2.18"⟩, ⟨"24.501", "8.3.3.2"⟩, ⟨"24.501", "8.3.3.4A"⟩, ⟨"24.501", "8.3.3.6"⟩, ⟨"24.501", "8.3.3.8"⟩, ⟨"24.501", "8.3.8.2"⟩, ⟨"24.501", "8.3.8.2A"⟩, ⟨"24.501", "8.3.8.4"⟩, ⟨"24.501", "8.3.14.2"⟩, ⟨"24.501", "8.3.14.5"⟩]
  strength := .may
  actors := ["SMF", "network"]
  applies x := x.inCase sessionMayIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0xc2, true), (sessionTypeIs 1, true), (cpCiotSelected, true), (ipCompressionCame, true)], deed := putsIe 0xc2 0x66, done := true }
  broken := { facts := [(writtenType 0xc2, true), (sessionTypeIs 1, true), (cpCiotSelected, true), (ipCompressionCame, true)], deed := putsIe 0xc2 0x66, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionMayIes.watch : Watch sessionMayIes where read := fun es => onlyAbout (sessionMayIesCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

/-- The cases of `sessionLeavesOut`: the message type and the facts that hold, those known not to hold, the deeds. -/
def sessionLeavesOutCases : List StepCase :=
  [([writtenType 0xc2], [sessionTypeIs 1, sessionTypeIs 2, sessionTypeIs 3], [putsIe 0xc2 0x66]),
   ([writtenType 0xc2], [cpCiotSelected], [putsIe 0xc2 0x66, putsIe 0xc2 0x1f]),
   ([writtenType 0xc2], [ipCompressionCame], [putsIe 0xc2 0x66]),
   ([writtenType 0xc2], [sessionTypeIs 5], [putsIe 0xc2 0x1f]),
   ([writtenType 0xc2], [ethernetCompressionCame], [putsIe 0xc2 0x1f]),
   ([writtenType 0xc3], [carriesIe 0x37], [putsIe 0xc3 0x61]),
   ([writtenType 0xca], [carriesIe 0x37], [putsIe 0xca 0x61]),
   ([writtenType 0xd3], [carriesIe 0x37], [putsIe 0xd3 0x61]),
   ([writtenType 0xc3], [writtenSmCause 67, writtenSmCause 69], [putsIe 0xc3 0x61]),
   ([writtenType 0xca], [writtenSmCause 67, writtenSmCause 69], [putsIe 0xca 0x61]),
   ([writtenType 0xd3], [writtenSmCause 67, writtenSmCause 69], [putsIe 0xd3 0x61]),
   ([writtenType 0xca], [carriesIe 0x37], [putsIe 0xca 0x1d]),
   ([writtenType 0xc3], [carriesIe 0x37, writtenSmCause 50, writtenSmCause 51, writtenSmCause 57, writtenSmCause 58, writtenSmCause 61], [putsIe 0xc3 0x1d]),
   ([writtenType 0xc3, writtenSmCause 26], [], [putsIe 0xc3 0x1d]),
   ([writtenType 0xc3, writtenSmCause 28], [], [putsIe 0xc3 0x1d]),
   ([writtenType 0xc3, writtenSmCause 39], [], [putsIe 0xc3 0x1d]),
   ([writtenType 0xc3, writtenSmCause 46], [], [putsIe 0xc3 0x1d]),
   ([writtenType 0xc3, writtenSmCause 54], [], [putsIe 0xc3 0x1d]),
   ([writtenType 0xc3, writtenSmCause 67], [], [putsIe 0xc3 0x1d]),
   ([writtenType 0xc3, writtenSmCause 68], [], [putsIe 0xc3 0x1d]),
   ([writtenType 0xc3, writtenSmCause 69], [], [putsIe 0xc3 0x1d]),
   ([writtenType 0xca, writtenSmCause 26], [], [putsIe 0xca 0x1d]),
   ([writtenType 0xca, writtenSmCause 37], [], [putsIe 0xca 0x1d]),
   ([writtenType 0xca, writtenSmCause 44], [], [putsIe 0xca 0x1d]),
   ([writtenType 0xca, writtenSmCause 45], [], [putsIe 0xca 0x1d]),
   ([writtenType 0xca, writtenSmCause 46], [], [putsIe 0xca 0x1d]),
   ([writtenType 0xca, writtenSmCause 59], [], [putsIe 0xca 0x1d]),
   ([writtenType 0xca, writtenSmCause 67], [], [putsIe 0xca 0x1d]),
   ([writtenType 0xca, writtenSmCause 69], [], [putsIe 0xca 0x1d]),
   ([writtenType 0xca, writtenSmCause 83], [], [putsIe 0xca 0x1d]),
   ([writtenType 0xca, writtenSmCause 84], [], [putsIe 0xca 0x1d]),
   ([writtenType 0xca, writtenSmCause 87], [], [putsIe 0xca 0x1d])]
/-- What the network leaves out of a 5GSM message: the IP header compression configuration of PDU SESSION ESTABLISHMENT ACCEPT for a session type that is not an IP one, without control plane CIoT 5GS optimization, or when the request did not have it, and the same for Ethernet; the 5GSM congestion re-attempt indicator of PDU SESSION ESTABLISHMENT REJECT, MODIFICATION REJECT and RELEASE COMMAND without the Back-off timer value or with another 5GSM cause than #67 and #69; the Re-attempt indicator of PDU SESSION MODIFICATION REJECT without the Back-off timer value or with a 5GSM cause of the list of 8.3.8.4; the Re-attempt indicator of PDU SESSION ESTABLISHMENT REJECT with a 5GSM cause of the list of 8.3.3.6, or without the Back-off timer value when the cause is not one of those that let 6.4.1.4.1 send it alone (#50, #51, #57, #58, #61). -/
abbrev sessionLeavesOut : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.3.2.17"⟩, ⟨"24.501", "8.3.2.18"⟩, ⟨"24.501", "8.3.3.4A"⟩, ⟨"24.501", "8.3.3.6"⟩, ⟨"24.501", "8.3.8.2A"⟩, ⟨"24.501", "8.3.8.4"⟩, ⟨"24.501", "8.3.14.5"⟩]
  strength := .must
  actors := ["SMF", "network"]
  applies x := x.inCase sessionLeavesOutCases
  demands x := x.done = false
  respected := { facts := [(writtenType 0xc2, true), (sessionTypeIs 1, false), (sessionTypeIs 2, false), (sessionTypeIs 3, false)], deed := putsIe 0xc2 0x66, done := false }
  broken := { facts := [(writtenType 0xc2, true), (sessionTypeIs 1, false), (sessionTypeIs 2, false), (sessionTypeIs 3, false)], deed := putsIe 0xc2 0x66, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sessionLeavesOut.watch : Watch sessionLeavesOut where read := fun es => onlyAbout (sessionLeavesOutCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

end FiveG.Nas
