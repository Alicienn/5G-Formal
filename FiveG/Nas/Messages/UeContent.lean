import FiveG.Nas.Messages.Vocabulary

/-! What the UE puts in REGISTRATION REQUEST, REGISTRATION COMPLETE and CONTROL PLANE SERVICE REQUEST, and how it reads REGISTRATION ACCEPT (24.501 8.2.6, 8.2.7, 8.2.8, 8.2.30). The rules on the two requests hold in each form in which 4.4.6 has them sent, as `formsOf` reads them: an IE that is not a cleartext IE is due in the entire message, not in the one sent with cleartext IEs only. -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-- The cases of `requestSecurityIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def requestSecurityIesCases : List StepCase :=
  [([writtenType 0x41, holdsNonCurrentNative, changeInConnected, protectsWithMapped], [], [putsIe 0x41 0xc0]),
   ([writtenType 0x41], [registrationType 3], [putsIe 0x41 0x10, putsIe 0x41 0x2e]),
   ([writtenType 0x41, supportsS1], [registrationType 3], [putsIe 0x41 0x17]),
   ([writtenType 0x41, afterS1ToN1, singleRegistration, hasValidGuti], [], [putsIe 0x41 0x77]),
   ([writtenType 0x41, holdsTwoGutis], [], [putsIe 0x41 0x77]),
   ([writtenType 0x41, gutiFromOtherSnpn], [], [putsIe 0x41 0x32])]
/-- What the UE puts in its REGISTRATION REQUEST about its security and its identities: the non-current native ngKSI when it holds a valid non-current native context, changes from S1 mode to N1 mode in 5GMM-CONNECTED mode and protects the message with a mapped context; its 5GMM capability and UE security capability, and the S1 UE network capability if it supports S1 mode, unless the registration is a periodic one; the Additional GUTI after a change from S1 mode in single-registration mode with a valid 5G-GUTI, or when it holds two valid native 5G-GUTIs, one of the PLMN of the registration; the NID when its 5G-GUTI comes from another SNPN. -/
abbrev requestSecurityIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.6.2"⟩, ⟨"24.501", "8.2.6.3"⟩, ⟨"24.501", "8.2.6.4"⟩, ⟨"24.501", "8.2.6.7"⟩, ⟨"24.501", "8.2.6.12"⟩, ⟨"24.501", "8.2.6.36"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestSecurityIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x41, true), (holdsNonCurrentNative, true), (changeInConnected, true), (protectsWithMapped, true)], deed := putsIe 0x41 0xc0, done := true }
  broken := { facts := [(writtenType 0x41, true), (holdsNonCurrentNative, true), (changeInConnected, true), (protectsWithMapped, true)], deed := putsIe 0x41 0xc0, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestSecurityIes.watch : Watch requestSecurityIes where read := fun es => onlyAbout (requestSecurityIesCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `requestInterworkingIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def requestInterworkingIesCases : List StepCase :=
  [([writtenType 0x41, singleRegistration, afterS1ToN1], [], [putsIe 0x41 0x2b]),
   ([writtenType 0x41, registeredInEpsDual, forInitialRegistration], [], [putsIe 0x41 0x2b]),
   ([writtenType 0x41, singleRegistration, fromS1Idle], [], [putsIe 0x41 0x70, epsContainerHolds 0x48]),
   ([writtenType 0x41, forInitialRegistration, mapsFrom4g], [], [putsIe 0x41 0x70, epsContainerHolds 0x41]),
   ([writtenType 0x41, singleRegistration, afterS1ToN1, droppedBearersQuietly], [], [putsIe 0x41 0x60]),
   ([writtenType 0x41, supports5gSrvcc], [], [putsIe 0x41 0x41, putsIe 0x41 0x42]),
   ([writtenType 0x41, movesHomeOnlySession], [], [putsIe 0x41 0x35])]
/-- What the UE puts in its REGISTRATION REQUEST about S1 mode and the circuit domain: the UE status after a change from S1 mode in single-registration mode, or for an initial registration in dual-registration mode while in EMM-REGISTERED; the EPS NAS message container, with a TRACKING AREA UPDATE REQUEST integrity protected by the EPS security context, for a move from S1 mode in 5GMM-IDLE mode in single-registration mode, as 5.5.1.3.2 then applies, and with an ATTACH REQUEST so protected for an initial registration of a UE that was registered in S1 mode before EMM-DEREGISTERED, was told that interworking without N26 is not supported, and has an EPS security context and a valid 4G-GUTI; the EPS bearer context status after a change from S1 mode in single-registration mode when it deactivated bearers by itself in S1 mode; the Mobile station classmark 2 and the Supported codecs if it supports 5G-SRVCC to UTRAN; the Requested mapped NSSAI when it moves to a visited PLMN a connection tied only to an HPLMN S-NSSAI. -/
abbrev requestInterworkingIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.6.11"⟩, ⟨"24.501", "8.2.6.16"⟩, ⟨"24.501", "8.2.6.23"⟩, ⟨"24.501", "8.2.6.25"⟩, ⟨"24.501", "8.2.6.26"⟩, ⟨"24.501", "8.2.6.28"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestInterworkingIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x41, true), (singleRegistration, true), (afterS1ToN1, true)], deed := putsIe 0x41 0x2b, done := true }
  broken := { facts := [(writtenType 0x41, true), (singleRegistration, true), (afterS1ToN1, true)], deed := putsIe 0x41 0x2b, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestInterworkingIes.watch : Watch requestInterworkingIes where read := fun es => onlyAbout (requestInterworkingIesCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `requestSessionIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def requestSessionIesCases : List StepCase :=
  [([writtenType 0x41, uplinkPending], [registrationType 3], [putsIe 0x41 0x40]),
   ([writtenType 0x41, activeMulticast], [registrationType 3], [putsIe 0x41 0x40]),
   ([writtenType 0x4f, pendingOverUserPlane], [], [putsIe 0x4f 0x40]),
   ([writtenType 0x41, showsActiveSessions], [], [putsIe 0x41 0x50]),
   ([writtenType 0x4f, showsActiveSessions], [], [putsIe 0x4f 0x50]),
   ([writtenType 0x41, answersPagingForNon3gpp], [], [putsIe 0x41 0x25]),
   ([writtenType 0x4f, answersPagingForNon3gpp], [], [putsIe 0x4f 0x25]),
   ([writtenType 0x4f, answersNon3gppNotice], [], [putsIe 0x4f 0x25]),
   ([writtenType 0x4f, payloadTypeIs 8], [], [putsIe 0x4f 0x12])]
/-- What the UE puts in its REGISTRATION REQUEST or CONTROL PLANE SERVICE REQUEST about its PDU sessions: the Uplink data status when it has uplink user data pending or an active multicast MBS session, unless the registration is periodic, and in the CONTROL PLANE SERVICE REQUEST when it has uplink user data pending for the user plane; the PDU session status when it has to show which PDU sessions of the access are active in it; the Allowed PDU session status in answer to a paging for non-3GPP access, and in the CONTROL PLANE SERVICE REQUEST also in answer to a notification over 3GPP access for PDU sessions of non-3GPP access; the PDU session ID when the payload container type is CIoT user data container. -/
abbrev requestSessionIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.6.8"⟩, ⟨"24.501", "8.2.6.9"⟩, ⟨"24.501", "8.2.6.13"⟩, ⟨"24.501", "8.2.30.5"⟩, ⟨"24.501", "8.2.30.6"⟩, ⟨"24.501", "8.2.30.8"⟩, ⟨"24.501", "8.2.30.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestSessionIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x41, true), (uplinkPending, true), (registrationType 3, false)], deed := putsIe 0x41 0x40, done := true }
  broken := { facts := [(writtenType 0x41, true), (uplinkPending, true), (registrationType 3, false)], deed := putsIe 0x41 0x40, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestSessionIes.watch : Watch requestSessionIes where read := fun es => onlyAbout (requestSessionIesCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `requestConnectionIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def requestConnectionIesCases : List StepCase :=
  [([writtenType 0x41, sendsAsInitial, hasValidContext, needsNonCleartext], [], [putsIe 0x41 0x71]),
   ([writtenType 0x4f, sendsAsInitial, needsNonCleartext], [onlySmallData], [putsIe 0x4f 0x71]),
   ([writtenType 0x41, musimUe, asksSignallingRelease], [], [putsIe 0x41 0x29]),
   ([writtenType 0x4f, musimUe, asksSignallingRelease], [], [putsIe 0x4f 0x29]),
   ([writtenType 0x4f, musimUe, rejectsThisPaging], [], [putsIe 0x4f 0x29]),
   ([writtenType 0x41, ueRequestTypeIs 1, wantsPagingRestriction], [], [putsIe 0x41 0x28]),
   ([writtenType 0x4f, ueRequestTypeIs 1, wantsPagingRestriction], [], [putsIe 0x4f 0x28]),
   ([writtenType 0x4f, ueRequestTypeIs 2, wantsPagingRestriction], [], [putsIe 0x4f 0x28])]
/-- What the UE puts in its REGISTRATION REQUEST or CONTROL PLANE SERVICE REQUEST about its connection: the NAS message container when the message is an initial NAS message with non-cleartext IEs to send, for the REGISTRATION REQUEST only with a valid 5G NAS security context, for the CONTROL PLANE SERVICE REQUEST unless the CIoT small data container is the only such IE, which then goes by itself as 4.4.6 says; the UE request type when a MUSIM UE asks for the release of the NAS signalling connection, and in the CONTROL PLANE SERVICE REQUEST also when it rejects the paging request; the Paging restriction when the request type is NAS signalling connection release, or in the CONTROL PLANE SERVICE REQUEST rejection of paging, and the UE asks for paging to be restricted. -/
abbrev requestConnectionIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.6.21"⟩, ⟨"24.501", "8.2.6.34"⟩, ⟨"24.501", "8.2.6.35"⟩, ⟨"24.501", "4.4.6"⟩, ⟨"24.501", "8.2.30.9"⟩, ⟨"24.501", "8.2.30.12"⟩, ⟨"24.501", "8.2.30.13"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestConnectionIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x41, true), (sendsAsInitial, true), (hasValidContext, true), (needsNonCleartext, true)], deed := putsIe 0x41 0x71, done := true }
  broken := { facts := [(writtenType 0x41, true), (sendsAsInitial, true), (hasValidContext, true), (needsNonCleartext, true)], deed := putsIe 0x41 0x71, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestConnectionIes.watch : Watch requestConnectionIes where read := fun es => onlyAbout (requestConnectionIesCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `requestUseIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def requestUseIesCases : List StepCase :=
  [([writtenType 0x41, lastTaiAvailable], [], [putsIe 0x41 0x52]),
   ([writtenType 0x41, canImsVoice], [], [putsIe 0x41 0x18]),
   ([writtenType 0x41, wantsOwnDrx], [], [putsIe 0x41 0x51]),
   ([writtenType 0x41, wantsOwnDrxNb], [], [putsIe 0x41 0x30]),
   ([writtenType 0x41, needsLadnNames], [], [putsIe 0x41 0x74]),
   ([writtenType 0x41, asksLadnAtAll], [], [putsIe 0x41 0x74]),
   ([writtenType 0x41, smsOverNasWanted], [], [putsIe 0x41 0x53]),
   ([writtenType 0x41, smsNeedChanged], [], [putsIe 0x41 0x53]),
   ([writtenType 0x41, radioCapabilityChanged], [], [putsIe 0x41 0x53]),
   ([writtenType 0x41, requestsCiotOptimizations], [], [putsIe 0x41 0x53]),
   ([writtenType 0x41, needsEdrxChange], [], [putsIe 0x41 0x6e]),
   ([writtenType 0x41, supportsRacs, needsRacsId], [nbN1], [putsIe 0x41 0x67]),
   ([writtenType 0x41, needsCipheringKeys], [], [putsIe 0x41 0x48]),
   ([writtenType 0x41, tellsDisasterPlmn], [], [putsIe 0x41 0x16]),
   ([writtenType 0x41, goesUnavailable], [], [putsIe 0x41 0x3c])]
/-- What the UE puts in its REGISTRATION REQUEST about what it holds, wants or supports: the last visited registered TAI when it holds a valid one; the UE's usage setting if it supports IMS voice; the Requested DRX parameters, or those of NB-N1 mode, when it wants to use or change its UE specific DRX parameters; the LADN indication when it asks for LADN information, for given LADN DNNs or at all; the 5GS update type when it asks for SMS over NAS or its needs of it changed, when its radio capability for NG-RAN changed, or when it asks for CIoT 5GS optimizations; the Requested extended DRX parameters when it needs eDRX or other eDRX parameters; the UE radio capability ID when it is not in NB-N1 mode, supports RACS and has an ID to signal; the Additional information requested when it supports ciphered broadcast assistance data and needs new keys; the UE determined PLMN with disaster condition when it has to name it; the Unavailability information when an event will make it unavailable for a period. -/
abbrev requestUseIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.6.6"⟩, ⟨"24.501", "8.2.6.14"⟩, ⟨"24.501", "8.2.6.15"⟩, ⟨"24.501", "8.2.6.17"⟩, ⟨"24.501", "8.2.6.20"⟩, ⟨"24.501", "8.2.6.22"⟩, ⟨"24.501", "8.2.6.27"⟩, ⟨"24.501", "8.2.6.29"⟩, ⟨"24.501", "8.2.6.33"⟩, ⟨"24.501", "8.2.6.37"⟩, ⟨"24.501", "8.2.6.40"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestUseIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x41, true), (lastTaiAvailable, true)], deed := putsIe 0x41 0x52, done := true }
  broken := { facts := [(writtenType 0x41, true), (lastTaiAvailable, true)], deed := putsIe 0x41 0x52, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestUseIes.watch : Watch requestUseIes where read := fun es => onlyAbout (requestUseIesCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `requestPayloadIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def requestPayloadIesCases : List StepCase :=
  [([writtenType 0x41, carriesIe 0x7b], [], [putsIe 0x41 0x80]),
   ([writtenType 0x4f, carriesIe 0x7b], [], [putsIe 0x4f 0x80]),
   ([writtenType 0x41, hasPolicySections, forInitialRegistration], [snpnMode], [putsIe 0x41 0x7b]),
   ([writtenType 0x41, hasPolicySections, mobilityFromS1], [snpnMode], [putsIe 0x41 0x7b]),
   ([writtenType 0x41, needsPolicyContainer, forInitialRegistration], [snpnMode, hasPolicySections], [putsIe 0x41 0x7b]),
   ([writtenType 0x41, needsPolicyContainer, mobilityFromS1], [snpnMode, hasPolicySections], [putsIe 0x41 0x7b]),
   ([writtenType 0x41, snpnMode, hasPolicySections, forInitialRegistration], [], [putsIe 0x41 0x7b]),
   ([writtenType 0x41, snpnMode, needsPolicyContainer, forInitialRegistration], [hasPolicySections], [putsIe 0x41 0x7b]),
   ([writtenType 0x41, carriesIe 0x2f, nssaiFromDefault], [], [putsIe 0x41 0x90]),
   ([writtenType 0x41, supportsUas, requestsUas], [], [putsIe 0x41 0x72]),
   ([writtenType 0x4f, smallUplinkAlone], [], [putsIe 0x4f 0x6f]),
   ([writtenType 0x4f, needsCpPayload], [], [putsIe 0x4f 0x7b])]
/-- What the UE puts in its REGISTRATION REQUEST or CONTROL PLANE SERVICE REQUEST for others: the Payload container type with any Payload container; in the REGISTRATION REQUEST, the Payload container in a PLMN when it stores UE policy sections of the HPLMN or the selected PLMN, or stores none and needs to send a UE policy container, for an initial registration or for a move from S1 mode in single-registration mode, and in an SNPN when it stores UE policy sections of the selected SNPN, or stores none and needs to send a UE policy container, for an initial registration; the Network slicing indication when its requested NSSAI is there and was built from the default configured NSSAI; the Service-level-AA container when a UE supporting UAS services registers for them; in the CONTROL PLANE SERVICE REQUEST, the CIoT small data container for small uplink data, SMS or location services message sent alone, and the Payload container for uplink CIoT user data, SMS or location services message. -/
abbrev requestPayloadIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.6.17A"⟩, ⟨"24.501", "8.2.6.18"⟩, ⟨"24.501", "8.2.6.19"⟩, ⟨"24.501", "8.2.6.35~2"⟩, ⟨"24.501", "8.2.30.2"⟩, ⟨"24.501", "8.2.30.3"⟩, ⟨"24.501", "8.2.30.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestPayloadIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x41, true), (carriesIe 0x7b, true)], deed := putsIe 0x41 0x80, done := true }
  broken := { facts := [(writtenType 0x41, true), (carriesIe 0x7b, true)], deed := putsIe 0x41 0x80, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestPayloadIes.watch : Watch requestPayloadIes where read := fun es => onlyAbout (requestPayloadIesCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `requestOnBehalfIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def requestOnBehalfIesCases : List StepCase :=
  [([writtenType 0x41, wagfForN5gc, forInitialRegistration], [], [putsIe 0x41 0xa0]),
   ([writtenType 0x41, rgForAun3, forInitialRegistration], [], [putsIe 0x41 0x56])]
/-- The W-AGF that registers initially on behalf of an N5GC device puts the N5GC indication in its REGISTRATION REQUEST; the 5G-RG that registers initially on behalf of an AUN3 device puts the AUN3 indication. -/
abbrev requestOnBehalfIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.6.32"⟩, ⟨"24.501", "8.2.6.42"⟩]
  strength := .must
  actors := ["W-AGF", "5G-RG"]
  applies x := x.inCase requestOnBehalfIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x41, true), (wagfForN5gc, true), (forInitialRegistration, true)], deed := putsIe 0x41 0xa0, done := true }
  broken := { facts := [(writtenType 0x41, true), (wagfForN5gc, true), (forInitialRegistration, true)], deed := putsIe 0x41 0xa0, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestOnBehalfIes.watch : Watch requestOnBehalfIes where read := fun es => onlyAbout (requestOnBehalfIesCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `requestMayIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def requestMayIesCases : List StepCase :=
  [([writtenType 0x41, micoAsked], [], [putsIe 0x41 0xb0]),
   ([writtenType 0x41, forUpdating, micoAsked, activeTimeAsked], [], [putsIe 0x41 0x6a]),
   ([writtenType 0x41, wusAsIn5324], [], [putsIe 0x41 0x1a]),
   ([writtenType 0x41, supportsPeips], [registrationType 4, registeredForEmergency, emergencySessionEstablished, registrationType 3], [putsIe 0x41 0x2a]),
   ([writtenType 0x41, micoAsked, carriesIe 0x6a], [], [putsIe 0x41 0x3b]),
   ([writtenType 0x41, registrationType 2, keepsOldNon3gppPath], [], [putsIe 0x41 0x3f]),
   ([writtenType 0x41, supportsLpWusps], [registrationType 3], [putsIe 0x41 0x64]),
   ([writtenType 0x4f, tellsDataExpectation], [], [putsIe 0x4f 0xf0]),
   ([writtenType 0x4f, payloadTypeIs 7], [], [putsIe 0x4f 0x24])]
/-- What the UE may put in its REGISTRATION REQUEST or CONTROL PLANE SERVICE REQUEST: the MICO indication to ask for MICO mode; the T3324 value in a registration for mobility or periodic update when it asks for MICO mode and the active time; the Requested WUS assistance information as 5.3.24 says; the Requested PEIPS assistance information when it supports it, does not register initially for emergency services, is not registered for them, has no emergency PDU session and the registration is not periodic; the Requested T3512 value when it asks for MICO mode with the T3324 IE; the Non-3GPP path switching information in a mobility registration update to keep the old non-3GPP user plane while switching; the Requested LP-WUSPS assistance information when it supports it, unless the registration is periodic; in the CONTROL PLANE SERVICE REQUEST, the Release assistance indication to say what data it expects, and the Additional information when the payload container type is location services message container. -/
abbrev requestMayIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.6.10"⟩, ⟨"24.501", "8.2.6.24"⟩, ⟨"24.501", "8.2.6.30"⟩, ⟨"24.501", "8.2.6.38"⟩, ⟨"24.501", "8.2.6.39"⟩, ⟨"24.501", "8.2.6.41"⟩, ⟨"24.501", "8.2.6.43"⟩, ⟨"24.501", "8.2.30.7"⟩, ⟨"24.501", "8.2.30.10"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase requestMayIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x41, true), (micoAsked, true)], deed := putsIe 0x41 0xb0, done := true }
  broken := { facts := [(writtenType 0x41, true), (micoAsked, true)], deed := putsIe 0x41 0xb0, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestMayIes.watch : Watch requestMayIes where read := fun es => onlyAbout (requestMayIesCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `requestLeavesOut`: the message type and the facts that hold, those known not to hold, the deeds. -/
def requestLeavesOutCases : List StepCase :=
  [([writtenType 0x41, registrationType 3], [], [putsIe 0x41 0x10, putsIe 0x41 0x2e, putsIe 0x41 0x17, putsIe 0x41 0x40, putsIe 0x41 0x2a, putsIe 0x41 0x64]),
   ([writtenType 0x41], [supportsPeips], [putsIe 0x41 0x2a]),
   ([writtenType 0x41, registrationType 4], [], [putsIe 0x41 0x2a]),
   ([writtenType 0x41, registeredForEmergency], [], [putsIe 0x41 0x2a]),
   ([writtenType 0x41, emergencySessionEstablished], [], [putsIe 0x41 0x2a]),
   ([writtenType 0x41], [supportsLpWusps], [putsIe 0x41 0x64]),
   ([writtenType 0x41], [carriesIe 0x6a], [putsIe 0x41 0x3b]),
   ([writtenType 0x41], [micoAsked], [putsIe 0x41 0x6a]),
   ([writtenType 0x41], [activeTimeAsked], [putsIe 0x41 0x6a]),
   ([writtenType 0x41], [keepsOldNon3gppPath], [putsIe 0x41 0x3f]),
   ([writtenType 0x4f], [payloadTypeIs 7], [putsIe 0x4f 0x24])]
/-- What the UE leaves out: in a periodic registration, the 5GMM capability, the UE security capability, the S1 UE network capability, the Uplink data status, the Requested PEIPS assistance information and the Requested LP-WUSPS assistance information; the Requested PEIPS assistance information without its support, in an initial registration for emergency services, while registered for emergency services or with an emergency PDU session; the Requested LP-WUSPS assistance information without its support; the Requested T3512 value without the T3324 IE; the T3324 value when it does not ask for MICO mode or for the active time; the Non-3GPP path switching information when it does not ask to keep the old non-3GPP user plane; in the CONTROL PLANE SERVICE REQUEST, the Additional information when the payload container type is another than location services message container. -/
abbrev requestLeavesOut : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.6.3"⟩, ⟨"24.501", "8.2.6.4"⟩, ⟨"24.501", "8.2.6.7"⟩, ⟨"24.501", "8.2.6.8"⟩, ⟨"24.501", "8.2.6.24"⟩, ⟨"24.501", "8.2.6.38"⟩, ⟨"24.501", "8.2.6.39"⟩, ⟨"24.501", "8.2.6.41"⟩, ⟨"24.501", "8.2.6.43"⟩, ⟨"24.501", "8.2.30.10"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestLeavesOutCases
  demands x := x.done = false
  respected := { facts := [(writtenType 0x41, true), (registrationType 3, true)], deed := putsIe 0x41 0x10, done := false }
  broken := { facts := [(writtenType 0x41, true), (registrationType 3, true)], deed := putsIe 0x41 0x10, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestLeavesOut.watch : Watch requestLeavesOut where read := fun es => onlyAbout (requestLeavesOutCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `completeSorSupport`: the message type and the facts that hold, those known not to hold, the deeds. -/
def completeSorSupportCases : List StepCase :=
  [([writtenType 0x43, carriesIe 0x73, supportsSorCmciMe], [], [indicatesSorCmci])]
/-- A SOR transparent container that the UE sends in REGISTRATION COMPLETE says whether its ME supports SOR-CMCI: the MSSI bit is set when it does. -/
abbrev completeSorSupport : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.8.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase completeSorSupportCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x43, true), (carriesIe 0x73, true), (supportsSorCmciMe, true)], deed := indicatesSorCmci, done := true }
  broken := { facts := [(writtenType 0x43, true), (carriesIe 0x73, true), (supportsSorCmciMe, true)], deed := indicatesSorCmci, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completeSorSupport.watch : Watch completeSorSupport where read := fun es => onlyAbout (completeSorSupportCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `completeSorNoSupport`: the message type and the facts that hold, those known not to hold, the deeds. -/
def completeSorNoSupportCases : List StepCase :=
  [([writtenType 0x43, carriesIe 0x73], [supportsSorCmciMe], [indicatesSorCmci])]
/-- And the MSSI bit is not set when its ME does not support SOR-CMCI. -/
abbrev completeSorNoSupport : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.8.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase completeSorNoSupportCases
  demands x := x.done = false
  respected := { facts := [(writtenType 0x43, true), (carriesIe 0x73, true), (supportsSorCmciMe, false)], deed := indicatesSorCmci, done := false }
  broken := { facts := [(writtenType 0x43, true), (carriesIe 0x73, true), (supportsSorCmciMe, false)], deed := indicatesSorCmci, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completeSorNoSupport.watch : Watch completeSorNoSupport where read := fun es => onlyAbout (completeSorNoSupportCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `completeMaySor`: the message type and the facts that hold, those known not to hold, the deeds. -/
def completeMaySorCases : List StepCase :=
  [([writtenType 0x43], [], [putsIe 0x43 0x73])]
/-- The UE may send a SOR transparent container in REGISTRATION COMPLETE, as acknowledgement of the one received in REGISTRATION ACCEPT. -/
abbrev completeMaySor : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.8.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase completeMaySorCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x43, true)], deed := putsIe 0x43 0x73, done := true }
  broken := { facts := [(writtenType 0x43, true)], deed := putsIe 0x43 0x73, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def completeMaySor.watch : Watch completeMaySor where read := fun es => onlyAbout (completeMaySorCases.flatMap (·.2.2)) (writtenSteps isUe es)

/-- The cases of `acceptAbsentAsZero`: the message type and the facts that hold, those known not to hold, the deeds. -/
def acceptAbsentAsZeroCases : List StepCase :=
  [([writtenType 0x42], [carriesIe 0x21], [takesAsZero 0x21]),
   ([writtenType 0x42], [carriesIe 0xd0], [takesAsZero 0xd0])]
/-- A UE that gets a REGISTRATION ACCEPT without the 5GS network feature support IE, or without the Non-3GPP NW policies IE, takes it as such an IE whose value part has all its bits at zero. -/
abbrev acceptAbsentAsZero : Rule (Step readsNas) where
  sources := [⟨"24.501", "8.2.7.8"⟩, ⟨"24.501", "8.2.7.26"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase acceptAbsentAsZeroCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x42, true), (carriesIe 0x21, false)], deed := takesAsZero 0x21, done := true }
  broken := { facts := [(writtenType 0x42, true), (carriesIe 0x21, false)], deed := takesAsZero 0x21, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptAbsentAsZero.watch : Watch acceptAbsentAsZero where read := fun es => onlyAbout (acceptAbsentAsZeroCases.flatMap (·.2.2)) (readSteps isUe es)

/-- The cases of `acceptUnknownInContainer`: the message type and the facts that hold, those known not to hold, the deeds. -/
def acceptUnknownInContainerCases : List StepCase :=
  [([writtenType 0x42, containerHasOther], [], [appliesHandling "7.6.4.1"])]
/-- A UE that finds in the Registration accept type 6 IE container an IEI that its table does not list handles it as 7.6.4.1 says. -/
abbrev acceptUnknownInContainer : Rule (Step readsNas) where
  sources := [⟨"24.501", "8.2.7.54.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase acceptUnknownInContainerCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x42, true), (containerHasOther, true)], deed := appliesHandling "7.6.4.1", done := true }
  broken := { facts := [(writtenType 0x42, true), (containerHasOther, true)], deed := appliesHandling "7.6.4.1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptUnknownInContainer.watch : Watch acceptUnknownInContainer where read := fun es => onlyAbout (acceptUnknownInContainerCases.flatMap (·.2.2)) (readSteps isUe es)


/-- The UE sends CONTROL PLANE SERVICE REQUEST when it uses 5GS services with control plane CIoT 5GS optimization. -/
abbrev controlPlaneRequestWhenUsing : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.30.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (writtenType 0x4f) ∧ (x.is usesControlPlane ∨ x.isNot usesControlPlane) ∧ x.concerns [putsIe 0x4f 0x71]
  demands x := x.is usesControlPlane
  respected := { facts := [(writtenType 0x4f, true), (usesControlPlane, true)], deed := putsIe 0x4f 0x71, done := true }
  broken := { facts := [(writtenType 0x4f, true), (usesControlPlane, false)], deed := putsIe 0x4f 0x71, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def controlPlaneRequestWhenUsing.watch : Watch controlPlaneRequestWhenUsing where read := fun es => onlyAbout [putsIe 0x4f 0x71] (writtenSteps isUe es)

end FiveG.Nas
