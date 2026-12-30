import FiveG.Nas.Messages.Vocabulary

/-! What the AMF puts in REGISTRATION ACCEPT, REGISTRATION REJECT and RELAY KEY ACCEPT (24.501 8.2.7, 8.2.9, 8.2.35). -/
namespace FiveG.Nas
open FiveG.NrRlc (Octets)

/-- The cases of `acceptSliceIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def acceptSliceIesCases : List StepCase :=
  [([writtenType 0x42, allowsRequestedNoNssaa], [], [putsIe 0x42 0x15]),
   ([writtenType 0x42, allowsRequestedFreeOfNssaa], [], [putsIe 0x42 0x15]),
   ([writtenType 0x42, nssaaPassedForRequested], [], [putsIe 0x42 0x15]),
   ([writtenType 0x42, noRequestedAllowed, networkWithoutNssaa], [registeringForOnboarding], [putsIe 0x42 0x15]),
   ([writtenType 0x42, noRequestedAllowed, networkWithoutNssaa], [registeredForOnboarding], [putsIe 0x42 0x15]),
   ([writtenType 0x42, noRequestedAllowed, defaultFreeOfNssaa], [registeringForOnboarding], [putsIe 0x42 0x15]),
   ([writtenType 0x42, noRequestedAllowed, defaultFreeOfNssaa], [registeredForOnboarding], [putsIe 0x42 0x15]),
   ([writtenType 0x42, slicingSubscriptionChanged], [], [putsIe 0x42 0x90])]
/-- The AMF puts the Allowed NSSAI in REGISTRATION ACCEPT when it allows S-NSSAIs of the requested NSSAI in a network without NSSAA, or allows requested S-NSSAIs that need no NSSAA, or NSSAA succeeded for requested S-NSSAIs; and, when the request is not one for onboarding services in SNPN or the UE is not registered for them, when the request had no requested NSSAI or none of it is allowed, and the network does not support NSSAA or has default S-NSSAIs free of NSSAA. It puts the Network slicing indication when the slicing subscription of the user changed in the UDM. -/
abbrev acceptSliceIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.7.5"⟩, ⟨"24.501", "8.2.7.14"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase acceptSliceIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x42, true), (allowsRequestedNoNssaa, true)], deed := putsIe 0x42 0x15, done := true }
  broken := { facts := [(writtenType 0x42, true), (allowsRequestedNoNssaa, true)], deed := putsIe 0x42 0x15, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptSliceIes.watch : Watch acceptSliceIes where read := fun es => onlyAbout (acceptSliceIesCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

/-- The cases of `acceptAnswerIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def acceptAnswerIesCases : List StepCase :=
  [([writtenType 0x42, micoCame, takesMico], [], [putsIe 0x42 0xb0]),
   ([writtenType 0x42, drxCame], [], [putsIe 0x42 0x51]),
   ([writtenType 0x42, drxNbCame], [], [putsIe 0x42 0x29]),
   ([writtenType 0x42, edrxCame, grantsEdrx], [], [putsIe 0x42 0x6e]),
   ([writtenType 0x42, activeTimeCame, acceptsMicoAndActiveTime], [], [putsIe 0x42 0x6a]),
   ([writtenType 0x42, nbN1, cpOptimizationAsked, acceptsAskedCiot, truncatedConfigured], [], [putsIe 0x42 0x1b]),
   ([writtenType 0x42, supportsWus, networkWus], [emergencyRegistrationAnswered, emergencySessionEstablished], [putsIe 0x42 0x1c]),
   ([writtenType 0x42, uuaaTriggered, supportsUas], [], [putsIe 0x42 0x7b])]
/-- What the AMF puts in REGISTRATION ACCEPT in answer to what the UE asked: the MICO indication when the request had it and the network supports and accepts MICO mode; the Negotiated DRX parameters, and those of NB-N1 mode, when the request had their requested IE; the Negotiated extended DRX parameters when the request had its requested IE and the network supports and accepts eDRX; the T3324 value when the UE asked for an active time and the AMF accepts MICO mode and the active time; the Truncated 5G-S-TMSI configuration in NB-N1 mode when the UE asked for control plane CIoT 5GS optimization in the 5GS update type IE, the AMF accepts it, and the network is set to give it; the Negotiated WUS assistance information when the UE supports it, the AMF supports and accepts it, the UE does not register initially for emergency services and has no emergency PDU session; the Service-level-AA container when UUAA is triggered for a UE supporting UAS services. -/
abbrev acceptAnswerIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.7.13"⟩, ⟨"24.501", "8.2.7.25"⟩, ⟨"24.501", "8.2.7.27"⟩, ⟨"24.501", "8.2.7.30"⟩, ⟨"24.501", "8.2.7.37"⟩, ⟨"24.501", "8.2.7.38"⟩, ⟨"24.501", "8.2.7.39"⟩, ⟨"24.501", "8.2.7.41"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase acceptAnswerIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x42, true), (micoCame, true), (takesMico, true)], deed := putsIe 0x42 0xb0, done := true }
  broken := { facts := [(writtenType 0x42, true), (micoCame, true), (takesMico, true)], deed := putsIe 0x42 0xb0, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptAnswerIes.watch : Watch acceptAnswerIes where read := fun es => onlyAbout (acceptAnswerIesCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

/-- The cases of `acceptStateIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def acceptStateIesCases : List StepCase :=
  [([writtenType 0x42, showsNetworkSessions], [], [putsIe 0x42 0x50]),
   ([writtenType 0x42, uplinkStatusCame], [], [putsIe 0x42 0x26]),
   ([writtenType 0x42, allowedStatusCame, reestablishableOver3gpp], [], [putsIe 0x42 0x26]),
   ([writtenType 0x42, ladnAreasHere], [], [putsIe 0x42 0x79]),
   ([writtenType 0x42, supportsLadnPerSlice, extendedLadnAreasHere], [], [putsIe 0x42 0x7d, containerCarries 1]),
   ([writtenType 0x42, over .gpp], [periodicRequested], [putsIe 0x42 0x5e]),
   ([writtenType 0x42, madeBearerStatus, supportsN26], [], [putsIe 0x42 0x60]),
   ([writtenType 0x42, supportsEquivalentSnpns, servingSnpnChanged], [], [putsIe 0x42 0x32]),
   ([writtenType 0x42, inclusionModeByPolicy], [], [putsIe 0x42 0xa0]),
   ([writtenType 0x42, givesPeipsNow], [], [putsIe 0x42 0x33]),
   ([writtenType 0x42, givesLpWuspsNow], [], [putsIe 0x42 0x64])]
/-- What the AMF puts in REGISTRATION ACCEPT about the state of the UE: the PDU session status when it has to show which PDU sessions of the access are active in the network; the PDU session reactivation result when the request had the Uplink data status IE, or had the Allowed PDU session status IE with a PDU session whose user-plane resources can be re-established over 3GPP access; the LADN information when there are valid LADN service areas for subscribed DNNs in the registration area; in the type 6 IE container, the Extended LADN information when the UE supports LADN per DNN and S-NSSAI and there are such areas for its subscribed DNNs and S-NSSAIs; the T3512 value in a registration over 3GPP access that is not a periodic one; the EPS bearer context status when the network made such information at the change from S1 mode and supports N26; the NID when the UE supports equivalent SNPNs and the serving SNPN changes; the NSSAI inclusion mode when operator policy asks for it; the Negotiated PEIPS and LP-WUSPS assistance information when the network has to give them. -/
abbrev acceptStateIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.7.9"⟩, ⟨"24.501", "8.2.7.10"⟩, ⟨"24.501", "8.2.7.12"⟩, ⟨"24.501", "8.2.7.16"⟩, ⟨"24.501", "8.2.7.23"⟩, ⟨"24.501", "8.2.7.26A"⟩, ⟨"24.501", "8.2.7.42"⟩, ⟨"24.501", "8.2.7.53"⟩, ⟨"24.501", "8.2.7.54.2"⟩, ⟨"24.501", "8.2.7.63"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase acceptStateIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x42, true), (showsNetworkSessions, true)], deed := putsIe 0x42 0x50, done := true }
  broken := { facts := [(writtenType 0x42, true), (showsNetworkSessions, true)], deed := putsIe 0x42 0x50, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptStateIes.watch : Watch acceptStateIes where read := fun es => onlyAbout (acceptStateIesCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

/-- The cases of `acceptShouldIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def acceptShouldIesCases : List StepCase :=
  [([writtenType 0x42, givesUnavailabilityParameters], [], [putsIe 0x42 0x3c])]
/-- The network puts the Unavailability configuration in REGISTRATION ACCEPT when it has to give parameters of the unavailability period. -/
abbrev acceptShouldIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.7.59"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.inCase acceptShouldIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x42, true), (givesUnavailabilityParameters, true)], deed := putsIe 0x42 0x3c, done := true }
  broken := { facts := [(writtenType 0x42, true), (givesUnavailabilityParameters, true)], deed := putsIe 0x42 0x3c, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptShouldIes.watch : Watch acceptShouldIes where read := fun es => onlyAbout (acceptShouldIesCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

/-- The cases of `acceptMayAssign`: the message type and the facts that hold, those known not to hold, the deeds. -/
def acceptMayAssignCases : List StepCase :=
  [([writtenType 0x42, assignsGuti], [], [putsIe 0x42 0x77]),
   ([writtenType 0x42, assignsEquivalentPlmns], [], [putsIe 0x42 0x4a]),
   ([writtenType 0x42, hasTaiListToGive], [], [putsIe 0x42 0x54]),
   ([writtenType 0x42, tellsFeatures], [], [putsIe 0x42 0x21]),
   ([writtenType 0x42, assignsServiceArea], [], [putsIe 0x42 0x27]),
   ([writtenType 0x42, over .gpp, periodicRequested], [], [putsIe 0x42 0x5e]),
   ([writtenType 0x42, givesT3502], [], [putsIe 0x42 0x16]),
   ([writtenType 0x42], [], [putsIe 0x42 0x34, putsIe 0x42 0x7a, putsIe 0x42 0x73]),
   ([writtenType 0x42, changesAccessCategories], [], [putsIe 0x42 0x76]),
   ([writtenType 0x42, tellsAdditionalResult], [], [putsIe 0x42 0x35]),
   ([writtenType 0x42, hasNssrgToGive], [], [putsIe 0x42 0x70]),
   ([writtenType 0x42, givesRoamingWaitRange], [], [putsIe 0x42 0x14]),
   ([writtenType 0x42, givesReturnWaitRange], [], [putsIe 0x42 0x2c]),
   ([writtenType 0x42, allowedPlmnAmf, givesDisasterList], [], [putsIe 0x42 0x13]),
   ([writtenType 0x42, amfOfSnpn, assignsEquivalentSnpns], [], [putsIe 0x42 0x3d]),
   ([writtenType 0x42, hasAlternativeNssai], [], [putsIe 0x42 0x4c]),
   ([writtenType 0x42, hasCoverageOffset], [], [putsIe 0x42 0x4f]),
   ([writtenType 0x42, tellsAuthorizedFeatures], [], [putsIe 0x42 0x5c]),
   ([writtenType 0x42, givesOnDemandNssai], [], [putsIe 0x42 0x61]),
   ([writtenType 0x42, showsLpWusStatus], [], [putsIe 0x42 0x80])]
/-- What the network may put in REGISTRATION ACCEPT to give the UE something new: a 5G-GUTI, a list of equivalent PLMNs, a TAI list, service area restrictions, the 5GS network feature support, a T3502 value, operator-defined access category definitions to add or delete, the T3512 value in a periodic registration over 3GPP access, the 5GS additional request result, NSSRG information for the configured NSSAI, the two disaster wait ranges, the list of PLMNs for disaster condition from an AMF of an allowed PLMN, equivalent SNPNs from an AMF of an SNPN, the alternative NSSAI, the discontinuous coverage maximum time offset, the feature authorization indication, the on-demand NSSAI, the LP-WUS status; and at its choice the emergency number lists and the SOR transparent container. -/
abbrev acceptMayAssign : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.7.2"⟩, ⟨"24.501", "8.2.7.3"⟩, ⟨"24.501", "8.2.7.4"⟩, ⟨"24.501", "8.2.7.8"⟩, ⟨"24.501", "8.2.7.15"⟩, ⟨"24.501", "8.2.7.16"⟩, ⟨"24.501", "8.2.7.18"⟩, ⟨"24.501", "8.2.7.19"⟩, ⟨"24.501", "8.2.7.20"⟩, ⟨"24.501", "8.2.7.21"⟩, ⟨"24.501", "8.2.7.24"⟩, ⟨"24.501", "8.2.7.43"⟩, ⟨"24.501", "8.2.7.44"⟩, ⟨"24.501", "8.2.7.45"⟩, ⟨"24.501", "8.2.7.46"⟩, ⟨"24.501", "8.2.7.47"⟩, ⟨"24.501", "8.2.7.52"⟩, ⟨"24.501", "8.2.7.56"⟩, ⟨"24.501", "8.2.7.57"⟩, ⟨"24.501", "8.2.7.60"⟩, ⟨"24.501", "8.2.7.61"⟩, ⟨"24.501", "8.2.7.64"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase acceptMayAssignCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x42, true), (assignsGuti, true)], deed := putsIe 0x42 0x77, done := true }
  broken := { facts := [(writtenType 0x42, true), (assignsGuti, true)], deed := putsIe 0x42 0x77, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptMayAssign.watch : Watch acceptMayAssign where read := fun es => onlyAbout (acceptMayAssignCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

/-- The cases of `acceptMayInform`: the message type and the facts that hold, those known not to hold, the deeds. -/
def acceptMayInformCases : List StepCase :=
  [([writtenType 0x42, rejectsRequested], [], [putsIe 0x42 0x11]),
   ([writtenType 0x44, rejectsRequested], [], [putsIe 0x44 0x69]),
   ([writtenType 0x42, rejectsRequested, supportsExtendedRejectedNssai], [], [putsIe 0x42 0x68]),
   ([writtenType 0x44, rejectsRequested, supportsExtendedRejectedNssai], [], [putsIe 0x44 0x68]),
   ([writtenType 0x42, hasNewConfigured], [registeringForOnboarding, registeredForOnboarding], [putsIe 0x42 0x31]),
   ([writtenType 0x42, carriesIe 0x26, someNotReestablished], [], [putsIe 0x42 0x72]),
   ([writtenType 0x42, hasNon3gppTimer], [], [putsIe 0x42 0x5d]),
   ([writtenType 0x42, sgcCame, hasGapTime], [], [putsIe 0x42 0x6c]),
   ([writtenType 0x42, cpDataCongestion, supportsControlPlane], [], [putsIe 0x42 0x6b]),
   ([writtenType 0x42, supportsRacs, networkRacs, assignsRacsId], [nbN1], [putsIe 0x42 0x67]),
   ([writtenType 0x42, supportsRacs, networkRacs, wantsRacsIdsDeleted], [nbN1], [putsIe 0x42 0xe0]),
   ([writtenType 0x42, givesPendingNssai], [], [putsIe 0x42 0x39]),
   ([writtenType 0x42, changesCagList], [], [putsIe 0x42 0x75]),
   ([writtenType 0x44, changesCagList], [], [putsIe 0x44 0x75]),
   ([writtenType 0x42, changesCagList, supportsExtendedCagList], [], [putsIe 0x42 0x71]),
   ([writtenType 0x44, changesCagList, supportsExtendedCagList], [], [putsIe 0x44 0x71]),
   ([writtenType 0x42, uuaaAlreadyGood, requestsUas], [], [putsIe 0x42 0x7b]),
   ([writtenType 0x42, uePutNsag3gpp], [], [putsIe 0x42 0x7c]),
   ([writtenType 0x42, knowsType6Understood], [], [putsIe 0x42 0x7d]),
   ([writtenType 0x42, knowsType6Understood, updatesLocationValidity], [], [containerCarries 2]),
   ([writtenType 0x42, knowsType6Understood, assignsPartiallyAllowed], [], [containerCarries 3]),
   ([writtenType 0x42, knowsType6Understood, assignsPartiallyRejected], [], [containerCarries 4]),
   ([writtenType 0x42, uePutRanTiming, givesRanTiming], [], [putsIe 0x42 0x4b]),
   ([writtenType 0x42, supportsTimeValidity, updatesTimeValidity], [], [putsIe 0x42 0x5b])]
/-- What the network may put in REGISTRATION ACCEPT or REJECT under a condition: the rejected NSSAI for requested S-NSSAIs that it rejects, and the Extended rejected NSSAI for them if the UE supports it; a new configured NSSAI when it has one to give and the UE neither registers nor is registered for onboarding services in SNPN; the PDU session reactivation result error cause with the reactivation result when some user-plane resources cannot be re-established; the non-3GPP de-registration timer value when it has one to give to a UE registered over non-3GPP access; T3447 when the UE said it supports service gap control and the 5GMM context holds a service gap time; T3448 when congestion control for user data over the control plane is active and the UE supports control plane CIoT 5GS optimization; the UE radio capability ID, or its deletion indication, when the UE is not in NB-N1 mode, both sides support RACS and the network has one to assign or wants them deleted; the pending NSSAI; a new CAG information list or its deletion, in the extended IE if the UE supports it; the Service-level-AA container when the 5GMM context holds a valid successful UUAA result and the UE asks for UAS services; the NSAG information when the UE set the NSAG bit over 3GPP access; the type 6 IE container when the network knows that the UE understands it, with the S-NSSAI location validity information, the partially allowed or partially rejected NSSAI; the RAN timing synchronization for a UE that set the RANtiming bit; the S-NSSAI time validity information if the UE supports it. -/
abbrev acceptMayInform : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.7.6"⟩, ⟨"24.501", "8.2.7.7"⟩, ⟨"24.501", "8.2.7.11"⟩, ⟨"24.501", "8.2.7.17"⟩, ⟨"24.501", "8.2.7.28"⟩, ⟨"24.501", "8.2.7.29"⟩, ⟨"24.501", "8.2.7.32"⟩, ⟨"24.501", "8.2.7.33"⟩, ⟨"24.501", "8.2.7.34"⟩, ⟨"24.501", "8.2.7.36"⟩, ⟨"24.501", "8.2.7.40"⟩, ⟨"24.501", "8.2.7.41"⟩, ⟨"24.501", "8.2.7.50"⟩, ⟨"24.501", "8.2.7.51"⟩, ⟨"24.501", "8.2.7.54.1"⟩, ⟨"24.501", "8.2.7.54.3"⟩, ⟨"24.501", "8.2.7.54.5"⟩, ⟨"24.501", "8.2.7.54.6"⟩, ⟨"24.501", "8.2.7.55"⟩, ⟨"24.501", "8.2.7.58"⟩, ⟨"24.501", "8.2.9.5"⟩, ⟨"24.501", "8.2.9.6"⟩, ⟨"24.501", "8.2.9.7"⟩, ⟨"24.501", "8.2.9.9"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase acceptMayInformCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x42, true), (rejectsRequested, true)], deed := putsIe 0x42 0x11, done := true }
  broken := { facts := [(writtenType 0x42, true), (rejectsRequested, true)], deed := putsIe 0x42 0x11, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptMayInform.watch : Watch acceptMayInform where read := fun es => onlyAbout (acceptMayInformCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

/-- The cases of `acceptLeavesOut`: the message type and the facts that hold, those known not to hold, the deeds. -/
def acceptLeavesOutCases : List StepCase :=
  [([writtenType 0x42], [supportsExtendedRejectedNssai], [putsIe 0x42 0x68]),
   ([writtenType 0x44], [supportsExtendedRejectedNssai], [putsIe 0x44 0x68]),
   ([writtenType 0x44], [supportsExtendedCagList], [putsIe 0x44 0x71]),
   ([writtenType 0x42], [supportsExtendedCagList], [putsIe 0x42 0x71]),
   ([writtenType 0x42, registeringForOnboarding], [], [putsIe 0x42 0x31]),
   ([writtenType 0x42, registeredForOnboarding], [], [putsIe 0x42 0x31]),
   ([writtenType 0x42], [carriesIe 0x26], [putsIe 0x42 0x72]),
   ([writtenType 0x42], [someNotReestablished], [putsIe 0x42 0x72]),
   ([writtenType 0x42, over .non], [], [putsIe 0x42 0xd0]),
   ([writtenType 0x42], [sgcCame], [putsIe 0x42 0x6c]),
   ([writtenType 0x42], [hasGapTime], [putsIe 0x42 0x6c]),
   ([writtenType 0x42], [cpDataCongestion], [putsIe 0x42 0x6b]),
   ([writtenType 0x42], [supportsControlPlane], [putsIe 0x42 0x6b]),
   ([writtenType 0x42, nbN1], [], [putsIe 0x42 0x67, putsIe 0x42 0xe0]),
   ([writtenType 0x42], [supportsRacs], [putsIe 0x42 0x67, putsIe 0x42 0xe0]),
   ([writtenType 0x42], [networkRacs], [putsIe 0x42 0x67, putsIe 0x42 0xe0]),
   ([writtenType 0x42], [allowedPlmnAmf], [putsIe 0x42 0x13]),
   ([writtenType 0x42], [over .gpp], [putsIe 0x42 0x5e]),
   ([writtenType 0x42], [uePutNsag3gpp], [putsIe 0x42 0x7c]),
   ([writtenType 0x42], [knowsType6Understood], [putsIe 0x42 0x7d]),
   ([writtenType 0x42], [amfOfSnpn], [putsIe 0x42 0x3d]),
   ([writtenType 0x42], [uePutRanTiming], [putsIe 0x42 0x4b]),
   ([writtenType 0x42], [supportsTimeValidity], [putsIe 0x42 0x5b])]
/-- What the network leaves out of REGISTRATION ACCEPT or REJECT: the Extended rejected NSSAI and the Extended CAG information list for a UE that does not support them; a configured NSSAI for a UE registering or registered for onboarding services in SNPN; the reactivation result error cause without the reactivation result, or when every user-plane resource can be re-established; the Non-3GPP NW policies in a registration over non-3GPP access; T3447 when the UE did not say it supports service gap control or the 5GMM context has no service gap time; T3448 when congestion control for user data over the control plane is not active or the UE does not support control plane CIoT 5GS optimization; the UE radio capability ID and its deletion indication in NB-N1 mode or when the UE or the network does not support RACS; the list of PLMNs to be used in disaster condition from an AMF that is not of an allowed PLMN; the T3512 value in a registration over non-3GPP access; the NSAG information when the UE did not set the NSAG bit over 3GPP access; the type 6 IE container when the network does not know that the UE understands it; equivalent SNPNs from an AMF that is not of an SNPN; the RAN timing synchronization for a UE that did not set the RANtiming bit; the S-NSSAI time validity information for a UE that does not support it. -/
abbrev acceptLeavesOut : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.7.7"⟩, ⟨"24.501", "8.2.7.11"⟩, ⟨"24.501", "8.2.7.16"⟩, ⟨"24.501", "8.2.7.26"⟩, ⟨"24.501", "8.2.7.28"⟩, ⟨"24.501", "8.2.7.29"⟩, ⟨"24.501", "8.2.7.32"⟩, ⟨"24.501", "8.2.7.33"⟩, ⟨"24.501", "8.2.7.40"⟩, ⟨"24.501", "8.2.7.47"⟩, ⟨"24.501", "8.2.7.50"⟩, ⟨"24.501", "8.2.7.51"⟩, ⟨"24.501", "8.2.7.52"⟩, ⟨"24.501", "8.2.7.54.1"⟩, ⟨"24.501", "8.2.7.55"⟩, ⟨"24.501", "8.2.7.58"⟩, ⟨"24.501", "8.2.9.7"⟩, ⟨"24.501", "8.2.9.9"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase acceptLeavesOutCases
  demands x := x.done = false
  respected := { facts := [(writtenType 0x42, true), (supportsExtendedRejectedNssai, false)], deed := putsIe 0x42 0x68, done := false }
  broken := { facts := [(writtenType 0x42, true), (supportsExtendedRejectedNssai, false)], deed := putsIe 0x42 0x68, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptLeavesOut.watch : Watch acceptLeavesOut where read := fun es => onlyAbout (acceptLeavesOutCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

/-- The cases of `rejectMayIes`: the message type and the facts that hold, those known not to hold, the deeds. -/
def rejectMayIesCases : List StepCase :=
  [([writtenType 0x44, congestionControl], [], [putsIe 0x44 0x5f]),
   ([writtenType 0x44, initialAnswered, givesT3502], [], [putsIe 0x44 0x16]),
   ([writtenType 0x44, givesReturnWaitRange], [], [putsIe 0x44 0x2c]),
   ([writtenType 0x44, writtenMmCause 78, givesLowerBound], [], [putsIe 0x44 0x3a]),
   ([writtenType 0x44, selectsBySliceN3iwf], [], [putsIe 0x44 0x3e]),
   ([writtenType 0x44, selectsBySliceTngf], [], [putsIe 0x44 0x4d]),
   ([writtenType 0x44, writtenMmCause 15, explainsCause15], [], [putsIe 0x44 0x62])]
/-- What the AMF may put in REGISTRATION REJECT: T3346 when general NAS level mobility management congestion control is active; T3502 in an initial registration; a new disaster return wait range; the Lower bound timer value with the 5GMM cause #78; the N3IWF identifier, or the TNAN information, if the UE supports slice-based N3IWF, or TNGF, selection; the Extended 5GMM cause with the 5GMM cause #15. -/
abbrev rejectMayIes : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.9.2"⟩, ⟨"24.501", "8.2.9.3"⟩, ⟨"24.501", "8.2.9.8"⟩, ⟨"24.501", "8.2.9.10"⟩, ⟨"24.501", "8.2.9.13"⟩, ⟨"24.501", "8.2.9.14"⟩, ⟨"24.501", "8.2.9.15"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.inCase rejectMayIesCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x44, true), (congestionControl, true)], deed := putsIe 0x44 0x5f, done := true }
  broken := { facts := [(writtenType 0x44, true), (congestionControl, true)], deed := putsIe 0x44 0x5f, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectMayIes.watch : Watch rejectMayIes where read := fun es => onlyAbout (rejectMayIesCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

/-- The cases of `rejectLeavesOut`: the message type and the facts that hold, those known not to hold, the deeds. -/
def rejectLeavesOutCases : List StepCase :=
  [([writtenType 0x44], [congestionControl], [putsIe 0x44 0x5f]),
   ([writtenType 0x44], [writtenMmCause 78], [putsIe 0x44 0x3a]),
   ([writtenType 0x44], [selectsBySliceN3iwf], [putsIe 0x44 0x3e]),
   ([writtenType 0x44], [selectsBySliceTngf], [putsIe 0x44 0x4d]),
   ([writtenType 0x44], [writtenMmCause 15], [putsIe 0x44 0x62]),
   ([writtenType 0x44], [initialAnswered], [putsIe 0x44 0x16])]
/-- What the AMF leaves out of REGISTRATION REJECT: T3346 when general NAS level mobility management congestion control is not active; the Lower bound timer value with another 5GMM cause than #78; the N3IWF identifier, or the TNAN information, if the UE does not support slice-based N3IWF, or TNGF, selection; the Extended 5GMM cause with another 5GMM cause than #15; T3502 outside an initial registration. -/
abbrev rejectLeavesOut : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.9.2"⟩, ⟨"24.501", "8.2.9.3"⟩, ⟨"24.501", "8.2.9.10"⟩, ⟨"24.501", "8.2.9.13"⟩, ⟨"24.501", "8.2.9.14"⟩, ⟨"24.501", "8.2.9.15"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase rejectLeavesOutCases
  demands x := x.done = false
  respected := { facts := [(writtenType 0x44, true), (congestionControl, false)], deed := putsIe 0x44 0x5f, done := false }
  broken := { facts := [(writtenType 0x44, true), (congestionControl, false)], deed := putsIe 0x44 0x5f, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectLeavesOut.watch : Watch rejectLeavesOut where read := fun es => onlyAbout (rejectLeavesOutCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

/-- The cases of `relayKeyEap`: the message type and the facts that hold, those known not to hold, the deeds. -/
def relayKeyEapCases : List StepCase :=
  [([writtenType 0x6a, eapSuccessFromAusf], [], [putsIe 0x6a 0x78])]
/-- The AMF puts the EAP message in RELAY KEY ACCEPT when the AUSF gave it an EAP-success message. -/
abbrev relayKeyEap : Rule (Step writesNas) where
  sources := [⟨"24.501", "8.2.35.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.inCase relayKeyEapCases
  demands x := x.done = true
  respected := { facts := [(writtenType 0x6a, true), (eapSuccessFromAusf, true)], deed := putsIe 0x6a 0x78, done := true }
  broken := { facts := [(writtenType 0x6a, true), (eapSuccessFromAusf, true)], deed := putsIe 0x6a 0x78, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def relayKeyEap.watch : Watch relayKeyEap where read := fun es => onlyAbout (relayKeyEapCases.flatMap (·.2.2)) (writtenSteps isNetwork es)

end FiveG.Nas
