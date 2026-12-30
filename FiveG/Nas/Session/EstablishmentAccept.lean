import FiveG.Nas.Session.EstablishmentVocabulary

/-! What the SMF puts in the PDU SESSION ESTABLISHMENT ACCEPT, and what it takes from the request when it accepts it (24.501 6.4.1.3). -/
namespace FiveG.Nas

def sendsTheAcceptCases : List StepCase :=
  [([], [], [sendsAccept])]

/-- When the network accepts the connectivity with the DN, the SMF creates and sends a PDU SESSION ESTABLISHMENT ACCEPT. -/
abbrev sendsTheAccept : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase sendsTheAcceptCases
  demands x := x.done = true
  respected := { facts := [], deed := sendsAccept, done := true }
  broken := { facts := [], deed := sendsAccept, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sendsTheAccept.watch : Watch sendsTheAccept where read := fun es => onlyAbout (sendsTheAcceptCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def noRestrictionCheckForEmergencyCases : List StepCase :=
  [([estRequestTypeIs initialEmergency], [], [checksRestrictions])]

/-- For a request of an emergency PDU session, the network does not check service area restrictions or subscription restrictions. -/
abbrev noRestrictionCheckForEmergency : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.inCase noRestrictionCheckForEmergencyCases
  demands x := x.done = false
  respected := { facts := [(estRequestTypeIs initialEmergency, true)], deed := checksRestrictions, done := false }
  broken := { facts := [(estRequestTypeIs initialEmergency, true)], deed := checksRestrictions, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRestrictionCheckForEmergency.watch : Watch noRestrictionCheckForEmergency where read := fun es => onlyAbout (noRestrictionCheckForEmergencyCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def givesAuthorizedRulesCases : List StepCase :=
  [([], [], [accSets "Authorized QoS rules" "the authorized QoS rules of the PDU session", keepsFilterMaximum])]

/-- The SMF sets the Authorized QoS rules IE to the authorized QoS rules of the PDU session, also for a handover between accesses where they do not change, and keeps their packet filters within the maximum number the UE supports for the PDU session. -/
abbrev givesAuthorizedRules : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesAuthorizedRulesCases
  demands x := x.done = true
  respected := { facts := [], deed := accSets "Authorized QoS rules" "the authorized QoS rules of the PDU session", done := true }
  broken := { facts := [], deed := accSets "Authorized QoS rules" "the authorized QoS rules of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesAuthorizedRules.watch : Watch givesAuthorizedRules where read := fun es => onlyAbout (givesAuthorizedRulesCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def mayGiveDescriptionsCases : List StepCase :=
  [([], [], [accSets authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session"])]

/-- It may give in the accept the authorized QoS flow descriptions of the PDU session. -/
abbrev mayGiveDescriptions : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveDescriptionsCases
  demands x := x.done = true
  respected := { facts := [], deed := accSets authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session", done := true }
  broken := { facts := [], deed := accSets authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveDescriptions.watch : Watch mayGiveDescriptions where read := fun es => onlyAbout (mayGiveDescriptionsCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesDescriptionsWhenNeededCases : List StepCase :=
  [([gbrInRules], [], [accSets authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session"]),
   ([qfiNot5qi], [], [accSets authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session"]),
   ([flowMappable], [], [accSets authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session"]),
   ([relayFlow], [], [accSets authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session"])]

/-- It does so when the authorized QoS rules have a GBR QoS flow, a QFI is not the 5QI of its QoS flow, a QoS flow can be mapped to an EPS bearer, or a QoS flow is of a PDU session used for relaying. -/
abbrev givesDescriptionsWhenNeeded : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesDescriptionsWhenNeededCases
  demands x := x.done = true
  respected := { facts := [(gbrInRules, true)], deed := accSets authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session", done := true }
  broken := { facts := [(gbrInRules, true)], deed := accSets authorizedDescriptionsIe "the authorized QoS flow descriptions of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesDescriptionsWhenNeeded.watch : Watch givesDescriptionsWhenNeeded where read := fun es => onlyAbout (givesDescriptionsWhenNeededCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def emergencyQosDescriptionsCases : List StepCase :=
  [([estRequestTypeIs initialEmergency], [], [accSets authorizedDescriptionsIe "by the QoS parameters of emergency services of 23.501 5.16.4"])]

/-- For the request type initial emergency request, the SMF sets the Authorized QoS flow descriptions IE by the QoS parameters of emergency services of 23.501 5.16.4. -/
abbrev emergencyQosDescriptions : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase emergencyQosDescriptionsCases
  demands x := x.done = true
  respected := { facts := [(estRequestTypeIs initialEmergency, true)], deed := accSets authorizedDescriptionsIe "by the QoS parameters of emergency services of 23.501 5.16.4", done := true }
  broken := { facts := [(estRequestTypeIs initialEmergency, true)], deed := accSets authorizedDescriptionsIe "by the QoS parameters of emergency services of 23.501 5.16.4", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyQosDescriptions.watch : Watch emergencyQosDescriptions where read := fun es => onlyAbout (emergencyQosDescriptionsCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesMappedContextsCases : List StepCase :=
  [([interworks], [], [accSets "Mapped EPS bearer contexts" "the EPS bearer contexts mapped from the QoS flows", accSets "EPS bearer identity of the authorized QoS flow descriptions" "that of each QoS flow transferable to EPS", storesFlowAssociations])]

/-- When interworking with EPS is supported for the PDU session, the SMF sets the Mapped EPS bearer contexts IE to the EPS bearer contexts mapped from its QoS flows and the EPS bearer identity of each QoS flow that can be transferred to EPS in the authorized QoS flow descriptions, and stores the association of each such QoS flow with its mapped EPS bearer context. -/
abbrev givesMappedContexts : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesMappedContextsCases
  demands x := x.done = true
  respected := { facts := [(interworks, true)], deed := accSets "Mapped EPS bearer contexts" "the EPS bearer contexts mapped from the QoS flows", done := true }
  broken := { facts := [(interworks, true)], deed := accSets "Mapped EPS bearer contexts" "the EPS bearer contexts mapped from the QoS flows", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesMappedContexts.watch : Watch givesMappedContexts where read := fun es => onlyAbout (givesMappedContextsCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def selectsSscModeCases : List StepCase :=
  [([sscAsked], [emergencySession], [accSets "Selected SSC mode" "the SSC mode of the request"]),
   ([], [sscAsked, emergencySession], [accSets "Selected SSC mode" "the default SSC mode of the subscription for the DN, or that of the SMF configuration"]),
   ([emergencySession], [], [accSets "Selected SSC mode" "SSC mode 1"])]

/-- The selected SSC mode IE is the SSC mode of the request, by PDU session type, subscription and SMF configuration; without SSC mode in the request, the default SSC mode of the subscription for the DN or that of the SMF configuration; SSC mode 1 for an emergency PDU session. -/
abbrev selectsSscMode : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase selectsSscModeCases
  demands x := x.done = true
  respected := { facts := [(sscAsked, true), (emergencySession, false)], deed := accSets "Selected SSC mode" "the SSC mode of the request", done := true }
  broken := { facts := [(sscAsked, true), (emergencySession, false)], deed := accSets "Selected SSC mode" "the SSC mode of the request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def selectsSscMode.watch : Watch selectsSscMode where read := fun es => onlyAbout (selectsSscModeCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def noSscMode3SelectedCases : List StepCase :=
  [([sessionType "Ethernet"], [emergencySession], [accSets "Selected SSC mode" "SSC mode 3"]),
   ([sessionType "Unstructured"], [emergencySession], [accSets "Selected SSC mode" "SSC mode 3"])]

/-- For a non-emergency PDU session of Ethernet or Unstructured type, the selected SSC mode is SSC mode 1 or 2, never SSC mode 3. -/
abbrev noSscMode3Selected : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noSscMode3SelectedCases
  demands x := x.done = false
  respected := { facts := [(sessionType "Ethernet", true), (emergencySession, false)], deed := accSets "Selected SSC mode" "SSC mode 3", done := false }
  broken := { facts := [(sessionType "Ethernet", true), (emergencySession, false)], deed := accSets "Selected SSC mode" "SSC mode 3", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSscMode3Selected.watch : Watch noSscMode3Selected where read := fun es => onlyAbout (noSscMode3SelectedCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesSliceAndDnnCases : List StepCase :=
  [([], [emergencySession, registeredForOnboarding], [accSets sliceIe "the S-NSSAI of the PDU session", accSets dnnIe "the DNN determined by the AMF"]),
   ([mappedSlicesProvided], [emergencySession, registeredForOnboarding], [accSets mappedSliceIe "the mapped S-NSSAI of the PDU session"])]

/-- For a non-emergency PDU session of a UE not registered for onboarding services in SNPN, the S-NSSAI IE is the S-NSSAI of the PDU session with its mapped S-NSSAI when mapped S-NSSAIs are provided, and the DNN IE the DNN determined by the AMF. -/
abbrev givesSliceAndDnn : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesSliceAndDnnCases
  demands x := x.done = true
  respected := { facts := [(emergencySession, false), (registeredForOnboarding, false)], deed := accSets sliceIe "the S-NSSAI of the PDU session", done := true }
  broken := { facts := [(emergencySession, false), (registeredForOnboarding, false)], deed := accSets sliceIe "the S-NSSAI of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesSliceAndDnn.watch : Watch givesSliceAndDnn where read := fun es => onlyAbout (givesSliceAndDnnCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def alternativeAsSliceCases : List StepCase :=
  [([alternativeFromAmf], [], [accSets sliceIe "the alternative S-NSSAI"])]

/-- Given an alternative S-NSSAI by the AMF, the S-NSSAI, or the mapped S-NSSAI if included, of the PDU session is the alternative S-NSSAI. -/
abbrev alternativeAsSlice : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase alternativeAsSliceCases
  demands x := x.done = true
  respected := { facts := [(alternativeFromAmf, true)], deed := accSets sliceIe "the alternative S-NSSAI", done := true }
  broken := { facts := [(alternativeFromAmf, true)], deed := accSets sliceIe "the alternative S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alternativeAsSlice.watch : Watch alternativeAsSlice where read := fun es => onlyAbout (alternativeAsSliceCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesSelectedTypeCases : List StepCase :=
  [([], [], [accSets "Selected PDU session type" "the PDU session type of the PDU session"]),
   ([typeAsked "IPv4v6"], [], [selectsIpVersion]),
   ([typeAsked "IPv4v6", limitedToIpv4], [], [accSets smCauseIe "#50"]),
   ([typeAsked "IPv4v6", limitedToIpv6], [], [accSets smCauseIe "#51"])]

/-- The Selected PDU session type IE is the PDU session type of the PDU session; for an IPv4v6 request it is IPv4, IPv6 or IPv4v6, with #50 when subscription or configuration limit the DNN to IPv4 only, or #51 to IPv6 only. -/
abbrev givesSelectedType : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesSelectedTypeCases
  demands x := x.done = true
  respected := { facts := [], deed := accSets "Selected PDU session type" "the PDU session type of the PDU session", done := true }
  broken := { facts := [], deed := accSets "Selected PDU session type" "the PDU session type of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesSelectedType.watch : Watch givesSelectedType where read := fun es => onlyAbout (givesSelectedTypeCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def wagfLinkLocalCases : List StepCase :=
  [([forFnRgByWagf, sessionType "IPv6"], [], [accIncludes "IPv6 link local address of the SMF in the PDU address IE"]),
   ([forFnRgByWagf, sessionType "IPv4v6"], [], [accIncludes "IPv6 link local address of the SMF in the PDU address IE"])]

/-- For a PDU session of the W-AGF on behalf of the FN-RG whose selected type is IPv6 or IPv4v6, the PDU address IE also has the IPv6 link local address of the SMF. -/
abbrev wagfLinkLocal : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase wagfLinkLocalCases
  demands x := x.done = true
  respected := { facts := [(forFnRgByWagf, true), (sessionType "IPv6", true)], deed := accIncludes "IPv6 link local address of the SMF in the PDU address IE", done := true }
  broken := { facts := [(forFnRgByWagf, true), (sessionType "IPv6", true)], deed := accIncludes "IPv6 link local address of the SMF in the PDU address IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfLinkLocal.watch : Watch wagfLinkLocal where read := fun es => onlyAbout (wagfLinkLocalCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesSessionAmbrCases : List StepCase :=
  [([], [], [accSets "Session-AMBR" "the session-AMBR of the PDU session"])]

/-- The Session-AMBR IE is the session-AMBR of the PDU session. -/
abbrev givesSessionAmbr : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesSessionAmbrCases
  demands x := x.done = true
  respected := { facts := [], deed := accSets "Session-AMBR" "the session-AMBR of the PDU session", done := true }
  broken := { facts := [], deed := accSets "Session-AMBR" "the session-AMBR of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesSessionAmbr.watch : Watch givesSessionAmbr where read := fun es => onlyAbout (givesSessionAmbrCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def takesUeQosCapabilitiesCases : List StepCase :=
  [([sessionType "IPv4", capabilityIs "RQoS" "Reflective QoS supported"], [], [takesRqos]),
   ([sessionType "IPv6", capabilityIs "RQoS" "Reflective QoS supported"], [], [takesRqos]),
   ([sessionType "IPv4v6", capabilityIs "RQoS" "Reflective QoS supported"], [], [takesRqos]),
   ([sessionType "Ethernet", capabilityIs "RQoS" "Reflective QoS supported"], [], [takesRqos]),
   ([sessionType "IPv4", filterNumberInRequest], [], [takesFilterNumber]),
   ([sessionType "IPv6", filterNumberInRequest], [], [takesFilterNumber]),
   ([sessionType "IPv4v6", filterNumberInRequest], [], [takesFilterNumber]),
   ([sessionType "Ethernet", filterNumberInRequest], [], [takesFilterNumber]),
   ([sessionType "IPv4"], [filterNumberInRequest], [takes16Filters]),
   ([sessionType "IPv6"], [filterNumberInRequest], [takes16Filters]),
   ([sessionType "IPv4v6"], [filterNumberInRequest], [takes16Filters]),
   ([sessionType "Ethernet"], [filterNumberInRequest], [takes16Filters])]

/-- For a selected type IPv4, IPv6, IPv4v6 or Ethernet, the SMF takes reflective QoS as supported for the QoS flows when the request had the RQoS bit set, and as maximum number of packet filters of the UE the number of the request, or 16 without it. -/
abbrev takesUeQosCapabilities : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase takesUeQosCapabilitiesCases
  demands x := x.done = true
  respected := { facts := [(sessionType "IPv4", true), (capabilityIs "RQoS" "Reflective QoS supported", true)], deed := takesRqos, done := true }
  broken := { facts := [(sessionType "IPv4", true), (capabilityIs "RQoS" "Reflective QoS supported", true)], deed := takesRqos, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesUeQosCapabilities.watch : Watch takesUeQosCapabilities where read := fun es => onlyAbout (takesUeQosCapabilitiesCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def mayGiveRqTimerInAcceptCases : List StepCase :=
  [([sessionType "IPv4", capabilityIs "RQoS" "Reflective QoS supported"], [], [accIncludes "RQ timer IE"]),
   ([sessionType "IPv6", capabilityIs "RQoS" "Reflective QoS supported"], [], [accIncludes "RQ timer IE"]),
   ([sessionType "IPv4v6", capabilityIs "RQoS" "Reflective QoS supported"], [], [accIncludes "RQ timer IE"]),
   ([sessionType "Ethernet", capabilityIs "RQoS" "Reflective QoS supported"], [], [accIncludes "RQ timer IE"])]

/-- With reflective QoS so supported, it may include the RQ timer IE. -/
abbrev mayGiveRqTimerInAccept : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveRqTimerInAcceptCases
  demands x := x.done = true
  respected := { facts := [(sessionType "IPv4", true), (capabilityIs "RQoS" "Reflective QoS supported", true)], deed := accIncludes "RQ timer IE", done := true }
  broken := { facts := [(sessionType "IPv4", true), (capabilityIs "RQoS" "Reflective QoS supported", true)], deed := accIncludes "RQ timer IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveRqTimerInAccept.watch : Watch mayGiveRqTimerInAccept where read := fun es => onlyAbout (mayGiveRqTimerInAcceptCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def mayGiveExtendedTagFiltersCases : List StepCase :=
  [([sessionType "Ethernet", capabilityIs "E8PCPDEI" "supported"], [], [accIncludes "QoS rules with extended 802.1Q C-TAG or S-TAG PCP/DEI packet filter components"])]

/-- For an Ethernet PDU session whose request had the E8PCPDEI bit set, the SMF may give QoS rules with extended 802.1Q C-TAG or S-TAG PCP/DEI packet filter components. -/
abbrev mayGiveExtendedTagFilters : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveExtendedTagFiltersCases
  demands x := x.done = true
  respected := { facts := [(sessionType "Ethernet", true), (capabilityIs "E8PCPDEI" "supported", true)], deed := accIncludes "QoS rules with extended 802.1Q C-TAG or S-TAG PCP/DEI packet filter components", done := true }
  broken := { facts := [(sessionType "Ethernet", true), (capabilityIs "E8PCPDEI" "supported", true)], deed := accIncludes "QoS rules with extended 802.1Q C-TAG or S-TAG PCP/DEI packet filter components", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveExtendedTagFilters.watch : Watch mayGiveExtendedTagFilters where read := fun es => onlyAbout (mayGiveExtendedTagFiltersCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def keepsIntegrityRatesCases : List StepCase :=
  [([], [], [takesRatesForLifetime])]

/-- The SMF takes the maximum data rates for user-plane integrity protection of the UE, uplink and downlink, as valid for the lifetime of the PDU session. -/
abbrev keepsIntegrityRates : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase keepsIntegrityRatesCases
  demands x := x.done = true
  respected := { facts := [], deed := takesRatesForLifetime, done := true }
  broken := { facts := [], deed := takesRatesForLifetime, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsIntegrityRates.watch : Watch keepsIntegrityRates where read := fun es => onlyAbout (keepsIntegrityRatesCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def takesMultiHomingCases : List StepCase :=
  [([sessionType "IPv6", capabilityIs "MH6-PDU" "Multi-homed IPv6 PDU session supported"], [], [takesMultiHomed]),
   ([sessionType "IPv4v6", capabilityIs "MH6-PDU" "Multi-homed IPv6 PDU session supported"], [], [takesMultiHomed])]

/-- For a selected type IPv6 or IPv4v6 whose request had the MH6-PDU bit set, the SMF takes the PDU session as allowed to use several IPv6 prefixes. -/
abbrev takesMultiHoming : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase takesMultiHomingCases
  demands x := x.done = true
  respected := { facts := [(sessionType "IPv6", true), (capabilityIs "MH6-PDU" "Multi-homed IPv6 PDU session supported", true)], deed := takesMultiHomed, done := true }
  broken := { facts := [(sessionType "IPv6", true), (capabilityIs "MH6-PDU" "Multi-homed IPv6 PDU session supported", true)], deed := takesMultiHomed, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesMultiHoming.watch : Watch takesMultiHoming where read := fun es => onlyAbout (takesMultiHomingCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesNetworkFeaturesCases : List StepCase :=
  [([sessionType "Ethernet", capabilityIs "EPT-S1" "Ethernet PDN type in S1 mode supported", nwEthernetS1], [], [accSets "EPT-S1 bit of the 5GSM network feature support" "Ethernet PDN type in S1 mode supported"]),
   ([ueNapsByAmf, smfSupportsNaps], [], [accSets "NAPS bit of the 5GSM network feature support" "non-3GPP access path switching supported"])]

/-- The SMF sets the EPT-S1 bit of the 5GSM network feature support IE for an Ethernet PDU session whose request had this bit, when the network supports Ethernet PDN type in S1 mode; and the NAPS bit when the AMF said the UE supports non-3GPP access path switching and the SMF supports it. -/
abbrev givesNetworkFeatures : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesNetworkFeaturesCases
  demands x := x.done = true
  respected := { facts := [(sessionType "Ethernet", true), (capabilityIs "EPT-S1" "Ethernet PDN type in S1 mode supported", true), (nwEthernetS1, true)], deed := accSets "EPT-S1 bit of the 5GSM network feature support" "Ethernet PDN type in S1 mode supported", done := true }
  broken := { facts := [(sessionType "Ethernet", true), (capabilityIs "EPT-S1" "Ethernet PDN type in S1 mode supported", true), (nwEthernetS1, true)], deed := accSets "EPT-S1 bit of the 5GSM network feature support" "Ethernet PDN type in S1 mode supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesNetworkFeatures.watch : Watch givesNetworkFeatures where read := fun es => onlyAbout (givesNetworkFeaturesCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def answersAlwaysOnCases : List StepCase :=
  [([alwaysOnNeeded], [], [accSets alwaysOnIe "Always-on PDU session required"]),
   ([alwaysOnAsked], [alwaysOnNeeded], [accSets alwaysOnIe "Always-on PDU session not allowed"])]

/-- When the SMF, by its policies and the Always-on PDU session requested IE, needs the PDU session always-on, it gives the Always-on PDU session indication IE set to required; otherwise it gives it set to not allowed if the UE asked always-on. -/
abbrev answersAlwaysOn : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase answersAlwaysOnCases
  demands x := x.done = true
  respected := { facts := [(alwaysOnNeeded, true)], deed := accSets alwaysOnIe "Always-on PDU session required", done := true }
  broken := { facts := [(alwaysOnNeeded, true)], deed := accSets alwaysOnIe "Always-on PDU session required", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersAlwaysOn.watch : Watch answersAlwaysOn where read := fun es => onlyAbout (answersAlwaysOnCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def noAlwaysOnIeUnaskedCases : List StepCase :=
  [([], [alwaysOnNeeded, alwaysOnAsked], [accIncludes alwaysOnIe])]

/-- If it does not need it always-on and the UE did not ask, the accept has no Always-on PDU session indication IE. -/
abbrev noAlwaysOnIeUnasked : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noAlwaysOnIeUnaskedCases
  demands x := x.done = false
  respected := { facts := [(alwaysOnNeeded, false), (alwaysOnAsked, false)], deed := accIncludes alwaysOnIe, done := false }
  broken := { facts := [(alwaysOnNeeded, false), (alwaysOnAsked, false)], deed := accIncludes alwaysOnIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAlwaysOnIeUnasked.watch : Watch noAlwaysOnIeUnasked where read := fun es => onlyAbout (noAlwaysOnIeUnaskedCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesAtsssContainerCases : List StepCase :=
  [([maSession], [choosesSingleAccess], [accIncludes "ATSSS container IE"]),
   ([upgradeAllowedAsked, choosesMaSession], [choosesSingleAccess], [accIncludes "ATSSS container IE"])]

/-- For an MA PDU session the SMF includes the ATSSS container IE as 24.193 says, also for a single access request with network upgrade allowed that it decides to establish as an MA PDU session. -/
abbrev givesAtsssContainer : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesAtsssContainerCases
  demands x := x.done = true
  respected := { facts := [(maSession, true), (choosesSingleAccess, false)], deed := accIncludes "ATSSS container IE", done := true }
  broken := { facts := [(maSession, true), (choosesSingleAccess, false)], deed := accIncludes "ATSSS container IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesAtsssContainer.watch : Watch givesAtsssContainer where read := fun es => onlyAbout (givesAtsssContainerCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def noAtsssWhenNotNeededCases : List StepCase :=
  [([secondAccessNoAtsssUpdate], [], [accIncludes "ATSSS container contents"]),
   ([upgradeAllowedAsked, choosesSingleAccess], [], [accIncludes "ATSSS container IE"])]

/-- It leaves out the ATSSS container contents for user-plane resources over the second access when the ATSSS parameters are not to be updated, and the ATSSS container IE when it decides to establish such a request as a single access PDU session. -/
abbrev noAtsssWhenNotNeeded : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noAtsssWhenNotNeededCases
  demands x := x.done = false
  respected := { facts := [(secondAccessNoAtsssUpdate, true)], deed := accIncludes "ATSSS container contents", done := false }
  broken := { facts := [(secondAccessNoAtsssUpdate, true)], deed := accIncludes "ATSSS container contents", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAtsssWhenNotNeeded.watch : Watch noAtsssWhenNotNeeded where read := fun es => onlyAbout (noAtsssWhenNotNeededCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesControlPlaneOnlyCases : List StepCase :=
  [([controlPlaneOnlyDecided], [], [accIncludes "Control plane only indication"])]

/-- When the network decides the PDU session is only for control plane CIoT 5GS optimization, the accept has the control plane only indication. -/
abbrev givesControlPlaneOnly : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesControlPlaneOnlyCases
  demands x := x.done = true
  respected := { facts := [(controlPlaneOnlyDecided, true)], deed := accIncludes "Control plane only indication", done := true }
  broken := { facts := [(controlPlaneOnlyDecided, true)], deed := accIncludes "Control plane only indication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesControlPlaneOnly.watch : Watch givesControlPlaneOnly where read := fun es => onlyAbout (givesControlPlaneOnlyCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def answersHeaderCompressionCases : List StepCase :=
  [([ipCompressionAsked, smfIpCompression], [], [accIncludes "IP header compression configuration IE"]),
   ([ethernetCompressionAsked, smfEthernetCompression], [], [accIncludes "Ethernet header compression configuration IE"])]

/-- When the UE gave an IP, or Ethernet, header compression configuration and the SMF supports this header compression for control plane CIoT 5GS optimization, the accept has the corresponding header compression configuration IE. -/
abbrev answersHeaderCompression : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase answersHeaderCompressionCases
  demands x := x.done = true
  respected := { facts := [(ipCompressionAsked, true), (smfIpCompression, true)], deed := accIncludes "IP header compression configuration IE", done := true }
  broken := { facts := [(ipCompressionAsked, true), (smfIpCompression, true)], deed := accIncludes "IP header compression configuration IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersHeaderCompression.watch : Watch answersHeaderCompression where read := fun es => onlyAbout (answersHeaderCompressionCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def answersMbsJoinInAcceptCases : List StepCase :=
  [([mbsJoinAsked, someJoinAllowed], [], [accIncludes "TMGI of each multicast MBS session allowed, with MBS decision MBS join is accepted"]),
   ([mbsJoinAsked, someJoinAllowed, mbsSecured], [], [accIncludes "MBS security container in the Received MBS information"]),
   ([mbsJoinAsked, someJoinAllowed, multicastFlowsNeeded], [], [accSets authorizedDescriptionsIe "with QoS flows dedicated to multicast"]),
   ([mbsJoinAsked, someJoinRefused], [], [accIncludes "TMGI of each multicast MBS session refused, with MBS decision MBS join is rejected and the rejection cause"]),
   ([mbsJoinAsked, sourceIpAsked], [], [accIncludes "Source and Destination IP address information with the TMGI"])]

/-- For a request to join multicast MBS sessions, the SMF puts in the Received MBS container the TMGI of each session the UE may join with the decision accepted, an MBS security container where security protection uses the control plane procedure, and QoS flows dedicated to multicast in the Authorized QoS flow descriptions IE when none exists or new ones are wanted; the TMGI of each session refused with the decision rejected and the reason as rejection cause; for source specific IP multicast addresses, the source and destination IP address information with the TMGI. -/
abbrev answersMbsJoinInAccept : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase answersMbsJoinInAcceptCases
  demands x := x.done = true
  respected := { facts := [(mbsJoinAsked, true), (someJoinAllowed, true)], deed := accIncludes "TMGI of each multicast MBS session allowed, with MBS decision MBS join is accepted", done := true }
  broken := { facts := [(mbsJoinAsked, true), (someJoinAllowed, true)], deed := accIncludes "TMGI of each multicast MBS session allowed, with MBS decision MBS join is accepted", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersMbsJoinInAccept.watch : Watch answersMbsJoinInAccept where read := fun es => onlyAbout (answersMbsJoinInAcceptCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def mayGiveMbsDetailsInAcceptCases : List StepCase :=
  [([mbsJoinAsked, someJoinAllowed], [], [accIncludes "MBS start time"]),
   ([mbsJoinAsked, refusedNotStarted], [], [accIncludes "MBS back-off timer value"]),
   ([mbsJoinAsked], [], [accIncludes "MBS service area of each multicast MBS session"])]

/-- It may give the MBS start time of a session allowed, an MBS back-off timer value for a session refused as not started or not starting soon, and the MBS service area of each session with its MBS TAI list, NR CGI list or both. -/
abbrev mayGiveMbsDetailsInAccept : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveMbsDetailsInAcceptCases
  demands x := x.done = true
  respected := { facts := [(mbsJoinAsked, true), (someJoinAllowed, true)], deed := accIncludes "MBS start time", done := true }
  broken := { facts := [(mbsJoinAsked, true), (someJoinAllowed, true)], deed := accIncludes "MBS start time", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveMbsDetailsInAccept.watch : Watch mayGiveMbsDetailsInAccept where read := fun es => onlyAbout (mayGiveMbsDetailsInAcceptCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def nsacOnlyForSomeExistingCases : List StepCase :=
  [([estRequestTypeIs existingSession], [asksHandover, asksEpsTransfer], [performsNsac]),
   ([estRequestTypeIs existingSession, asksEpsTransfer, epsCountingNeeded], [asksHandover], [performsNsac])]

/-- For the request type existing PDU session, the SMF performs no network slice admission control, except for a handover between accesses, and for a transfer of a PDN connection at an inter-system change from S1 mode when EPS counting is not required for the S-NSSAI. -/
abbrev nsacOnlyForSomeExisting : Rule (Step getsEstablishmentRequest) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase nsacOnlyForSomeExistingCases
  demands x := x.done = false
  respected := { facts := [(estRequestTypeIs existingSession, true), (asksHandover, false), (asksEpsTransfer, false)], deed := performsNsac, done := false }
  broken := { facts := [(estRequestTypeIs existingSession, true), (asksHandover, false), (asksEpsTransfer, false)], deed := performsNsac, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nsacOnlyForSomeExisting.watch : Watch nsacOnlyForSomeExisting where read := fun es => onlyAbout (nsacOnlyForSomeExistingCases.flatMap (·.2.2)) (networkSteps getsEstablishmentRequest .whole es)

def removesFromMbsAtHandoverCases : List StepCase :=
  [([movesToNon3gpp, mbsAssociated], [], [takesRemovedFromMbs])]

/-- For a handover from 3GPP access to non-3GPP access of a PDU session with multicast MBS sessions, the SMF takes the UE as removed from them. -/
abbrev removesFromMbsAtHandover : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase removesFromMbsAtHandoverCases
  demands x := x.done = true
  respected := { facts := [(movesToNon3gpp, true), (mbsAssociated, true)], deed := takesRemovedFromMbs, done := true }
  broken := { facts := [(movesToNon3gpp, true), (mbsAssociated, true)], deed := takesRemovedFromMbs, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def removesFromMbsAtHandover.watch : Watch removesFromMbsAtHandover where read := fun es => onlyAbout (removesFromMbsAtHandoverCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesUuaaOutcomeCases : List StepCase :=
  [([requestHas "service-level device ID set to the CAA-level UAV ID", uuaaSucceededByUasNf], [], [storesUuaaResult, accIncludes "service-level-AA response with SLAR set to successful", accIncludes "service-level device ID set to the CAA-level UAV ID"]),
   ([requestHas "service-level device ID set to the CAA-level UAV ID", uuaaSucceededByUasNf, uasPayload], [], [accIncludes "service-level-AA payload received"]),
   ([requestHas "service-level device ID set to the CAA-level UAV ID", uuaaSucceededByUasNf, payloadTypeFromUasNf], [], [accIncludes "service-level-AA payload type received"])]

/-- When the request had the Service-level-AA container with the CAA-level UAV ID as service-level device ID and the UAS-NF gives a successful UUAA-SM result and the UAV ID, the SMF stores them and the accept has a Service-level-AA container with the response that UUAA succeeded, the UAV ID as service-level device ID, the payload and its type when the UAS-NF gives them. -/
abbrev givesUuaaOutcome : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesUuaaOutcomeCases
  demands x := x.done = true
  respected := { facts := [(requestHas "service-level device ID set to the CAA-level UAV ID", true), (uuaaSucceededByUasNf, true)], deed := storesUuaaResult, done := true }
  broken := { facts := [(requestHas "service-level device ID set to the CAA-level UAV ID", true), (uuaaSucceededByUasNf, true)], deed := storesUuaaResult, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesUuaaOutcome.watch : Watch givesUuaaOutcome where read := fun es => onlyAbout (givesUuaaOutcomeCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesC2OutcomeCases : List StepCase :=
  [([c2Accepted], [], [accIncludes "service-level-AA response with C2AR set to successful"]),
   ([c2Accepted, uasPayload], [], [accIncludes "service-level-AA payload received"]),
   ([c2Accepted, payloadTypeFromUasNf], [], [accIncludes "service-level-AA payload type received"]),
   ([c2Accepted, caaUavId], [], [accIncludes "service-level device ID set to the CAA-level UAV ID"])]

/-- Accepting a PDU session for C2 communication, the network sends the accept with a Service-level-AA container with the response that C2 authorization succeeded, and the payload, its type and the CAA-level UAV ID when the UAS-NF gives them. -/
abbrev givesC2Outcome : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesC2OutcomeCases
  demands x := x.done = true
  respected := { facts := [(c2Accepted, true)], deed := accIncludes "service-level-AA response with C2AR set to successful", done := true }
  broken := { facts := [(c2Accepted, true)], deed := accIncludes "service-level-AA response with C2AR set to successful", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesC2Outcome.watch : Watch givesC2Outcome where read := fun es => onlyAbout (givesC2OutcomeCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def mayGivePvsCases : List StepCase :=
  [([isOnboardingSession], [], [accEpco "PVS IP addresses or names of the DNN and S-NSSAI of the PDU session"]),
   ([forSnpnConfiguration, requestHas "PVS information request"], [], [accEpco "PVS IP addresses or names of the DNN and S-NSSAI of the PDU session"])]

/-- For a PDU session for onboarding services in SNPN, or one for configuration of SNPN subscription parameters in PLMN whose request had the PVS information request, the network may give the PVS IP addresses or names of the DNN and S-NSSAI of the PDU session, if it has them. -/
abbrev mayGivePvs : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGivePvsCases
  demands x := x.done = true
  respected := { facts := [(isOnboardingSession, true)], deed := accEpco "PVS IP addresses or names of the DNN and S-NSSAI of the PDU session", done := true }
  broken := { facts := [(isOnboardingSession, true)], deed := accEpco "PVS IP addresses or names of the DNN and S-NSSAI of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGivePvs.watch : Watch mayGivePvs where read := fun es => onlyAbout (mayGivePvsCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def shouldGivePvsForCredentialsCases : List StepCase :=
  [([forAuthCredentials, requestHas "PVS information request"], [], [accEpco "PVS IP addresses or names of the PDU session per subscribed DNN and S-NSSAI"]),
   ([forNssaaCredentials, requestHas "PVS information request"], [], [accEpco "PVS IP addresses or names of the PDU session per subscribed S-NSSAI"])]

/-- For one for credentials of PDU session authentication and authorization, or of NSSAA, whose request had the PVS information request, it should give the PVS IP addresses or names of the PDU session per subscribed DNN and S-NSSAI, or per subscribed S-NSSAI, if it has them. -/
abbrev shouldGivePvsForCredentials : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .should
  actors := ["SMF"]
  applies x := x.inCase shouldGivePvsForCredentialsCases
  demands x := x.done = true
  respected := { facts := [(forAuthCredentials, true), (requestHas "PVS information request", true)], deed := accEpco "PVS IP addresses or names of the PDU session per subscribed DNN and S-NSSAI", done := true }
  broken := { facts := [(forAuthCredentials, true), (requestHas "PVS information request", true)], deed := accEpco "PVS IP addresses or names of the PDU session per subscribed DNN and S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldGivePvsForCredentials.watch : Watch shouldGivePvsForCredentials where read := fun es => onlyAbout (shouldGivePvsForCredentialsCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def mayGiveEcsCases : List StepCase :=
  [([requestHas "ECS configuration information provisioning support indicator"], [], [accEpco "ECS addresses or FQDNs with an ECSP identifier"])]

/-- When the request had the ECS configuration information provisioning support indicator, the SMF may give ECS IPv4 or IPv6 addresses or FQDNs with at least one ECSP identifier, and optionally spatial validity conditions, ECS authentication methods and the ECS supported PLMNs information list. -/
abbrev mayGiveEcs : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveEcsCases
  demands x := x.done = true
  respected := { facts := [(requestHas "ECS configuration information provisioning support indicator", true)], deed := accEpco "ECS addresses or FQDNs with an ECSP identifier", done := true }
  broken := { facts := [(requestHas "ECS configuration information provisioning support indicator", true)], deed := accEpco "ECS addresses or FQDNs with an ECSP identifier", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveEcs.watch : Watch mayGiveEcs where read := fun es => onlyAbout (mayGiveEcsCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesDnsServersInAcceptCases : List StepCase :=
  [([needsDnsServers, requestHas "DNS server IPv4 address request"], [], [accEpco "DNS server addresses"]),
   ([needsDnsServers, requestHas "DNS server IPv6 address request"], [], [accEpco "DNS server addresses"])]

/-- When it needs to give DNS server addresses and the UE asked for DNS server IPv4 or IPv6 addresses, the SMF gives them in the ePCO. -/
abbrev givesDnsServersInAccept : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesDnsServersInAcceptCases
  demands x := x.done = true
  respected := { facts := [(needsDnsServers, true), (requestHas "DNS server IPv4 address request", true)], deed := accEpco "DNS server addresses", done := true }
  broken := { facts := [(needsDnsServers, true), (requestHas "DNS server IPv4 address request", true)], deed := accEpco "DNS server addresses", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesDnsServersInAccept.watch : Watch givesDnsServersInAccept where read := fun es => onlyAbout (givesDnsServersInAcceptCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesRdsAcceptedCases : List StepCase :=
  [([rdsAccepted], [], [accEpco "Reliable Data Service accepted indicator"])]

/-- When the network accepts Reliable Data Service for the PDU session, the accept has the Reliable Data Service accepted indicator in the ePCO. -/
abbrev givesRdsAccepted : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesRdsAcceptedCases
  demands x := x.done = true
  respected := { facts := [(rdsAccepted, true)], deed := accEpco "Reliable Data Service accepted indicator", done := true }
  broken := { facts := [(rdsAccepted, true)], deed := accEpco "Reliable Data Service accepted indicator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesRdsAccepted.watch : Watch givesRdsAccepted where read := fun es => onlyAbout (givesRdsAcceptedCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def mayEnforceDnsTlsCases : List StepCase :=
  [([requestHas "DNS server security information indicator", enforcesDnsTls], [], [accEpco "DNS server security information"])]

/-- When the UE gave the DNS server security information indicator and the network wants to enforce DNS over (D)TLS, it may give the DNS server security information of two octets of length. -/
abbrev mayEnforceDnsTls : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayEnforceDnsTlsCases
  demands x := x.done = true
  respected := { facts := [(requestHas "DNS server security information indicator", true), (enforcesDnsTls, true)], deed := accEpco "DNS server security information", done := true }
  broken := { facts := [(requestHas "DNS server security information indicator", true), (enforcesDnsTls, true)], deed := accEpco "DNS server security information", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayEnforceDnsTls.watch : Watch mayEnforceDnsTls where read := fun es => onlyAbout (mayEnforceDnsTlsCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesPcscfCases : List StepCase :=
  [([imsSignallingFlow, requestHas "P-CSCF IPv6 address request"], [], [accEpco "P-CSCF IP addresses"]),
   ([imsSignallingFlow, requestHas "P-CSCF IPv4 address request"], [], [accEpco "P-CSCF IP addresses"])]

/-- For a PDU session for IMS signalling whose UE asked P-CSCF IPv6 or IPv4 addresses, the SMF gives P-CSCF addresses in the ePCO. -/
abbrev givesPcscf : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesPcscfCases
  demands x := x.done = true
  respected := { facts := [(imsSignallingFlow, true), (requestHas "P-CSCF IPv6 address request", true)], deed := accEpco "P-CSCF IP addresses", done := true }
  broken := { facts := [(imsSignallingFlow, true), (requestHas "P-CSCF IPv6 address request", true)], deed := accEpco "P-CSCF IP addresses", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesPcscf.watch : Watch givesPcscf where read := fun es => onlyAbout (givesPcscfCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesEdcUsageCases : List StepCase :=
  [([supportsEdc, edcAllowed], [], [accEpco "EDC usage allowed indicator"]),
   ([supportsEdc, edcRequired], [], [accEpco "EDC usage required indicator"])]

/-- For a UE that supports EDC, the SMF gives the EDC usage allowed indicator when the network allows EDC, and the EDC usage required indicator when it requires it. -/
abbrev givesEdcUsage : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesEdcUsageCases
  demands x := x.done = true
  respected := { facts := [(supportsEdc, true), (edcAllowed, true)], deed := accEpco "EDC usage allowed indicator", done := true }
  broken := { facts := [(supportsEdc, true), (edcAllowed, true)], deed := accEpco "EDC usage allowed indicator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesEdcUsage.watch : Watch givesEdcUsage where read := fun es => onlyAbout (givesEdcUsageCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def answersMacRangesCases : List StepCase :=
  [([requestHas "MS support of MAC address range in 5GS indicator"], [], [takesMacRanges]),
   ([requestHas "MS support of MAC address range in 5GS indicator", smfSupportsMacRanges], [], [accEpco "Network support of MAC address range in 5GS indicator"])]

/-- When the request had the MS support of MAC address range in 5GS indicator, the SMF takes the UE as supporting these components, and gives the Network support of MAC address range in 5GS indicator when it supports them and lets the UE request QoS rules with them. -/
abbrev answersMacRanges : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase answersMacRangesCases
  demands x := x.done = true
  respected := { facts := [(requestHas "MS support of MAC address range in 5GS indicator", true)], deed := takesMacRanges, done := true }
  broken := { facts := [(requestHas "MS support of MAC address range in 5GS indicator", true)], deed := takesMacRanges, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersMacRanges.watch : Watch answersMacRanges where read := fun es => onlyAbout (answersMacRangesCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def givesN3qaiWithDescriptionsCases : List StepCase :=
  [([includingDescriptions, decidesN3qai], [], [accIncludes "N3QAI IE"])]

/-- When it gives authorized QoS flow descriptions and decides to give the N3QAI, the SMF includes the N3QAI IE. -/
abbrev givesN3qaiWithDescriptions : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase givesN3qaiWithDescriptionsCases
  demands x := x.done = true
  respected := { facts := [(includingDescriptions, true), (decidesN3qai, true)], deed := accIncludes "N3QAI IE", done := true }
  broken := { facts := [(includingDescriptions, true), (decidesN3qai, true)], deed := accIncludes "N3QAI IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesN3qaiWithDescriptions.watch : Watch givesN3qaiWithDescriptions where read := fun es => onlyAbout (givesN3qaiWithDescriptionsCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def echoesUrspInEpsCases : List StepCase :=
  [([supportsUrspInEps, requestHas "URSP provisioning in EPS support indicator"], [], [accEpco "URSP provisioning in EPS support indicator"])]

/-- An SMF that supports URSP provisioning in EPS echoes the URSP provisioning in EPS support indicator of the request in the ePCO of the accept. -/
abbrev echoesUrspInEps : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase echoesUrspInEpsCases
  demands x := x.done = true
  respected := { facts := [(supportsUrspInEps, true), (requestHas "URSP provisioning in EPS support indicator", true)], deed := accEpco "URSP provisioning in EPS support indicator", done := true }
  broken := { facts := [(supportsUrspInEps, true), (requestHas "URSP provisioning in EPS support indicator", true)], deed := accEpco "URSP provisioning in EPS support indicator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def echoesUrspInEps.watch : Watch echoesUrspInEps where read := fun es => onlyAbout (echoesUrspInEpsCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

def mayGiveSetHandlingCases : List StepCase :=
  [([protocolDescriptionDecided], [], [accIncludes "Protocol description IE"]),
   ([l4sDecided], [], [accIncludes "ECN marking for L4S indication IE"]),
   ([capabilityIs "RTPMMII" "supported"], [], [accIncludes "(S)RTP multiplexed media packet filter component in the QoS rules"])]

/-- By operator policy, the SMF may give the Protocol description IE for a single access IP PDU session, the ECN marking for L4S indication IE for one over wireline access, and the (S)RTP multiplexed media packet filter component when the request had the RTPMMII bit set. -/
abbrev mayGiveSetHandling : Rule (Step acceptsSession) where
  sources := [⟨"24.501", "6.4.1.3"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveSetHandlingCases
  demands x := x.done = true
  respected := { facts := [(protocolDescriptionDecided, true)], deed := accIncludes "Protocol description IE", done := true }
  broken := { facts := [(protocolDescriptionDecided, true)], deed := accIncludes "Protocol description IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveSetHandling.watch : Watch mayGiveSetHandling where read := fun es => onlyAbout (mayGiveSetHandlingCases.flatMap (·.2.2)) (networkSteps acceptsSession .whole es)

end FiveG.Nas
