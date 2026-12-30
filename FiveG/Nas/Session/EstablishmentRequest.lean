import FiveG.Nas.Session.EstablishmentVocabulary

/-! What the UE puts in the PDU SESSION ESTABLISHMENT REQUEST, and the IEs and values of its 5GSM capability and Extended protocol configuration options (24.501 6.4.1.2). -/
namespace FiveG.Nas

def allocatesNewSessionIdCases : List StepCase :=
  [([buildsEstablishment, newSession], [], [allocatesUnusedId])]

/-- For a new PDU session, the UE allocates a PDU session ID that no other PDU session uses over either access. -/
abbrev allocatesNewSessionId : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase allocatesNewSessionIdCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newSession, true)], deed := allocatesUnusedId, done := true }
  broken := { facts := [(buildsEstablishment, true), (newSession, true)], deed := allocatesUnusedId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocatesNewSessionId.watch : Watch allocatesNewSessionId where read := fun es => onlyAbout (allocatesNewSessionIdCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def n5cwAvoidsId15Cases : List StepCase :=
  [([buildsEstablishment, newSession, n5cwDevice, requestOver3gpp], [], [allocatesId15])]

/-- An N5CW device supporting 3GPP access, requesting a new PDU session via 3GPP access, does not allocate the PDU session identity value 15. -/
abbrev n5cwAvoidsId15 : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase n5cwAvoidsId15Cases
  demands x := x.done = false
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (n5cwDevice, true), (requestOver3gpp, true)], deed := allocatesId15, done := false }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (n5cwDevice, true), (requestOver3gpp, true)], deed := allocatesId15, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n5cwAvoidsId15.watch : Watch n5cwAvoidsId15 where read := fun es => onlyAbout (n5cwAvoidsId15Cases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def twifAllocatesId15Cases : List StepCase :=
  [([buildsEstablishment, newSession, isTwifForN5cw], [], [allocatesId15])]

/-- The TWIF acting on behalf of an N5CW device, requesting a new PDU session, allocates the PDU session identity value 15. -/
abbrev twifAllocatesId15 : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["TWIF"]
  applies x := x.inCase twifAllocatesId15Cases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (isTwifForN5cw, true)], deed := allocatesId15, done := true }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (isTwifForN5cw, true)], deed := allocatesId15, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def twifAllocatesId15.watch : Watch twifAllocatesId15 where read := fun es => onlyAbout (twifAllocatesId15Cases.flatMap (·.2.2)) (networkSteps buildsSmRequest .whole es)

def allocatesPtiCases : List StepCase :=
  [([buildsEstablishment], [], [allocatesUnusedPti])]

/-- The UE allocates a PTI value not in use and sets the PTI IE of the request to it. -/
abbrev allocatesPti : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase allocatesPtiCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true)], deed := allocatesUnusedPti, done := true }
  broken := { facts := [(buildsEstablishment, true)], deed := allocatesUnusedPti, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allocatesPti.watch : Watch allocatesPti where read := fun es => onlyAbout (allocatesPtiCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def emergencyTypeFromCapabilityCases : List StepCase :=
  [([buildsEstablishment, newEmergency], [], [estSets sessionTypeField "the IP version capability of 6.2.4.2"])]

/-- For a new emergency PDU session, the UE includes the PDU session type IE set to its IP version capability as 6.2.4.2 says. -/
abbrev emergencyTypeFromCapability : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase emergencyTypeFromCapabilityCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newEmergency, true)], deed := estSets sessionTypeField "the IP version capability of 6.2.4.2", done := true }
  broken := { facts := [(buildsEstablishment, true), (newEmergency, true)], deed := estSets sessionTypeField "the IP version capability of 6.2.4.2", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyTypeFromCapability.watch : Watch emergencyTypeFromCapability where read := fun es => onlyAbout (emergencyTypeFromCapabilityCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def typeFromPolicyCases : List StepCase :=
  [([buildsEstablishment, newSession], [newEmergency], [estSets sessionTypeField "IPv4, IPv6, IPv4v6, Ethernet or Unstructured by URSP or local configuration and the IP version capability"])]

/-- For a new non-emergency PDU session, the UE includes the PDU session type IE set to IPv4, IPv6, IPv4v6, Ethernet or Unstructured, chosen by the URSP rules or its local configuration and by its IP version capability. -/
abbrev typeFromPolicy : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase typeFromPolicyCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (newEmergency, false)], deed := estSets sessionTypeField "IPv4, IPv6, IPv4v6, Ethernet or Unstructured by URSP or local configuration and the IP version capability", done := true }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (newEmergency, false)], deed := estSets sessionTypeField "IPv4, IPv6, IPv4v6, Ethernet or Unstructured by URSP or local configuration and the IP version capability", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeFromPolicy.watch : Watch typeFromPolicy where read := fun es => onlyAbout (typeFromPolicyCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def setsRequestedSscModeCases : List StepCase :=
  [([buildsEstablishment, newSession, asksSscMode], [newEmergency], [estSets "SSC mode" "the SSC mode requested"])]

/-- For a new non-emergency PDU session where it requests an SSC mode, the UE sets the SSC mode IE to it. -/
abbrev setsRequestedSscMode : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase setsRequestedSscModeCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (asksSscMode, true), (newEmergency, false)], deed := estSets "SSC mode" "the SSC mode requested", done := true }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (asksSscMode, true), (newEmergency, false)], deed := estSets "SSC mode" "the SSC mode requested", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def setsRequestedSscMode.watch : Watch setsRequestedSscMode where read := fun es => onlyAbout (setsRequestedSscModeCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def noSscMode3ForNonIpCases : List StepCase :=
  [([buildsEstablishment, sessionType "Ethernet"], [], [estSets "SSC mode" "SSC mode 3"]),
   ([buildsEstablishment, sessionType "Unstructured"], [], [estSets "SSC mode" "SSC mode 3"])]

/-- For an Ethernet or Unstructured PDU session the SSC mode IE is left out or set to SSC mode 1 or 2, never to SSC mode 3. -/
abbrev noSscMode3ForNonIp : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noSscMode3ForNonIpCases
  demands x := x.done = false
  respected := { facts := [(buildsEstablishment, true), (sessionType "Ethernet", true)], deed := estSets "SSC mode" "SSC mode 3", done := false }
  broken := { facts := [(buildsEstablishment, true), (sessionType "Ethernet", true)], deed := estSets "SSC mode" "SSC mode 3", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSscMode3ForNonIp.watch : Watch noSscMode3ForNonIp where read := fun es => onlyAbout (noSscMode3ForNonIpCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def sscMode1ForTransfersAndEmergencyCases : List StepCase :=
  [([buildsEstablishment, asksEpsTransfer], [], [estSets "SSC mode" "SSC mode 1"]),
   ([buildsEstablishment, asksUntrustedTransfer], [], [estSets "SSC mode" "SSC mode 1"]),
   ([buildsEstablishment, newEmergency], [], [estSets "SSC mode" "SSC mode 1"])]

/-- For the transfer of a PDN connection of the EPS, or of an untrusted non-3GPP access connected to the EPC, to the 5GS, and for a new emergency PDU session, the UE sets the SSC mode IE to SSC mode 1. -/
abbrev sscMode1ForTransfersAndEmergency : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sscMode1ForTransfersAndEmergencyCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (asksEpsTransfer, true)], deed := estSets "SSC mode" "SSC mode 1", done := true }
  broken := { facts := [(buildsEstablishment, true), (asksEpsTransfer, true)], deed := estSets "SSC mode" "SSC mode 1", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sscMode1ForTransfersAndEmergency.watch : Watch sscMode1ForTransfersAndEmergency where read := fun es => onlyAbout (sscMode1ForTransfersAndEmergencyCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def mayGiveDnIdentityCases : List StepCase :=
  [([buildsEstablishment, newSession], [newEmergency], [estIncludes "SM PDU DN request container IE with a DN-specific identity in NAI format"])]

/-- For a new non-emergency PDU session, the UE may give a DN-specific identity in the SM PDU DN request container IE in NAI format of RFC 7542. -/
abbrev mayGiveDnIdentity : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGiveDnIdentityCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (newEmergency, false)], deed := estIncludes "SM PDU DN request container IE with a DN-specific identity in NAI format", done := true }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (newEmergency, false)], deed := estIncludes "SM PDU DN request container IE with a DN-specific identity in NAI format", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveDnIdentity.watch : Watch mayGiveDnIdentity where read := fun es => onlyAbout (mayGiveDnIdentityCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def shouldAskMbsJoinCases : List StepCase :=
  [([buildsEstablishment, intendsMbsJoin, newSession], [], [estIncludes "Requested MBS container IE"]),
   ([buildsEstablishment, intendsMbsJoin, forTransferTo3gpp], [], [estIncludes "Requested MBS container IE"]),
   ([buildsEstablishment, intendsMbsJoin, asksEpsTransfer], [], [estIncludes "Requested MBS container IE"]),
   ([buildsEstablishment, intendsMbsJoin, asksUntrustedTransfer], [], [estIncludes "Requested MBS container IE"]),
   ([buildsEstablishment, intendsMbsJoin, forMaOtherAccess, requestOver3gpp], [], [estIncludes "Requested MBS container IE"])]

/-- When it intends to join multicast MBS sessions associated with the PDU session, the UE should include the Requested MBS container IE in a request for a new PDU session, a handover from non-3GPP access to 3GPP access, a transfer of a PDN connection of the EPS or of an untrusted non-3GPP access connected to the EPC, or 3GPP access user-plane resources for an MA PDU session that so far has them over non-3GPP access only. -/
abbrev shouldAskMbsJoin : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldAskMbsJoinCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (intendsMbsJoin, true), (newSession, true)], deed := estIncludes "Requested MBS container IE", done := true }
  broken := { facts := [(buildsEstablishment, true), (intendsMbsJoin, true), (newSession, true)], deed := estIncludes "Requested MBS container IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldAskMbsJoin.watch : Watch shouldAskMbsJoin where read := fun es => onlyAbout (shouldAskMbsJoinCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def fillsMbsJoinCases : List StepCase :=
  [([buildsEstablishment, mbsContainerPut], [], [estSets "MBS operation" "Join multicast MBS session", estIncludes "multicast MBS session information"]),
   ([buildsEstablishment, mbsContainerPut, tmgiAvailable], [], [estSets "Type of multicast MBS session ID" "Temporary Mobile Group Identity (TMGI)", estSets "multicast MBS session ID" "the TMGI"]),
   ([buildsEstablishment, mbsContainerPut, sourceIpAvailable], [], [estSets "Type of multicast MBS session ID" "Source specific IP multicast address", estSets "Source and Destination IP address information" "the corresponding values"])]

/-- In that container the UE sets the MBS operation to join, includes the multicast MBS session information and sets its type of multicast MBS session ID by the ID it has: with a TMGI, the TMGI as multicast MBS session ID; with a source specific IP multicast address, the source and destination IP address information. -/
abbrev fillsMbsJoin : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase fillsMbsJoinCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (mbsContainerPut, true)], deed := estSets "MBS operation" "Join multicast MBS session", done := true }
  broken := { facts := [(buildsEstablishment, true), (mbsContainerPut, true)], deed := estSets "MBS operation" "Join multicast MBS session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def fillsMbsJoin.watch : Watch fillsMbsJoin where read := fun es => onlyAbout (fillsMbsJoinCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def noLocalMbsJoinOutsideCases : List StepCase :=
  [([buildsEstablishment, localMbsOutside], [], [estIncludes "join of the multicast MBS session for local MBS service"])]

/-- The UE should not ask to join a multicast MBS session for local MBS service when its valid MBS service areas contain neither the current TAI nor the current cell. -/
abbrev noLocalMbsJoinOutside : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase noLocalMbsJoinOutsideCases
  demands x := x.done = false
  respected := { facts := [(buildsEstablishment, true), (localMbsOutside, true)], deed := estIncludes "join of the multicast MBS session for local MBS service", done := false }
  broken := { facts := [(buildsEstablishment, true), (localMbsOutside, true)], deed := estIncludes "join of the multicast MBS session for local MBS service", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noLocalMbsJoinOutside.watch : Watch noLocalMbsJoinOutside where read := fun es => onlyAbout (noLocalMbsJoinOutsideCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def shouldIndicateRqosCases : List StepCase :=
  [([buildsEstablishment, newSession, sessionType "IPv4", supportsRqos], [], [estCapability "RQoS" "Reflective QoS supported"]),
   ([buildsEstablishment, newSession, sessionType "IPv6", supportsRqos], [], [estCapability "RQoS" "Reflective QoS supported"]),
   ([buildsEstablishment, newSession, sessionType "IPv4v6", supportsRqos], [], [estCapability "RQoS" "Reflective QoS supported"]),
   ([buildsEstablishment, newSession, sessionType "Ethernet", supportsRqos], [], [estCapability "RQoS" "Reflective QoS supported"]),
   ([buildsEstablishment, asksEpsTransfer, pdnType "IPv4", supportsRqos], [], [estCapability "RQoS" "Reflective QoS supported"]),
   ([buildsEstablishment, asksEpsTransfer, pdnType "IPv6", supportsRqos], [], [estCapability "RQoS" "Reflective QoS supported"]),
   ([buildsEstablishment, asksEpsTransfer, pdnType "IPv4v6", supportsRqos], [], [estCapability "RQoS" "Reflective QoS supported"]),
   ([buildsEstablishment, asksEpsTransfer, pdnType "Ethernet", supportsRqos], [], [estCapability "RQoS" "Reflective QoS supported"]),
   ([buildsEstablishment, asksEpsTransfer, pdnType "non-IP", localInfo "Ethernet", supportsRqos], [], [estCapability "RQoS" "Reflective QoS supported"]),
   ([buildsEstablishment, asksUntrustedTransfer, pdnType "IPv4", supportsRqos], [], [estCapability "RQoS" "Reflective QoS supported"]),
   ([buildsEstablishment, asksUntrustedTransfer, pdnType "IPv6", supportsRqos], [], [estCapability "RQoS" "Reflective QoS supported"]),
   ([buildsEstablishment, asksUntrustedTransfer, pdnType "IPv4v6", supportsRqos], [], [estCapability "RQoS" "Reflective QoS supported"])]

/-- A UE that supports reflective QoS should set the RQoS bit for a new PDU session of IPv4, IPv6, IPv4v6 or Ethernet type, for the transfer of such a PDN connection of the EPS, Non-IP mapped to Ethernet included, and for the transfer of an IPv4, IPv6 or IPv4v6 PDN connection of an untrusted non-3GPP access. -/
abbrev shouldIndicateRqos : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase shouldIndicateRqosCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (sessionType "IPv4", true), (supportsRqos, true)], deed := estCapability "RQoS" "Reflective QoS supported", done := true }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (sessionType "IPv4", true), (supportsRqos, true)], deed := estCapability "RQoS" "Reflective QoS supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldIndicateRqos.watch : Watch shouldIndicateRqos where read := fun es => onlyAbout (shouldIndicateRqosCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def givesFilterMaximumCases : List StepCase :=
  [([buildsEstablishment, newSession, sessionType "IPv4", moreThan16Filters], [], [estIncludes "Maximum number of supported packet filters IE"]),
   ([buildsEstablishment, newSession, sessionType "IPv6", moreThan16Filters], [], [estIncludes "Maximum number of supported packet filters IE"]),
   ([buildsEstablishment, newSession, sessionType "IPv4v6", moreThan16Filters], [], [estIncludes "Maximum number of supported packet filters IE"]),
   ([buildsEstablishment, newSession, sessionType "Ethernet", moreThan16Filters], [], [estIncludes "Maximum number of supported packet filters IE"]),
   ([buildsEstablishment, asksEpsTransfer, pdnType "IPv4", moreThan16Filters], [], [estIncludes "Maximum number of supported packet filters IE"]),
   ([buildsEstablishment, asksEpsTransfer, pdnType "IPv6", moreThan16Filters], [], [estIncludes "Maximum number of supported packet filters IE"]),
   ([buildsEstablishment, asksEpsTransfer, pdnType "IPv4v6", moreThan16Filters], [], [estIncludes "Maximum number of supported packet filters IE"]),
   ([buildsEstablishment, asksEpsTransfer, pdnType "Ethernet", moreThan16Filters], [], [estIncludes "Maximum number of supported packet filters IE"]),
   ([buildsEstablishment, asksEpsTransfer, pdnType "non-IP", localInfo "Ethernet", moreThan16Filters], [], [estIncludes "Maximum number of supported packet filters IE"]),
   ([buildsEstablishment, asksUntrustedTransfer, pdnType "IPv4", moreThan16Filters], [], [estIncludes "Maximum number of supported packet filters IE"]),
   ([buildsEstablishment, asksUntrustedTransfer, pdnType "IPv6", moreThan16Filters], [], [estIncludes "Maximum number of supported packet filters IE"]),
   ([buildsEstablishment, asksUntrustedTransfer, pdnType "IPv4v6", moreThan16Filters], [], [estIncludes "Maximum number of supported packet filters IE"])]

/-- In the same cases, a UE that can support more than 16 packet filters for the PDU session gives the maximum number in the Maximum number of supported packet filters IE. -/
abbrev givesFilterMaximum : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesFilterMaximumCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (sessionType "IPv4", true), (moreThan16Filters, true)], deed := estIncludes "Maximum number of supported packet filters IE", done := true }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (sessionType "IPv4", true), (moreThan16Filters, true)], deed := estIncludes "Maximum number of supported packet filters IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesFilterMaximum.watch : Watch givesFilterMaximum where read := fun es => onlyAbout (givesFilterMaximumCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def indicatesE8Cases : List StepCase :=
  [([buildsEstablishment, supportsE8, newSession, sessionType "Ethernet"], [], [estCapability "E8PCPDEI" "supported"]),
   ([buildsEstablishment, supportsE8, asksEpsTransfer, pdnType "Ethernet"], [], [estCapability "E8PCPDEI" "supported"]),
   ([buildsEstablishment, supportsE8, asksEpsTransfer, pdnType "non-IP", localInfo "Ethernet"], [], [estCapability "E8PCPDEI" "supported"])]

/-- A UE that supports the extended 802.1Q C-TAG/S-TAG PCP/DEI packet filter component type sets the E8PCPDEI bit for a new Ethernet PDU session and for the transfer of an Ethernet PDN connection of the EPS, Non-IP mapped to Ethernet included. -/
abbrev indicatesE8 : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesE8Cases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (supportsE8, true), (newSession, true), (sessionType "Ethernet", true)], deed := estCapability "E8PCPDEI" "supported", done := true }
  broken := { facts := [(buildsEstablishment, true), (supportsE8, true), (newSession, true), (sessionType "Ethernet", true)], deed := estCapability "E8PCPDEI" "supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesE8.watch : Watch indicatesE8 where read := fun es => onlyAbout (indicatesE8Cases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def givesIntegrityRatesCases : List StepCase :=
  [([buildsEstablishment], [], [estIncludes "Integrity protection maximum data rate IE"])]

/-- The UE includes the Integrity protection maximum data rate IE, with its maximum data rates for user-plane integrity protection in uplink and in downlink. -/
abbrev givesIntegrityRates : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesIntegrityRatesCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true)], deed := estIncludes "Integrity protection maximum data rate IE", done := true }
  broken := { facts := [(buildsEstablishment, true)], deed := estIncludes "Integrity protection maximum data rate IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesIntegrityRates.watch : Watch givesIntegrityRates where read := fun es => onlyAbout (givesIntegrityRatesCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def indicatesEthernetInS1Cases : List StepCase :=
  [([buildsEstablishment, ueEthernetS1, sessionType "Ethernet"], [], [estCapability "EPT-S1" "Ethernet PDN type in S1 mode supported"])]

/-- A UE that supports Ethernet PDN type in S1 mode and requests the Ethernet PDU session type sets the EPT-S1 bit. -/
abbrev indicatesEthernetInS1 : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesEthernetInS1Cases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (ueEthernetS1, true), (sessionType "Ethernet", true)], deed := estCapability "EPT-S1" "Ethernet PDN type in S1 mode supported", done := true }
  broken := { facts := [(buildsEstablishment, true), (ueEthernetS1, true), (sessionType "Ethernet", true)], deed := estCapability "EPT-S1" "Ethernet PDN type in S1 mode supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesEthernetInS1.watch : Watch indicatesEthernetInS1 where read := fun es => onlyAbout (indicatesEthernetInS1Cases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def asksAlwaysOnCases : List StepCase :=
  [([buildsEstablishment, newSession, wantsAlwaysOnSession], [], [estIncludes "Always-on PDU session requested IE set to Always-on PDU session requested"])]

/-- For a new PDU session wanted always-on, the UE includes the Always-on PDU session requested IE with this request. -/
abbrev asksAlwaysOn : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase asksAlwaysOnCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (wantsAlwaysOnSession, true)], deed := estIncludes "Always-on PDU session requested IE set to Always-on PDU session requested", done := true }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (wantsAlwaysOnSession, true)], deed := estIncludes "Always-on PDU session requested IE set to Always-on PDU session requested", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksAlwaysOn.watch : Watch asksAlwaysOn where read := fun es => onlyAbout (asksAlwaysOnCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def handoverKeepsIdAndSliceCases : List StepCase :=
  [([buildsEstablishment, asksHandover], [], [usesStoredId]),
   ([buildsEstablishment, asksEpsTransfer], [], [usesStoredId]),
   ([buildsEstablishment, asksUntrustedTransfer], [], [usesStoredId]),
   ([buildsEstablishment, asksHandover], [forEmergencySession], [usesStoredSlice]),
   ([buildsEstablishment, asksEpsTransfer], [forEmergencySession], [usesStoredSlice]),
   ([buildsEstablishment, asksUntrustedTransfer], [forEmergencySession], [usesStoredSlice])]

/-- For a handover between accesses or the transfer of a PDN connection of the EPS or of an untrusted non-3GPP access, the UE sets the PDU session ID of the request and of the UL NAS TRANSPORT to the stored one, and, for a non-emergency PDU session, the S-NSSAI of the UL NAS TRANSPORT to the stored one of this PDU session ID. -/
abbrev handoverKeepsIdAndSlice : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase handoverKeepsIdAndSliceCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (asksHandover, true)], deed := usesStoredId, done := true }
  broken := { facts := [(buildsEstablishment, true), (asksHandover, true)], deed := usesStoredId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handoverKeepsIdAndSlice.watch : Watch handoverKeepsIdAndSlice where read := fun es => onlyAbout (handoverKeepsIdAndSliceCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def n5cwHandoverUsesId15Cases : List StepCase :=
  [([buildsEstablishment, n5cwDevice, forTransferTo3gpp], [], [estSets "PDU session ID" "PDU session identity value 15"])]

/-- An N5CW device supporting 3GPP access sets the PDU session ID of the request and of the UL NAS TRANSPORT to the value 15 for a handover from non-3GPP access to 3GPP access. -/
abbrev n5cwHandoverUsesId15 : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase n5cwHandoverUsesId15Cases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (n5cwDevice, true), (forTransferTo3gpp, true)], deed := estSets "PDU session ID" "PDU session identity value 15", done := true }
  broken := { facts := [(buildsEstablishment, true), (n5cwDevice, true), (forTransferTo3gpp, true)], deed := estSets "PDU session ID" "PDU session identity value 15", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def n5cwHandoverUsesId15.watch : Watch n5cwHandoverUsesId15 where read := fun es => onlyAbout (n5cwHandoverUsesId15Cases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def mayAllowUpgradeCases : List StepCase :=
  [([buildsEstablishment, newSession, networkSupportsAtsss], [], [estTransports "MA PDU session network upgrade is allowed, with the request type initial request"])]

/-- Registered to a network that supports ATSSS, the UE may allow the network to upgrade a new PDU session to an MA PDU session: it then sets the upgrade as allowed in the MA PDU session information IE and the request type to initial request. -/
abbrev mayAllowUpgrade : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAllowUpgradeCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (networkSupportsAtsss, true)], deed := estTransports "MA PDU session network upgrade is allowed, with the request type initial request", done := true }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (networkSupportsAtsss, true)], deed := estTransports "MA PDU session network upgrade is allowed, with the request type initial request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAllowUpgrade.watch : Watch mayAllowUpgrade where read := fun es => onlyAbout (mayAllowUpgradeCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def noUpgradeWithoutAtsssCases : List StepCase :=
  [([buildsEstablishment, newSession], [networkSupportsAtsss], [estTransports "MA PDU session network upgrade is allowed, with the request type initial request"])]

/-- Registered to a network that does not support ATSSS, it does not allow such an upgrade. -/
abbrev noUpgradeWithoutAtsss : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noUpgradeWithoutAtsssCases
  demands x := x.done = false
  respected := { facts := [(buildsEstablishment, true), (newSession, true), (networkSupportsAtsss, false)], deed := estTransports "MA PDU session network upgrade is allowed, with the request type initial request", done := false }
  broken := { facts := [(buildsEstablishment, true), (newSession, true), (networkSupportsAtsss, false)], deed := estTransports "MA PDU session network upgrade is allowed, with the request type initial request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUpgradeWithoutAtsss.watch : Watch noUpgradeWithoutAtsss where read := fun es => onlyAbout (noUpgradeWithoutAtsssCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def maSliceOnlyIfAllowedOnBothCases : List StepCase :=
  [([buildsEstablishment, newMa, onBothSamePlmn], [sliceInBothAllowed], [estTransports sliceIe])]

/-- Registered over both accesses in the same PLMN, the UE requesting a new MA PDU session provides an S-NSSAI only if it is in the allowed NSSAIs of both accesses. -/
abbrev maSliceOnlyIfAllowedOnBoth : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase maSliceOnlyIfAllowedOnBothCases
  demands x := x.done = false
  respected := { facts := [(buildsEstablishment, true), (newMa, true), (onBothSamePlmn, true), (sliceInBothAllowed, false)], deed := estTransports sliceIe, done := false }
  broken := { facts := [(buildsEstablishment, true), (newMa, true), (onBothSamePlmn, true), (sliceInBothAllowed, false)], deed := estTransports sliceIe, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maSliceOnlyIfAllowedOnBoth.watch : Watch maSliceOnlyIfAllowedOnBoth where read := fun es => onlyAbout (maSliceOnlyIfAllowedOnBothCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def maOtherAccessSettingsCases : List StepCase :=
  [([buildsEstablishment, forMaOtherAccess], [], [estRequestType maRequest, usesStoredId, usesStoredSlice])]

/-- Establishing user-plane resources over the other access of its MA PDU session, the UE sets the request type to MA PDU request, and the PDU session ID and the S-NSSAI to the stored ones of the MA PDU session. -/
abbrev maOtherAccessSettings : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase maOtherAccessSettingsCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (forMaOtherAccess, true)], deed := estRequestType maRequest, done := true }
  broken := { facts := [(buildsEstablishment, true), (forMaOtherAccess, true)], deed := estRequestType maRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def maOtherAccessSettings.watch : Watch maOtherAccessSettings where read := fun es => onlyAbout (maOtherAccessSettingsCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def indicatesSteeringSupportCases : List StepCase :=
  [([buildsEstablishment, newMa], [], [estCapability "ATSSS-ST" "the ATSSS-LL and MPTCP functionalities supported", estCapability "ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP, MPQUIC-E" "the functionalities supported"]),
   ([buildsEstablishment, newSession, allowingUpgrade], [], [estCapability "ATSSS-ST" "the ATSSS-LL and MPTCP functionalities supported", estCapability "ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP, MPQUIC-E" "the functionalities supported"])]

/-- For a new MA PDU session, or a new PDU session that the network may upgrade, the UE sets the ATSSS-ST bits to the ATSSS-LL and MPTCP functionalities it supports, and the ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP and MPQUIC-E bits to those it supports, as 23.501 5.32.6.1 says. -/
abbrev indicatesSteeringSupport : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesSteeringSupportCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newMa, true)], deed := estCapability "ATSSS-ST" "the ATSSS-LL and MPTCP functionalities supported", done := true }
  broken := { facts := [(buildsEstablishment, true), (newMa, true)], deed := estCapability "ATSSS-ST" "the ATSSS-LL and MPTCP functionalities supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesSteeringSupport.watch : Watch indicatesSteeringSupport where read := fun es => onlyAbout (indicatesSteeringSupportCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def indicatesFlowMeasurementsCases : List StepCase :=
  [([buildsEstablishment, measuresPerFlow], [], [estCapability "APMQF" "Access performance measurements per QoS flow supported"])]

/-- When its performance measurement function can measure access performance on the QoS flow of a non-default QoS rule, the UE sets the APMQF bit. -/
abbrev indicatesFlowMeasurements : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesFlowMeasurementsCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (measuresPerFlow, true)], deed := estCapability "APMQF" "Access performance measurements per QoS flow supported", done := true }
  broken := { facts := [(buildsEstablishment, true), (measuresPerFlow, true)], deed := estCapability "APMQF" "Access performance measurements per QoS flow supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesFlowMeasurements.watch : Watch indicatesFlowMeasurements where read := fun es => onlyAbout (indicatesFlowMeasurementsCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def asksPdnAsMaResourceCases : List StepCase :=
  [([buildsEstablishment, newMa, supportsPdnAsMaResource], [], [estEpco "ATSSS request parameter"])]

/-- For a new MA PDU session, a UE that supports a PDN connection as user-plane resource of an MA PDU session includes the ATSSS request parameter in the ePCO. -/
abbrev asksPdnAsMaResource : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase asksPdnAsMaResourceCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (newMa, true), (supportsPdnAsMaResource, true)], deed := estEpco "ATSSS request parameter", done := true }
  broken := { facts := [(buildsEstablishment, true), (newMa, true), (supportsPdnAsMaResource, true)], deed := estEpco "ATSSS request parameter", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksPdnAsMaResource.watch : Watch asksPdnAsMaResource where read := fun es => onlyAbout (asksPdnAsMaResourceCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def includesRdsRequestCases : List StepCase :=
  [([buildsEstablishment, supportsRds], [], [requestsRds])]

/-- A UE that supports Reliable Data Service includes the Reliable Data Service request indicator in the ePCO of the request, and behaves as 6.2.15 says. -/
abbrev includesRdsRequest : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase includesRdsRequestCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (supportsRds, true)], deed := requestsRds, done := true }
  broken := { facts := [(buildsEstablishment, true), (supportsRds, true)], deed := requestsRds, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def includesRdsRequest.watch : Watch includesRdsRequest where read := fun es => onlyAbout (includesRdsRequestCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def indicatesDnsSecurityCases : List StepCase :=
  [([buildsEstablishment, supportsDnsTls], [], [estEpco "DNS server security information indicator"])]

/-- A UE that supports DNS over (D)TLS includes the DNS server security information indicator in the ePCO. -/
abbrev indicatesDnsSecurity : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesDnsSecurityCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (supportsDnsTls, true)], deed := estEpco "DNS server security information indicator", done := true }
  broken := { facts := [(buildsEstablishment, true), (supportsDnsTls, true)], deed := estEpco "DNS server security information indicator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesDnsSecurity.watch : Watch indicatesDnsSecurity where read := fun es => onlyAbout (indicatesDnsSecurityCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def mayGiveDnsProtocolsCases : List StepCase :=
  [([buildsEstablishment, supportsDnsTls], [], [estEpco "DNS server security protocol support"])]

/-- It may also include there the DNS server security protocol support, to say which security protocol types it supports. -/
abbrev mayGiveDnsProtocols : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGiveDnsProtocolsCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (supportsDnsTls, true)], deed := estEpco "DNS server security protocol support", done := true }
  broken := { facts := [(buildsEstablishment, true), (supportsDnsTls, true)], deed := estEpco "DNS server security protocol support", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveDnsProtocols.watch : Watch mayGiveDnsProtocols where read := fun es => onlyAbout (mayGiveDnsProtocolsCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def includesHeaderCompressionCases : List StepCase :=
  [([buildsEstablishment, ipCompressionNegotiated, sessionType "IPv4"], [], [estIncludes "IP header compression configuration IE"]),
   ([buildsEstablishment, ipCompressionNegotiated, sessionType "IPv6"], [], [estIncludes "IP header compression configuration IE"]),
   ([buildsEstablishment, ipCompressionNegotiated, sessionType "IPv4v6"], [], [estIncludes "IP header compression configuration IE"]),
   ([buildsEstablishment, ethernetCompressionNegotiated, sessionType "Ethernet"], [], [estIncludes "Ethernet header compression configuration IE"])]

/-- With control plane CIoT 5GS optimization and IP header compression for it supported by the UE and the network, an IPv4, IPv6 or IPv4v6 request has the IP header compression configuration IE; with Ethernet header compression likewise, an Ethernet request has the Ethernet header compression configuration IE. -/
abbrev includesHeaderCompression : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase includesHeaderCompressionCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (ipCompressionNegotiated, true), (sessionType "IPv4", true)], deed := estIncludes "IP header compression configuration IE", done := true }
  broken := { facts := [(buildsEstablishment, true), (ipCompressionNegotiated, true), (sessionType "IPv4", true)], deed := estIncludes "IP header compression configuration IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def includesHeaderCompression.watch : Watch includesHeaderCompression where read := fun es => onlyAbout (includesHeaderCompressionCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def givesPortManagementCases : List StepCase :=
  [([buildsEstablishment, tpmicSet], [], [estCapability "TPMIC" "Transfer of port management information containers supported"]),
   ([buildsEstablishment, tpmicSet, sessionType "Ethernet"], [], [estIncludes "DS-TT Ethernet port MAC address IE"]),
   ([buildsEstablishment, tpmicSet, residenceTimeAvailable], [], [estIncludes "UE-DS-TT residence time IE"]),
   ([buildsEstablishment, tpmicSet, portContainerFromDsTt], [], [estIncludes "Port management information container IE"])]

/-- A UE that supports the transfer of port management information containers sets the TPMIC bit; for an Ethernet PDU session it includes the DS-TT Ethernet port MAC address IE with the MAC address of the DS-TT port used; it includes the UE-DS-TT residence time IE when it has this time, and the Port management information container IE when the DS-TT gives one. -/
abbrev givesPortManagement : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesPortManagementCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (tpmicSet, true)], deed := estCapability "TPMIC" "Transfer of port management information containers supported", done := true }
  broken := { facts := [(buildsEstablishment, true), (tpmicSet, true)], deed := estCapability "TPMIC" "Transfer of port management information containers supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesPortManagement.watch : Watch givesPortManagement where read := fun es => onlyAbout (givesPortManagementCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def indicatesSdnaEpcCases : List StepCase :=
  [([buildsEstablishment, supportsSdnaEpc], [], [estCapability "SDNAEPC" "supported"])]

/-- A UE that supports secondary DN authentication and authorization over EPC sets the SDNAEPC bit. -/
abbrev indicatesSdnaEpc : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesSdnaEpcCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (supportsSdnaEpc, true)], deed := estCapability "SDNAEPC" "supported", done := true }
  broken := { facts := [(buildsEstablishment, true), (supportsSdnaEpc, true)], deed := estCapability "SDNAEPC" "supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesSdnaEpc.watch : Watch indicatesSdnaEpc where read := fun es => onlyAbout (indicatesSdnaEpcCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def indicatesRtpMmiiCases : List StepCase :=
  [([buildsEstablishment, supportsRtpmmii], [], [estCapability "RTPMMII" "supported"])]

/-- A UE that supports (S)RTP multiplexed media identification information sets the RTPMMII bit. -/
abbrev indicatesRtpMmii : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesRtpMmiiCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (supportsRtpmmii, true)], deed := estCapability "RTPMMII" "supported", done := true }
  broken := { facts := [(buildsEstablishment, true), (supportsRtpmmii, true)], deed := estCapability "RTPMMII" "supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesRtpMmii.watch : Watch indicatesRtpMmii where read := fun es => onlyAbout (indicatesRtpMmiiCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def indicatesTwoOctetItemsCases : List StepCase :=
  [([buildsEstablishment, supportsS1, twoOctetRulesInEpco], [], [estEpco "QoS rules with the length of two octets support indicator"]),
   ([buildsEstablishment, supportsS1, twoOctetDescriptionsInEpco], [], [estEpco "QoS flow descriptions with the length of two octets support indicator"])]

/-- A UE supporting S1 mode that can receive QoS rules, or QoS flow descriptions, of two octets of length in the ePCO includes the corresponding support indicator in the ePCO. -/
abbrev indicatesTwoOctetItems : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesTwoOctetItemsCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (supportsS1, true), (twoOctetRulesInEpco, true)], deed := estEpco "QoS rules with the length of two octets support indicator", done := true }
  broken := { facts := [(buildsEstablishment, true), (supportsS1, true), (twoOctetRulesInEpco, true)], deed := estEpco "QoS rules with the length of two octets support indicator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesTwoOctetItems.watch : Watch indicatesTwoOctetItems where read := fun es => onlyAbout (indicatesTwoOctetItemsCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def indicatesUrspInEpsCases : List StepCase :=
  [([buildsEstablishment, supportsUrspInEps], [], [estEpco "URSP provisioning in EPS support indicator"])]

/-- A UE that supports URSP provisioning in EPS includes the URSP provisioning in EPS support indicator in the ePCO. -/
abbrev indicatesUrspInEps : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesUrspInEpsCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (supportsUrspInEps, true)], deed := estEpco "URSP provisioning in EPS support indicator", done := true }
  broken := { facts := [(buildsEstablishment, true), (supportsUrspInEps, true)], deed := estEpco "URSP provisioning in EPS support indicator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesUrspInEps.watch : Watch indicatesUrspInEps where read := fun es => onlyAbout (indicatesUrspInEpsCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def indicatesLocalAddressTftCases : List StepCase :=
  [([buildsEstablishment, singleRegistration, supportsLocalAddressTft], [sessionType "Unstructured"], [estEpco "support of local address in TFT in S1 mode"])]

/-- In single-registration mode, a UE that supports local IP addresses in traffic flow aggregate descriptions and TFT filters in S1 mode indicates it in the ePCO, unless the PDU session type is Unstructured. -/
abbrev indicatesLocalAddressTft : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesLocalAddressTftCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (singleRegistration, true), (supportsLocalAddressTft, true), (sessionType "Unstructured", false)], deed := estEpco "support of local address in TFT in S1 mode", done := true }
  broken := { facts := [(buildsEstablishment, true), (singleRegistration, true), (supportsLocalAddressTft, true), (sessionType "Unstructured", false)], deed := estEpco "support of local address in TFT in S1 mode", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesLocalAddressTft.watch : Watch indicatesLocalAddressTft where read := fun es => onlyAbout (indicatesLocalAddressTftCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def wagfMaySuggestIidCases : List StepCase :=
  [([buildsEstablishment, actsForFnRg, sessionType "IPv6"], [], [estIncludes "Suggested interface identifier IE"]),
   ([buildsEstablishment, actsForFnRg, sessionType "IPv4v6"], [], [estIncludes "Suggested interface identifier IE"])]

/-- The W-AGF acting on behalf of the FN-RG, for an IPv6 or IPv4v6 PDU session, may include the Suggested interface identifier IE, of type IPv6, with the interface identifier it suggests for the IPv6 link local address of the FN-RG. -/
abbrev wagfMaySuggestIid : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .may
  actors := ["W-AGF"]
  applies x := x.inCase wagfMaySuggestIidCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (actsForFnRg, true), (sessionType "IPv6", true)], deed := estIncludes "Suggested interface identifier IE", done := true }
  broken := { facts := [(buildsEstablishment, true), (actsForFnRg, true), (sessionType "IPv6", true)], deed := estIncludes "Suggested interface identifier IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfMaySuggestIid.watch : Watch wagfMaySuggestIid where read := fun es => onlyAbout (wagfMaySuggestIidCases.flatMap (·.2.2)) (networkSteps buildsSmRequest .whole es)

def asksDnsServerAddressesCases : List StepCase :=
  [([buildsEstablishment, supportsDnsInPco, sessionType "IPv4"], [], [estEpco "DNS server IPv4 address request"]),
   ([buildsEstablishment, supportsDnsInPco, sessionType "IPv4v6"], [], [estEpco "DNS server IPv4 address request", estEpco "DNS server IPv6 address request"]),
   ([buildsEstablishment, supportsDnsInPco, sessionType "IPv6"], [], [estEpco "DNS server IPv6 address request"])]

/-- A UE that supports DNS server addresses in protocol configuration options asks in the ePCO for the DNS server IPv4 address for an IPv4 or IPv4v6 PDU session, and for the IPv6 one for an IPv6 or IPv4v6 PDU session. -/
abbrev asksDnsServerAddresses : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase asksDnsServerAddressesCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (supportsDnsInPco, true), (sessionType "IPv4", true)], deed := estEpco "DNS server IPv4 address request", done := true }
  broken := { facts := [(buildsEstablishment, true), (supportsDnsInPco, true), (sessionType "IPv4", true)], deed := estEpco "DNS server IPv4 address request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksDnsServerAddresses.watch : Watch asksDnsServerAddresses where read := fun es => onlyAbout (asksDnsServerAddressesCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def givesC2ContainerCases : List StepCase :=
  [([buildsEstablishment, supportsUas, forC2], [], [estIncludes "Service-level-AA container IE", estIncludes "service-level device ID set to the CAA-level UAV ID"]),
   ([buildsEstablishment, supportsUas, forC2, c2PayloadAvailable], [], [estIncludes "service-level-AA payload set to the C2 authorization payload, of type C2 authorization payload"])]

/-- A UE supporting UAS services that requests a PDU session for C2 communication includes the Service-level-AA container IE, with the service-level device ID set to its CAA-level UAV ID and, if it has one, the C2 authorization payload as service-level-AA payload with its payload type. -/
abbrev givesC2Container : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesC2ContainerCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (supportsUas, true), (forC2, true)], deed := estIncludes "Service-level-AA container IE", done := true }
  broken := { facts := [(buildsEstablishment, true), (supportsUas, true), (forC2, true)], deed := estIncludes "Service-level-AA container IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesC2Container.watch : Watch givesC2Container where read := fun es => onlyAbout (givesC2ContainerCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def indicatesRediscoveryCases : List StepCase :=
  [([buildsEstablishment, supportsEasRediscovery], [], [estEpco "EAS rediscovery support indication"])]

/-- A UE that supports EAS rediscovery includes the EAS rediscovery support indication in the ePCO. -/
abbrev indicatesRediscovery : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesRediscoveryCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (supportsEasRediscovery, true)], deed := estEpco "EAS rediscovery support indication", done := true }
  broken := { facts := [(buildsEstablishment, true), (supportsEasRediscovery, true)], deed := estEpco "EAS rediscovery support indication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesRediscovery.watch : Watch indicatesRediscovery where read := fun es => onlyAbout (indicatesRediscoveryCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def givesRedundancyIdsCases : List StepCase :=
  [([buildsEstablishment, needsPairId], [], [estIncludes "PDU session pair ID IE"]),
   ([buildsEstablishment, needsRsn], [], [estIncludes "RSN IE"])]

/-- When the matching URSP rule or its local configuration makes it need a PDU session pair ID, or an RSN, the UE includes the PDU session pair ID IE, or the RSN IE. -/
abbrev givesRedundancyIds : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesRedundancyIdsCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (needsPairId, true)], deed := estIncludes "PDU session pair ID IE", done := true }
  broken := { facts := [(buildsEstablishment, true), (needsPairId, true)], deed := estIncludes "PDU session pair ID IE", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesRedundancyIds.watch : Watch givesRedundancyIds where read := fun es => onlyAbout (givesRedundancyIdsCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def asksPvsInformationCases : List StepCase :=
  [([buildsEstablishment, needsPvs], [registeredForOnboarding], [estEpco "PVS information request"])]

/-- A UE not registered for onboarding services in SNPN that needs PVS information includes the PVS information request in the ePCO. -/
abbrev asksPvsInformation : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase asksPvsInformationCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (needsPvs, true), (registeredForOnboarding, false)], deed := estEpco "PVS information request", done := true }
  broken := { facts := [(buildsEstablishment, true), (needsPvs, true), (registeredForOnboarding, false)], deed := estEpco "PVS information request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksPvsInformation.watch : Watch asksPvsInformation where read := fun es => onlyAbout (asksPvsInformationCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def indicatesMacRangesCases : List StepCase :=
  [([buildsEstablishment, supportsMacRanges], [], [estEpco "MS support of MAC address range in 5GS indicator"])]

/-- A UE that supports the destination and source MAC address range type packet filter components includes the MS support of MAC address range in 5GS indicator in the ePCO. -/
abbrev indicatesMacRanges : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase indicatesMacRangesCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (supportsMacRanges, true)], deed := estEpco "MS support of MAC address range in 5GS indicator", done := true }
  broken := { facts := [(buildsEstablishment, true), (supportsMacRanges, true)], deed := estEpco "MS support of MAC address range in 5GS indicator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def indicatesMacRanges.watch : Watch indicatesMacRanges where read := fun es => onlyAbout (indicatesMacRangesCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def givesEnforcementReportsCases : List StepCase :=
  [([buildsEstablishment, supportsUrspReporting, enforcementReportAsked], [], [includesUrspReports])]

/-- A UE that supports reporting of URSP rule enforcement, told by the matching URSP rule that a report is required, includes the URSP rule enforcement reports IE. -/
abbrev givesEnforcementReports : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesEnforcementReportsCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (supportsUrspReporting, true), (enforcementReportAsked, true)], deed := includesUrspReports, done := true }
  broken := { facts := [(buildsEstablishment, true), (supportsUrspReporting, true), (enforcementReportAsked, true)], deed := includesUrspReports, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesEnforcementReports.watch : Watch givesEnforcementReports where read := fun es => onlyAbout (givesEnforcementReportsCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def givesUuaaContainerCases : List StepCase :=
  [([buildsEstablishment, supportsUas, forUasServices], [], [estIncludes "service-level device ID set to the CAA-level UAV ID"]),
   ([buildsEstablishment, supportsUas, forUasServices, ussAddressGiven], [], [estIncludes "service-level-AA server address set to the USS address"]),
   ([buildsEstablishment, supportsUas, forUasServices, uuaaPayloadGiven], [], [estIncludes "service-level-AA payload type set to UUAA payload", estIncludes "service-level-AA payload set to the UUAA payload"])]

/-- A UE supporting UAS services that requests a PDU session for UAS services puts in the Service-level-AA container IE the service-level device ID set to its CAA-level UAV ID; the USS address as service-level-AA server address when upper layers give it; the UUAA payload with its payload type when upper layers give it. -/
abbrev givesUuaaContainer : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.1.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesUuaaContainerCases
  demands x := x.done = true
  respected := { facts := [(buildsEstablishment, true), (supportsUas, true), (forUasServices, true)], deed := estIncludes "service-level device ID set to the CAA-level UAV ID", done := true }
  broken := { facts := [(buildsEstablishment, true), (supportsUas, true), (forUasServices, true)], deed := estIncludes "service-level device ID set to the CAA-level UAV ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesUuaaContainer.watch : Watch givesUuaaContainer where read := fun es => onlyAbout (givesUuaaContainerCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

end FiveG.Nas
