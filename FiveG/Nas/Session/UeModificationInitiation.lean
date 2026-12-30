import FiveG.Nas.Session.Vocabulary

/-! The rules of the UE-requested PDU session modification: when the UE starts it, what its PDU SESSION MODIFICATION REQUEST carries, what the SMF does with an MA PDU session modification and a port management information container (24.501 6.4.2.1 to 6.4.2.3). -/
namespace FiveG.Nas

def releasesInsteadOfRevokingCases : List StepCase :=
  [([blockedBy t3396], [], [initiates ueReleaseProc]),
   ([blockedBy t3584], [], [initiates ueReleaseProc]),
   ([blockedBy t3585], [], [initiates ueReleaseProc]),
   ([blockedBy rejectionBackOff], [], [initiates ueReleaseProc])]

/-- A UE that has to revoke reflective QoS for a PDU session while T3396, T3584, T3585 or the back-off timer runs or is deactivated for it starts the UE-requested release of the PDU session instead. -/
abbrev releasesInsteadOfRevoking : Rule (Step revokesRqos) where
  sources := [⟨"24.501", "6.4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesInsteadOfRevokingCases
  demands x := x.done = true
  respected := { facts := [(blockedBy t3396, true)], deed := initiates ueReleaseProc, done := true }
  broken := { facts := [(blockedBy t3396, true)], deed := initiates ueReleaseProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesInsteadOfRevoking.watch : Watch releasesInsteadOfRevoking where read := fun es => onlyAbout (releasesInsteadOfRevokingCases.flatMap (·.2.2)) (ueSteps revokesRqos .whole es)

def noRevokingModificationWhileHeldCases : List StepCase :=
  [([blockedBy t3396], [], [initiates ueModificationProc]),
   ([blockedBy t3584], [], [initiates ueModificationProc]),
   ([blockedBy t3585], [], [initiates ueModificationProc]),
   ([blockedBy rejectionBackOff], [], [initiates ueModificationProc])]

/-- In that situation it does not start a UE-requested modification for the revocation. -/
abbrev noRevokingModificationWhileHeld : Rule (Step revokesRqos) where
  sources := [⟨"24.501", "6.4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRevokingModificationWhileHeldCases
  demands x := x.done = false
  respected := { facts := [(blockedBy t3396, true)], deed := initiates ueModificationProc, done := false }
  broken := { facts := [(blockedBy t3396, true)], deed := initiates ueModificationProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRevokingModificationWhileHeld.watch : Watch noRevokingModificationWhileHeld where read := fun es => onlyAbout (noRevokingModificationWhileHeldCases.flatMap (·.2.2)) (ueSteps revokesRqos .whole es)

def capabilitiesAfterBackOffCases : List StepCase :=
  [([expiredTimer t3396, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, needsCapabilityIndication], [modificationDone], [initiates ueModificationProc]),
   ([expiredTimer t3584, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, needsCapabilityIndication], [modificationDone], [initiates ueModificationProc]),
   ([expiredTimer t3585, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, needsCapabilityIndication], [modificationDone], [initiates ueModificationProc]),
   ([expiredTimer rejectionBackOff, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, needsCapabilityIndication], [modificationDone], [initiates ueModificationProc])]

/-- A UE in single-registration mode with N26 that has still to give its 5GSM parameters and capabilities for a PDN connection made in S1 mode, after the change to N1 mode, and was held back by T3396, T3584, T3585 or the back-off timer, starts the modification for it when that timer expires. -/
abbrev capabilitiesAfterBackOff : Rule (Step backOffEnds) where
  sources := [⟨"24.501", "6.4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitiesAfterBackOffCases
  demands x := x.done = true
  respected := { facts := [(expiredTimer t3396, true), (establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (needsCapabilityIndication, true), (modificationDone, false)], deed := initiates ueModificationProc, done := true }
  broken := { facts := [(expiredTimer t3396, true), (establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (needsCapabilityIndication, true), (modificationDone, false)], deed := initiates ueModificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesAfterBackOff.watch : Watch capabilitiesAfterBackOff where read := fun es => onlyAbout (capabilitiesAfterBackOffCases.flatMap (·.2.2)) (ueSteps backOffEnds .whole es)

def capabilitiesAfterNormalServiceCases : List StepCase :=
  [([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, needsCapabilityIndication, heldInNonAllowedService], [modificationDone], [initiates ueModificationProc])]

/-- The same UE, kept from this modification while in 5GMM-REGISTERED.NON-ALLOWED-SERVICE, starts it on entering 5GMM-REGISTERED.NORMAL-SERVICE. -/
abbrev capabilitiesAfterNormalService : Rule (Step normalServiceEntered) where
  sources := [⟨"24.501", "6.4.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase capabilitiesAfterNormalServiceCases
  demands x := x.done = true
  respected := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (needsCapabilityIndication, true), (heldInNonAllowedService, true), (modificationDone, false)], deed := initiates ueModificationProc, done := true }
  broken := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (needsCapabilityIndication, true), (heldInNonAllowedService, true), (modificationDone, false)], deed := initiates ueModificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def capabilitiesAfterNormalService.watch : Watch capabilitiesAfterNormalService where read := fun es => onlyAbout (capabilitiesAfterNormalServiceCases.flatMap (·.2.2)) (ueSteps normalServiceEntered .whole es)

def noModificationForEmergencyCases : List StepCase :=
  [([emergencySession], [forCapabilityIndication, forErrorCase], [initiates ueModificationProc])]

/-- No UE-requested modification for an emergency PDU session, except one only for item e) of 6.4.2.1 and the error cases of 6.4.1.3 and 6.3.2.3. -/
abbrev noModificationForEmergency : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noModificationForEmergencyCases
  demands x := x.done = false
  respected := { facts := [(emergencySession, true), (forCapabilityIndication, false), (forErrorCase, false)], deed := initiates ueModificationProc, done := false }
  broken := { facts := [(emergencySession, true), (forCapabilityIndication, false), (forErrorCase, false)], deed := initiates ueModificationProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noModificationForEmergency.watch : Watch noModificationForEmergency where read := fun es => onlyAbout (noModificationForEmergencyCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def createsModificationRequestCases : List StepCase :=
  [([], [], [smDeed "PDU SESSION MODIFICATION REQUEST created", smDeed "PTI value not in use allocated", modRequestHas "PTI" "the PTI allocated"])]

/-- To start the modification the UE builds a PDU SESSION MODIFICATION REQUEST, takes a PTI value that no procedure uses and puts it in the PTI IE. -/
abbrev createsModificationRequest : Rule (Step (initiates ueModificationProc)) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase createsModificationRequestCases
  demands x := x.done = true
  respected := { facts := [], deed := smDeed "PDU SESSION MODIFICATION REQUEST created", done := true }
  broken := { facts := [], deed := smDeed "PDU SESSION MODIFICATION REQUEST created", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def createsModificationRequest.watch : Watch createsModificationRequest where read := fun es => onlyAbout (createsModificationRequestCases.flatMap (·.2.2)) (ueSteps (initiates ueModificationProc) .whole es)

def transportsModificationRequestCases : List StepCase :=
  [([], [dataOffChange], [transportsSm modificationRequestName, smDeed "PDU session ID transported with the request", ulRequestTypeIs "modification request", starts t3581]),
   ([dataOffChange], [], [transportsSm modificationRequestName, smDeed "PDU session ID transported with the request", starts t3581])]

/-- It sends the request with the PDU session ID by the NAS transport of 5.4.5, with the request type set to modification request unless the modification reports a change of the 3GPP PS data off UE status, and starts T3581. -/
abbrev transportsModificationRequest : Rule (Step (initiates ueModificationProc)) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase transportsModificationRequestCases
  demands x := x.done = true
  respected := { facts := [(dataOffChange, false)], deed := transportsSm modificationRequestName, done := true }
  broken := { facts := [(dataOffChange, false)], deed := transportsSm modificationRequestName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def transportsModificationRequest.watch : Watch transportsModificationRequest where read := fun es => onlyAbout (transportsModificationRequestCases.flatMap (·.2.2)) (ueSteps (initiates ueModificationProc) .whole es)

def noRequestTypeForDataOffCases : List StepCase :=
  [([dataOffChange], [], [ulRequestTypeIs "modification request"])]

/-- A modification that reports a change of the 3GPP PS data off UE status goes without request type. -/
abbrev noRequestTypeForDataOff : Rule (Step (initiates ueModificationProc)) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRequestTypeForDataOffCases
  demands x := x.done = false
  respected := { facts := [(dataOffChange, true)], deed := ulRequestTypeIs "modification request", done := false }
  broken := { facts := [(dataOffChange, true)], deed := ulRequestTypeIs "modification request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRequestTypeForDataOff.watch : Watch noRequestTypeForDataOff where read := fun es => onlyAbout (noRequestTypeForDataOffCases.flatMap (·.2.2)) (ueSteps (initiates ueModificationProc) .whole es)

def requestsQosHandlingCases : List StepCase :=
  [([requestsSpecificQos], [buildsEstablishment, controlPlaneOnly], [modRequestHas "Requested QoS rules or Requested QoS flow descriptions" "requested QoS rules, requested QoS flow descriptions or both"])]

/-- Asking a specific QoS handling for a PDU session without the control plane only indication, the request carries the Requested QoS rules IE, the Requested QoS flow descriptions IE, or both. -/
abbrev requestsQosHandling : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase requestsQosHandlingCases
  demands x := x.done = true
  respected := { facts := [(requestsSpecificQos, true), (buildsEstablishment, false), (controlPlaneOnly, false)], deed := modRequestHas "Requested QoS rules or Requested QoS flow descriptions" "requested QoS rules, requested QoS flow descriptions or both", done := true }
  broken := { facts := [(requestsSpecificQos, true), (buildsEstablishment, false), (controlPlaneOnly, false)], deed := modRequestHas "Requested QoS rules or Requested QoS flow descriptions" "requested QoS rules, requested QoS flow descriptions or both", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def requestsQosHandling.watch : Watch requestsQosHandling where read := fun es => onlyAbout (requestsQosHandlingCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def onlyOwnFiltersCases : List StepCase :=
  [([], [buildsEstablishment], [modRequestHas "Requested QoS rules" "modification or deletion of a packet filter not created by the UE"])]

/-- The UE asks to modify or delete only packet filters that it created. -/
abbrev onlyOwnFilters : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase onlyOwnFiltersCases
  demands x := x.done = false
  respected := { facts := [(buildsEstablishment, false)], deed := modRequestHas "Requested QoS rules" "modification or deletion of a packet filter not created by the UE", done := false }
  broken := { facts := [(buildsEstablishment, false)], deed := modRequestHas "Requested QoS rules" "modification or deletion of a packet filter not created by the UE", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyOwnFilters.watch : Watch onlyOwnFilters where read := fun es => onlyAbout (onlyOwnFiltersCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def asksSegregationCases : List StepCase :=
  [([wantsDedicatedFlow], [buildsEstablishment], [modRequestHas "Requested QoS rules" "rule operation code: Create new QoS rule", modRequestHas "Requested QoS rules" "segregation bit: Segregation requested"])]

/-- To have service data flows bound to a dedicated QoS flow, the UE asks for a new QoS rule with the segregation bit set. -/
abbrev asksSegregation : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase asksSegregationCases
  demands x := x.done = true
  respected := { facts := [(wantsDedicatedFlow, true), (buildsEstablishment, false)], deed := modRequestHas "Requested QoS rules" "rule operation code: Create new QoS rule", done := true }
  broken := { facts := [(wantsDedicatedFlow, true), (buildsEstablishment, false)], deed := modRequestHas "Requested QoS rules" "rule operation code: Create new QoS rule", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksSegregation.watch : Watch asksSegregation where read := fun es => onlyAbout (asksSegregationCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def qriOfRequestCases : List StepCase :=
  [([requestsSpecificQos, newRulesAsked], [buildsEstablishment], [modRequestHas "Requested QoS rules" "QRI: no QoS rule identifier assigned"]),
   ([requestsSpecificQos], [buildsEstablishment, newRulesAsked], [modRequestHas "Requested QoS rules" "QRI: those of the existing QoS rules concerned"])]

/-- The QRI of a newly created requested QoS rule says that no identifier is assigned; otherwise it is the one of the existing rule that the handling concerns. -/
abbrev qriOfRequest : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase qriOfRequestCases
  demands x := x.done = true
  respected := { facts := [(requestsSpecificQos, true), (newRulesAsked, true), (buildsEstablishment, false)], deed := modRequestHas "Requested QoS rules" "QRI: no QoS rule identifier assigned", done := true }
  broken := { facts := [(requestsSpecificQos, true), (newRulesAsked, true), (buildsEstablishment, false)], deed := modRequestHas "Requested QoS rules" "QRI: no QoS rule identifier assigned", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qriOfRequest.watch : Watch qriOfRequest where read := fun es => onlyAbout (qriOfRequestCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def qfiOfRequestCases : List StepCase :=
  [([requestsSpecificQos, newDescriptionsAsked], [buildsEstablishment], [modRequestHas "Requested QoS flow descriptions" "QFI: no QoS flow identifier assigned"]),
   ([requestsSpecificQos], [buildsEstablishment, newDescriptionsAsked], [modRequestHas "Requested QoS flow descriptions" "QFI: those of the existing QoS flow descriptions concerned"])]

/-- Likewise for the QFI of a requested QoS flow description. -/
abbrev qfiOfRequest : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase qfiOfRequestCases
  demands x := x.done = true
  respected := { facts := [(requestsSpecificQos, true), (newDescriptionsAsked, true), (buildsEstablishment, false)], deed := modRequestHas "Requested QoS flow descriptions" "QFI: no QoS flow identifier assigned", done := true }
  broken := { facts := [(requestsSpecificQos, true), (newDescriptionsAsked, true), (buildsEstablishment, false)], deed := modRequestHas "Requested QoS flow descriptions" "QFI: no QoS flow identifier assigned", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def qfiOfRequest.watch : Watch qfiOfRequest where read := fun es => onlyAbout (qfiOfRequestCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def mbsContainerInRequestCases : List StepCase :=
  [([mbsJoinOp], [buildsEstablishment], [modRequestHas "Requested MBS container" "MBS operation: Join multicast MBS session", modRequestHas "Requested MBS container" "multicast MBS session information"]),
   ([mbsLeaveOp], [buildsEstablishment], [modRequestHas "Requested MBS container" "MBS operation: Leave MBS session", modRequestHas "Requested MBS container" "multicast MBS session information"]),
   ([mbsJoinOp, mbsIdTmgi], [buildsEstablishment], [modRequestHas "Requested MBS container" "Type of multicast MBS session ID: TMGI", modRequestHas "Requested MBS container" "multicast MBS session ID: the TMGI"]),
   ([mbsLeaveOp, mbsIdTmgi], [buildsEstablishment], [modRequestHas "Requested MBS container" "Type of multicast MBS session ID: TMGI", modRequestHas "Requested MBS container" "multicast MBS session ID: the TMGI"]),
   ([mbsJoinOp, mbsIdSource], [buildsEstablishment], [modRequestHas "Requested MBS container" "Type of multicast MBS session ID: source specific IP multicast address for IPv4 or for IPv6", modRequestHas "Requested MBS container" "Source and Destination IP address information: the addresses of the session"]),
   ([mbsLeaveOp, mbsIdSource], [buildsEstablishment], [modRequestHas "Requested MBS container" "Type of multicast MBS session ID: source specific IP multicast address for IPv4 or for IPv6", modRequestHas "Requested MBS container" "Source and Destination IP address information: the addresses of the session"])]

/-- To join or leave multicast MBS sessions of the PDU session the request has a Requested MBS container with the operation and the information of each session, whose ID type follows the ID the UE has: the TMGI as ID, or the source and destination IP address information. -/
abbrev mbsContainerInRequest : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mbsContainerInRequestCases
  demands x := x.done = true
  respected := { facts := [(mbsJoinOp, true), (buildsEstablishment, false)], deed := modRequestHas "Requested MBS container" "MBS operation: Join multicast MBS session", done := true }
  broken := { facts := [(mbsJoinOp, true), (buildsEstablishment, false)], deed := modRequestHas "Requested MBS container" "MBS operation: Join multicast MBS session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mbsContainerInRequest.watch : Watch mbsContainerInRequest where read := fun es => onlyAbout (mbsContainerInRequestCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def noLocalJoinOutsideAreaCases : List StepCase :=
  [([localMbs, validMbsArea], [taiInMbsArea, cellInMbsArea], [joinsMbs])]

/-- With valid information of the MBS service areas of a multicast MBS session for local MBS service, the UE should not ask to join it while neither its TAI nor the CGI of its cell is in one of them. -/
abbrev noLocalJoinOutsideArea : Rule (Step wantsMbsJoin) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase noLocalJoinOutsideAreaCases
  demands x := x.done = false
  respected := { facts := [(localMbs, true), (validMbsArea, true), (taiInMbsArea, false), (cellInMbsArea, false)], deed := joinsMbs, done := false }
  broken := { facts := [(localMbs, true), (validMbsArea, true), (taiInMbsArea, false), (cellInMbsArea, false)], deed := joinsMbs, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noLocalJoinOutsideArea.watch : Watch noLocalJoinOutsideArea where read := fun es => onlyAbout (noLocalJoinOutsideAreaCases.flatMap (·.2.2)) (ueSteps wantsMbsJoin .whole es)

def rqosBitAfterS1Cases : List StepCase :=
  [([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, ipOrEthernet, givesRqosSupport], [buildsEstablishment, controlPlaneOnly, indicatedBefore "RQoS", rqosRevoked], [modRequestHas "5GSM capability" "RQoS bit: Reflective QoS supported"]),
   ([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, ipOrEthernet, givesRqosNoSupport], [buildsEstablishment, controlPlaneOnly, indicatedBefore "RQoS"], [modRequestHas "5GSM capability" "RQoS bit: Reflective QoS not supported"])]

/-- For an IP or Ethernet PDN connection made in S1 mode, after the change to N1 mode in single-registration mode with N26 and without the control plane only indication, the modification that first gives the reflective QoS support sets the RQoS bit to supported, or to not supported; supported never after a revocation. -/
abbrev rqosBitAfterS1 : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase rqosBitAfterS1Cases
  demands x := x.done = true
  respected := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (ipOrEthernet, true), (givesRqosSupport, true), (buildsEstablishment, false), (controlPlaneOnly, false), (indicatedBefore "RQoS", false), (rqosRevoked, false)], deed := modRequestHas "5GSM capability" "RQoS bit: Reflective QoS supported", done := true }
  broken := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (ipOrEthernet, true), (givesRqosSupport, true), (buildsEstablishment, false), (controlPlaneOnly, false), (indicatedBefore "RQoS", false), (rqosRevoked, false)], deed := modRequestHas "5GSM capability" "RQoS bit: Reflective QoS supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rqosBitAfterS1.watch : Watch rqosBitAfterS1 where read := fun es => onlyAbout (rqosBitAfterS1Cases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def rqosBitAtRevocationCases : List StepCase :=
  [([revokingRqos], [buildsEstablishment, controlPlaneOnly], [modRequestHas "5GSM capability" "RQoS bit: Reflective QoS not supported"])]

/-- A modification that revokes reflective QoS for a PDU session without the control plane only indication sets the RQoS bit to not supported. -/
abbrev rqosBitAtRevocation : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase rqosBitAtRevocationCases
  demands x := x.done = true
  respected := { facts := [(revokingRqos, true), (buildsEstablishment, false), (controlPlaneOnly, false)], deed := modRequestHas "5GSM capability" "RQoS bit: Reflective QoS not supported", done := true }
  broken := { facts := [(revokingRqos, true), (buildsEstablishment, false), (controlPlaneOnly, false)], deed := modRequestHas "5GSM capability" "RQoS bit: Reflective QoS not supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rqosBitAtRevocation.watch : Watch rqosBitAtRevocation where read := fun es => onlyAbout (rqosBitAtRevocationCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def neverRqosAgainCases : List StepCase :=
  [([rqosRevoked], [buildsEstablishment], [modRequestHas "5GSM capability" "RQoS bit: Reflective QoS supported"])]

/-- After that, no request indicates support of reflective QoS for the rest of the life of the PDU session. -/
abbrev neverRqosAgain : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase neverRqosAgainCases
  demands x := x.done = false
  respected := { facts := [(rqosRevoked, true), (buildsEstablishment, false)], deed := modRequestHas "5GSM capability" "RQoS bit: Reflective QoS supported", done := false }
  broken := { facts := [(rqosRevoked, true), (buildsEstablishment, false)], deed := modRequestHas "5GSM capability" "RQoS bit: Reflective QoS supported", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def neverRqosAgain.watch : Watch neverRqosAgain where read := fun es => onlyAbout (neverRqosAgainCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def mh6BitAfterS1Cases : List StepCase :=
  [([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, sessionType "IPv6", givesMh6Support], [buildsEstablishment, controlPlaneOnly, indicatedBefore "MH6-PDU"], [modRequestHas "5GSM capability" "MH6-PDU bit: Multi-homed IPv6 PDU session supported"]),
   ([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, sessionType "IPv6", givesMh6NoSupport], [buildsEstablishment, controlPlaneOnly, indicatedBefore "MH6-PDU"], [modRequestHas "5GSM capability" "MH6-PDU bit: Multi-homed IPv6 PDU session not supported"]),
   ([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, sessionType "IPv4v6", givesMh6Support], [buildsEstablishment, controlPlaneOnly, indicatedBefore "MH6-PDU"], [modRequestHas "5GSM capability" "MH6-PDU bit: Multi-homed IPv6 PDU session supported"]),
   ([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, sessionType "IPv4v6", givesMh6NoSupport], [buildsEstablishment, controlPlaneOnly, indicatedBefore "MH6-PDU"], [modRequestHas "5GSM capability" "MH6-PDU bit: Multi-homed IPv6 PDU session not supported"])]

/-- Likewise for an IPv6 or IPv4v6 PDN connection, the MH6-PDU bit says whether multi-homed IPv6 PDU sessions are supported, in the first modification that gives it. -/
abbrev mh6BitAfterS1 : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase mh6BitAfterS1Cases
  demands x := x.done = true
  respected := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (sessionType "IPv6", true), (givesMh6Support, true), (buildsEstablishment, false), (controlPlaneOnly, false), (indicatedBefore "MH6-PDU", false)], deed := modRequestHas "5GSM capability" "MH6-PDU bit: Multi-homed IPv6 PDU session supported", done := true }
  broken := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (sessionType "IPv6", true), (givesMh6Support, true), (buildsEstablishment, false), (controlPlaneOnly, false), (indicatedBefore "MH6-PDU", false)], deed := modRequestHas "5GSM capability" "MH6-PDU bit: Multi-homed IPv6 PDU session supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mh6BitAfterS1.watch : Watch mh6BitAfterS1 where read := fun es => onlyAbout (mh6BitAfterS1Cases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def filterNumberAfterS1Cases : List StepCase :=
  [([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, ipOrEthernet, moreThan16Filters], [buildsEstablishment, controlPlaneOnly, indicatedBefore "packet filters"], [modRequestHas "Maximum number of supported packet filters" "the number supported for the PDU session"])]

/-- Such an IP or Ethernet PDN connection, for which the UE supports more than 16 packet filters, gets the number it supports in the first modification that gives it. -/
abbrev filterNumberAfterS1 : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase filterNumberAfterS1Cases
  demands x := x.done = true
  respected := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (ipOrEthernet, true), (moreThan16Filters, true), (buildsEstablishment, false), (controlPlaneOnly, false), (indicatedBefore "packet filters", false)], deed := modRequestHas "Maximum number of supported packet filters" "the number supported for the PDU session", done := true }
  broken := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (ipOrEthernet, true), (moreThan16Filters, true), (buildsEstablishment, false), (controlPlaneOnly, false), (indicatedBefore "packet filters", false)], deed := modRequestHas "Maximum number of supported packet filters" "the number supported for the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def filterNumberAfterS1.watch : Watch filterNumberAfterS1 where read := fun es => onlyAbout (filterNumberAfterS1Cases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def integrityRateAfterS1Cases : List StepCase :=
  [([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26], [buildsEstablishment, controlPlaneOnly, indicatedBefore "integrity rate"], [modRequestHas "Integrity protection maximum data rate" ""])]

/-- Such a PDN connection without the control plane only indication gets the Integrity protection maximum data rate IE until a modification with it succeeded. -/
abbrev integrityRateAfterS1 : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase integrityRateAfterS1Cases
  demands x := x.done = true
  respected := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (buildsEstablishment, false), (controlPlaneOnly, false), (indicatedBefore "integrity rate", false)], deed := modRequestHas "Integrity protection maximum data rate" "", done := true }
  broken := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (buildsEstablishment, false), (controlPlaneOnly, false), (indicatedBefore "integrity rate", false)], deed := modRequestHas "Integrity protection maximum data rate" "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def integrityRateAfterS1.watch : Watch integrityRateAfterS1 where read := fun es => onlyAbout (integrityRateAfterS1Cases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def causeWhenDeletingForErrorsCases : List StepCase :=
  [([deletesForErrors], [buildsEstablishment], [modRequestHas smCauseIe "a 5GSM cause"])]

/-- A modification that asks to delete QoS rules, QoS flow descriptions or mapped EPS bearer contexts for errors carries a 5GSM cause, as 6.3.2.3, 6.3.2.4 and 6.4.1.3 say. -/
abbrev causeWhenDeletingForErrors : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase causeWhenDeletingForErrorsCases
  demands x := x.done = true
  respected := { facts := [(deletesForErrors, true), (buildsEstablishment, false)], deed := modRequestHas smCauseIe "a 5GSM cause", done := true }
  broken := { facts := [(deletesForErrors, true), (buildsEstablishment, false)], deed := modRequestHas smCauseIe "a 5GSM cause", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def causeWhenDeletingForErrors.watch : Watch causeWhenDeletingForErrors where read := fun es => onlyAbout (causeWhenDeletingForErrorsCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def dataOffStatusInModificationCases : List StepCase :=
  [([dataOffChange], [buildsEstablishment], [givesDataOffStatus])]

/-- A modification that reports a change of the 3GPP PS data off UE status gives this status in the Extended protocol configuration options IE. -/
abbrev dataOffStatusInModification : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dataOffStatusInModificationCases
  demands x := x.done = true
  respected := { facts := [(dataOffChange, true), (buildsEstablishment, false)], deed := givesDataOffStatus, done := true }
  broken := { facts := [(dataOffChange, true), (buildsEstablishment, false)], deed := givesDataOffStatus, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataOffStatusInModification.watch : Watch dataOffStatusInModification where read := fun es => onlyAbout (dataOffStatusInModificationCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def alwaysOnAfterS1Cases : List StepCase :=
  [([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, wantsAlwaysOn], [buildsEstablishment, controlPlaneOnly, indicatedBefore "always-on"], [modRequestHas "Always-on PDU session requested" "Always-on PDU session requested"])]

/-- Such a PDN connection that the UE wants always-on gets the Always-on PDU session requested IE until a modification asked it with success. -/
abbrev alwaysOnAfterS1 : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase alwaysOnAfterS1Cases
  demands x := x.done = true
  respected := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (wantsAlwaysOn, true), (buildsEstablishment, false), (controlPlaneOnly, false), (indicatedBefore "always-on", false)], deed := modRequestHas "Always-on PDU session requested" "Always-on PDU session requested", done := true }
  broken := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (wantsAlwaysOn, true), (buildsEstablishment, false), (controlPlaneOnly, false), (indicatedBefore "always-on", false)], deed := modRequestHas "Always-on PDU session requested" "Always-on PDU session requested", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def alwaysOnAfterS1.watch : Watch alwaysOnAfterS1 where read := fun es => onlyAbout (alwaysOnAfterS1Cases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def mayIndicatePortTransferCases : List StepCase :=
  [([supportsPortTransfer], [buildsEstablishment], [modRequestHas "5GSM capability" "TPMIC bit: transfer of port management information containers supported"])]

/-- A UE that supports the transfer of port management information containers may say so with the TPMIC bit. -/
abbrev mayIndicatePortTransfer : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayIndicatePortTransferCases
  demands x := x.done = true
  respected := { facts := [(supportsPortTransfer, true), (buildsEstablishment, false)], deed := modRequestHas "5GSM capability" "TPMIC bit: transfer of port management information containers supported", done := true }
  broken := { facts := [(supportsPortTransfer, true), (buildsEstablishment, false)], deed := modRequestHas "5GSM capability" "TPMIC bit: transfer of port management information containers supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayIndicatePortTransfer.watch : Watch mayIndicatePortTransfer where read := fun es => onlyAbout (mayIndicatePortTransferCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def noPortTransferBitWithoutSupportCases : List StepCase :=
  [([], [buildsEstablishment, supportsPortTransfer], [modRequestHas "5GSM capability" "TPMIC bit: transfer of port management information containers supported"])]

/-- One that does not support it does not set this bit. -/
abbrev noPortTransferBitWithoutSupport : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noPortTransferBitWithoutSupportCases
  demands x := x.done = false
  respected := { facts := [(buildsEstablishment, false), (supportsPortTransfer, false)], deed := modRequestHas "5GSM capability" "TPMIC bit: transfer of port management information containers supported", done := false }
  broken := { facts := [(buildsEstablishment, false), (supportsPortTransfer, false)], deed := modRequestHas "5GSM capability" "TPMIC bit: transfer of port management information containers supported", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noPortTransferBitWithoutSupport.watch : Watch noPortTransferBitWithoutSupport where read := fun es => onlyAbout (noPortTransferBitWithoutSupportCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def portContainerInModificationCases : List StepCase :=
  [([portInfoToDeliver], [buildsEstablishment], [modRequestHas "Port management information container" ""])]

/-- A port management information container to deliver goes in the request. -/
abbrev portContainerInModification : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase portContainerInModificationCases
  demands x := x.done = true
  respected := { facts := [(portInfoToDeliver, true), (buildsEstablishment, false)], deed := modRequestHas "Port management information container" "", done := true }
  broken := { facts := [(portInfoToDeliver, true), (buildsEstablishment, false)], deed := modRequestHas "Port management information container" "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def portContainerInModification.watch : Watch portContainerInModification where read := fun es => onlyAbout (portContainerInModificationCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def compressionRenegotiationCases : List StepCase :=
  [([renegotiatesIpCompression, networkOffersIpCompression], [buildsEstablishment], [modRequestHas "IP header compression configuration" ""]),
   ([renegotiatesEthernetCompression, networkOffersEthernetCompression], [buildsEstablishment], [modRequestHas "Ethernet header compression configuration" ""])]

/-- To re-negotiate the IP, or the Ethernet, header compression configuration with a network that offers control plane CIoT 5GS optimization with it, the UE puts the configuration IE in the request. -/
abbrev compressionRenegotiation : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase compressionRenegotiationCases
  demands x := x.done = true
  respected := { facts := [(renegotiatesIpCompression, true), (networkOffersIpCompression, true), (buildsEstablishment, false)], deed := modRequestHas "IP header compression configuration" "", done := true }
  broken := { facts := [(renegotiatesIpCompression, true), (networkOffersIpCompression, true), (buildsEstablishment, false)], deed := modRequestHas "IP header compression configuration" "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def compressionRenegotiation.watch : Watch compressionRenegotiation where read := fun es => onlyAbout (compressionRenegotiationCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def noRenegotiationWithoutOfferCases : List StepCase :=
  [([renegotiatesIpCompression], [buildsEstablishment, networkOffersIpCompression], [modRequestHas "IP header compression configuration" ""]),
   ([renegotiatesEthernetCompression], [buildsEstablishment, networkOffersEthernetCompression], [modRequestHas "Ethernet header compression configuration" ""])]

/-- Not with a network that did not offer it. -/
abbrev noRenegotiationWithoutOffer : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRenegotiationWithoutOfferCases
  demands x := x.done = false
  respected := { facts := [(renegotiatesIpCompression, true), (buildsEstablishment, false), (networkOffersIpCompression, false)], deed := modRequestHas "IP header compression configuration" "", done := false }
  broken := { facts := [(renegotiatesIpCompression, true), (buildsEstablishment, false), (networkOffersIpCompression, false)], deed := modRequestHas "IP header compression configuration" "", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRenegotiationWithoutOffer.watch : Watch noRenegotiationWithoutOffer where read := fun es => onlyAbout (noRenegotiationWithoutOfferCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def negotiatesCompressionAfterS1Cases : List StepCase :=
  [([singleRegistration, networkSupportsN26, sessionType "IPv4", ueOffersIpCompression, networkOffersIpCompression], [], [initiates ueModificationProc, modRequestHas "IP header compression configuration" ""]),
   ([singleRegistration, networkSupportsN26, sessionType "IPv6", ueOffersIpCompression, networkOffersIpCompression], [], [initiates ueModificationProc, modRequestHas "IP header compression configuration" ""]),
   ([singleRegistration, networkSupportsN26, sessionType "IPv4v6", ueOffersIpCompression, networkOffersIpCompression], [], [initiates ueModificationProc, modRequestHas "IP header compression configuration" ""]),
   ([singleRegistration, networkSupportsN26, sessionType "Ethernet", ueOffersEthernetCompression, networkOffersEthernetCompression], [], [initiates ueModificationProc, modRequestHas "Ethernet header compression configuration" ""])]

/-- After a change from S1 mode to N1 mode in single-registration mode with N26, when both the UE at registration and the network offered control plane CIoT 5GS optimization with IP header compression, each IP PDU session gets a modification that negotiates it with the IE; the same for Ethernet header compression and an Ethernet PDU session. -/
abbrev negotiatesCompressionAfterS1 : Rule (Step changedToN1) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase negotiatesCompressionAfterS1Cases
  demands x := x.done = true
  respected := { facts := [(singleRegistration, true), (networkSupportsN26, true), (sessionType "IPv4", true), (ueOffersIpCompression, true), (networkOffersIpCompression, true)], deed := initiates ueModificationProc, done := true }
  broken := { facts := [(singleRegistration, true), (networkSupportsN26, true), (sessionType "IPv4", true), (ueOffersIpCompression, true), (networkOffersIpCompression, true)], deed := initiates ueModificationProc, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def negotiatesCompressionAfterS1.watch : Watch negotiatesCompressionAfterS1 where read := fun es => onlyAbout (negotiatesCompressionAfterS1Cases.flatMap (·.2.2)) (ueSteps changedToN1 .whole es)

def c2ContainerInModificationCases : List StepCase :=
  [([modifiesForC2], [buildsEstablishment], [modRequestHas "Service-level-AA container" "service-level device ID: the CAA-level UAV ID"]),
   ([modifiesForC2, c2PayloadAvailable], [buildsEstablishment], [modRequestHas "Service-level-AA container" "service-level-AA payload: the C2 authorization payload", modRequestHas "Service-level-AA container" "service-level-AA payload type: C2 authorization payload"])]

/-- Modifying an established PDU session for C2 communication, the request has a Service-level-AA container with the CAA-level UAV ID as device ID and, when the UE has it, the C2 authorization payload with its payload type. -/
abbrev c2ContainerInModification : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase c2ContainerInModificationCases
  demands x := x.done = true
  respected := { facts := [(modifiesForC2, true), (buildsEstablishment, false)], deed := modRequestHas "Service-level-AA container" "service-level device ID: the CAA-level UAV ID", done := true }
  broken := { facts := [(modifiesForC2, true), (buildsEstablishment, false)], deed := modRequestHas "Service-level-AA container" "service-level device ID: the CAA-level UAV ID", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def c2ContainerInModification.watch : Watch c2ContainerInModification where read := fun es => onlyAbout (c2ContainerInModificationCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def mayGiveDelayBudgetCases : List StepCase :=
  [([modifiesPinSession], [buildsEstablishment], [modRequestHas "Non-3GPP delay budget" ""])]

/-- Modifying an established PDU session for PIN-DN or PIN indirect communication, the UE may give the Non-3GPP delay budget IE. -/
abbrev mayGiveDelayBudget : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayGiveDelayBudgetCases
  demands x := x.done = true
  respected := { facts := [(modifiesPinSession, true), (buildsEstablishment, false)], deed := modRequestHas "Non-3GPP delay budget" "", done := true }
  broken := { facts := [(modifiesPinSession, true), (buildsEstablishment, false)], deed := modRequestHas "Non-3GPP delay budget" "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveDelayBudget.watch : Watch mayGiveDelayBudget where read := fun es => onlyAbout (mayGiveDelayBudgetCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def noDelayBudgetOtherwiseCases : List StepCase :=
  [([], [buildsEstablishment, modifiesPinSession], [modRequestHas "Non-3GPP delay budget" ""])]

/-- Not in another modification. -/
abbrev noDelayBudgetOtherwise : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noDelayBudgetOtherwiseCases
  demands x := x.done = false
  respected := { facts := [(buildsEstablishment, false), (modifiesPinSession, false)], deed := modRequestHas "Non-3GPP delay budget" "", done := false }
  broken := { facts := [(buildsEstablishment, false), (modifiesPinSession, false)], deed := modRequestHas "Non-3GPP delay budget" "", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noDelayBudgetOtherwise.watch : Watch noDelayBudgetOtherwise where read := fun es => onlyAbout (noDelayBudgetOtherwiseCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def dnsRequestAfterS1Cases : List StepCase :=
  [([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, supportsDnsInPco, sessionType "IPv4"], [buildsEstablishment, indicatedBefore "DNS"], [modRequestHas epcoIe "DNS server IPv4 address request"]),
   ([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, supportsDnsInPco, sessionType "IPv4v6"], [buildsEstablishment, indicatedBefore "DNS"], [modRequestHas epcoIe "DNS server IPv4 address request", modRequestHas epcoIe "DNS server IPv6 address request"]),
   ([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, supportsDnsInPco, sessionType "IPv6"], [buildsEstablishment, indicatedBefore "DNS"], [modRequestHas epcoIe "DNS server IPv6 address request"])]

/-- For such a PDN connection, a UE that supports DNS server addresses in protocol configuration options asks in the Extended protocol configuration options for the IPv4 ones of an IPv4 or IPv4v6 PDU session and the IPv6 ones of an IPv6 or IPv4v6 one, until a modification gave this support. -/
abbrev dnsRequestAfterS1 : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase dnsRequestAfterS1Cases
  demands x := x.done = true
  respected := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (supportsDnsInPco, true), (sessionType "IPv4", true), (buildsEstablishment, false), (indicatedBefore "DNS", false)], deed := modRequestHas epcoIe "DNS server IPv4 address request", done := true }
  broken := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (supportsDnsInPco, true), (sessionType "IPv4", true), (buildsEstablishment, false), (indicatedBefore "DNS", false)], deed := modRequestHas epcoIe "DNS server IPv4 address request", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dnsRequestAfterS1.watch : Watch dnsRequestAfterS1 where read := fun es => onlyAbout (dnsRequestAfterS1Cases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def rediscoveryAfterS1Cases : List StepCase :=
  [([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, supportsEasRediscovery], [buildsEstablishment, indicatedBefore "EAS rediscovery"], [modRequestHas epcoIe "EAS rediscovery support indication"])]

/-- For such a PDN connection, a UE that supports EAS rediscovery indicates it in the Extended protocol configuration options, until a modification gave it. -/
abbrev rediscoveryAfterS1 : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase rediscoveryAfterS1Cases
  demands x := x.done = true
  respected := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (supportsEasRediscovery, true), (buildsEstablishment, false), (indicatedBefore "EAS rediscovery", false)], deed := modRequestHas epcoIe "EAS rediscovery support indication", done := true }
  broken := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (supportsEasRediscovery, true), (buildsEstablishment, false), (indicatedBefore "EAS rediscovery", false)], deed := modRequestHas epcoIe "EAS rediscovery support indication", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rediscoveryAfterS1.watch : Watch rediscoveryAfterS1 where read := fun es => onlyAbout (rediscoveryAfterS1Cases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def edcAfterS1Cases : List StepCase :=
  [([establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, supportsEdc], [buildsEstablishment, indicatedBefore "EDC"], [modRequestHas epcoIe "EDC support indicator"])]

/-- Likewise for the support of EDC. -/
abbrev edcAfterS1 : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase edcAfterS1Cases
  demands x := x.done = true
  respected := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (supportsEdc, true), (buildsEstablishment, false), (indicatedBefore "EDC", false)], deed := modRequestHas epcoIe "EDC support indicator", done := true }
  broken := { facts := [(establishedInS1, true), (afterChangeToN1, true), (singleRegistration, true), (networkSupportsN26, true), (supportsEdc, true), (buildsEstablishment, false), (indicatedBefore "EDC", false)], deed := modRequestHas epcoIe "EDC support indicator", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def edcAfterS1.watch : Watch edcAfterS1 where read := fun es => onlyAbout (edcAfterS1Cases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def urspReportsInModificationCases : List StepCase :=
  [([reportsUrsp], [buildsEstablishment, establishedInS1], [modRequestHas "URSP rule enforcement reports" ""]),
   ([reportsUrsp, establishedInS1, afterChangeToN1, singleRegistration, networkSupportsN26, enforcedInS1], [buildsEstablishment], [modRequestHas "URSP rule enforcement reports" ""])]

/-- A UE that supports URSP rule enforcement reports and is asked by the matching URSP rule to report puts the reports in the request, for an established PDU session, or for a PDN connection after the change to N1 mode in single-registration mode with N26 when the rule was newly enforced in S1 mode. -/
abbrev urspReportsInModification : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase urspReportsInModificationCases
  demands x := x.done = true
  respected := { facts := [(reportsUrsp, true), (buildsEstablishment, false), (establishedInS1, false)], deed := modRequestHas "URSP rule enforcement reports" "", done := true }
  broken := { facts := [(reportsUrsp, true), (buildsEstablishment, false), (establishedInS1, false)], deed := modRequestHas "URSP rule enforcement reports" "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def urspReportsInModification.watch : Watch urspReportsInModification where read := fun es => onlyAbout (urspReportsInModificationCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def mayIndicateRtpmmiiCases : List StepCase :=
  [([supportsRtpmmii], [buildsEstablishment], [modRequestHas "5GSM capability" "RTPMMII bit: (S)RTP multiplexed media identification information supported"])]

/-- A UE that supports (S)RTP multiplexed media identification information may say so with the RTPMMII bit. -/
abbrev mayIndicateRtpmmii : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayIndicateRtpmmiiCases
  demands x := x.done = true
  respected := { facts := [(supportsRtpmmii, true), (buildsEstablishment, false)], deed := modRequestHas "5GSM capability" "RTPMMII bit: (S)RTP multiplexed media identification information supported", done := true }
  broken := { facts := [(supportsRtpmmii, true), (buildsEstablishment, false)], deed := modRequestHas "5GSM capability" "RTPMMII bit: (S)RTP multiplexed media identification information supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayIndicateRtpmmii.watch : Watch mayIndicateRtpmmii where read := fun es => onlyAbout (mayIndicateRtpmmiiCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def noRtpmmiiWithoutSupportCases : List StepCase :=
  [([], [buildsEstablishment, supportsRtpmmii], [modRequestHas "5GSM capability" "RTPMMII bit: (S)RTP multiplexed media identification information supported"])]

/-- One that does not support it does not set this bit. -/
abbrev noRtpmmiiWithoutSupport : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRtpmmiiWithoutSupportCases
  demands x := x.done = false
  respected := { facts := [(buildsEstablishment, false), (supportsRtpmmii, false)], deed := modRequestHas "5GSM capability" "RTPMMII bit: (S)RTP multiplexed media identification information supported", done := false }
  broken := { facts := [(buildsEstablishment, false), (supportsRtpmmii, false)], deed := modRequestHas "5GSM capability" "RTPMMII bit: (S)RTP multiplexed media identification information supported", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRtpmmiiWithoutSupport.watch : Watch noRtpmmiiWithoutSupport where read := fun es => onlyAbout (noRtpmmiiWithoutSupportCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def mayAskMaUpgradeCases : List StepCase :=
  [([establishedInS1, afterChangeToN1, atsssNetwork], [buildsEstablishment, controlPlaneOnly], [smDeed "modification of the PDU session to an MA PDU session asked", maInfoIs "MA PDU session network upgrade is allowed"])]

/-- For a PDN connection made in S1 mode without the control plane only indication, after the change to N1 mode in a network that supports ATSSS, the UE may ask to make it an MA PDU session, or may let the network do so. -/
abbrev mayAskMaUpgrade : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayAskMaUpgradeCases
  demands x := x.done = true
  respected := { facts := [(establishedInS1, true), (afterChangeToN1, true), (atsssNetwork, true), (buildsEstablishment, false), (controlPlaneOnly, false)], deed := smDeed "modification of the PDU session to an MA PDU session asked", done := true }
  broken := { facts := [(establishedInS1, true), (afterChangeToN1, true), (atsssNetwork, true), (buildsEstablishment, false), (controlPlaneOnly, false)], deed := smDeed "modification of the PDU session to an MA PDU session asked", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskMaUpgrade.watch : Watch mayAskMaUpgrade where read := fun es => onlyAbout (mayAskMaUpgradeCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def allowsUpgradeWithRequestTypeCases : List StepCase :=
  [([allowsMaUpgrade], [buildsEstablishment], [maInfoIs "MA PDU session network upgrade is allowed", ulRequestTypeIs "modification request"])]

/-- To let the network upgrade it, the UL NAS TRANSPORT says so in the MA PDU session information IE, with the request type modification request. -/
abbrev allowsUpgradeWithRequestType : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase allowsUpgradeWithRequestTypeCases
  demands x := x.done = true
  respected := { facts := [(allowsMaUpgrade, true), (buildsEstablishment, false)], deed := maInfoIs "MA PDU session network upgrade is allowed", done := true }
  broken := { facts := [(allowsMaUpgrade, true), (buildsEstablishment, false)], deed := maInfoIs "MA PDU session network upgrade is allowed", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowsUpgradeWithRequestType.watch : Watch allowsUpgradeWithRequestType where read := fun es => onlyAbout (allowsUpgradeWithRequestTypeCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def atsssBitsForMaCases : List StepCase :=
  [([asksMaUpgrade], [buildsEstablishment], [modRequestHas "5GSM capability" "ATSSS-ST bits: the ATSSS-LL and MPTCP functionalities supported", modRequestHas "5GSM capability" "ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP and MPQUIC-E bits: the functionalities supported"]),
   ([allowsMaUpgrade], [buildsEstablishment], [modRequestHas "5GSM capability" "ATSSS-ST bits: the ATSSS-LL and MPTCP functionalities supported", modRequestHas "5GSM capability" "ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP and MPQUIC-E bits: the functionalities supported"])]

/-- In either case the 5GSM capability gives in the ATSSS-ST bits, and in the ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP and MPQUIC-E bits, the functionalities that the UE supports. -/
abbrev atsssBitsForMa : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase atsssBitsForMaCases
  demands x := x.done = true
  respected := { facts := [(asksMaUpgrade, true), (buildsEstablishment, false)], deed := modRequestHas "5GSM capability" "ATSSS-ST bits: the ATSSS-LL and MPTCP functionalities supported", done := true }
  broken := { facts := [(asksMaUpgrade, true), (buildsEstablishment, false)], deed := modRequestHas "5GSM capability" "ATSSS-ST bits: the ATSSS-LL and MPTCP functionalities supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atsssBitsForMa.watch : Watch atsssBitsForMa where read := fun es => onlyAbout (atsssBitsForMaCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def apmqfBitCases : List StepCase :=
  [([measuresPerFlow], [buildsEstablishment], [modRequestHas "5GSM capability" "APMQF bit: access performance measurements per QoS flow supported"])]

/-- A UE whose performance measurement function can measure over the QoS flow of a non-default QoS rule sets the APMQF bit. -/
abbrev apmqfBit : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase apmqfBitCases
  demands x := x.done = true
  respected := { facts := [(measuresPerFlow, true), (buildsEstablishment, false)], deed := modRequestHas "5GSM capability" "APMQF bit: access performance measurements per QoS flow supported", done := true }
  broken := { facts := [(measuresPerFlow, true), (buildsEstablishment, false)], deed := modRequestHas "5GSM capability" "APMQF bit: access performance measurements per QoS flow supported", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def apmqfBit.watch : Watch apmqfBit where read := fun es => onlyAbout (apmqfBitCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def deviceInfoInModificationCases : List StepCase :=
  [([modifiesForDeviceQos], [buildsEstablishment], [modRequestHas "Non-3GPP device information" ""]),
   ([suspendsDeviceQos], [buildsEstablishment], [modRequestHas "Non-3GPP device information" "entries of the device identifiers without connection information field"])]

/-- For QoS differentiation of traffic of non-3GPP devices behind it the UE gives the Non-3GPP device information IE; to suspend it for some device identifiers, their entries without connection information. -/
abbrev deviceInfoInModification : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deviceInfoInModificationCases
  demands x := x.done = true
  respected := { facts := [(modifiesForDeviceQos, true), (buildsEstablishment, false)], deed := modRequestHas "Non-3GPP device information" "", done := true }
  broken := { facts := [(modifiesForDeviceQos, true), (buildsEstablishment, false)], deed := modRequestHas "Non-3GPP device information" "", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceInfoInModification.watch : Watch deviceInfoInModification where read := fun es => onlyAbout (deviceInfoInModificationCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def deviceInfoAloneCases : List StepCase :=
  [([modifiesForDeviceQos], [buildsEstablishment], [smDeed "parameters other than the Non-3GPP device information IE in the request"])]

/-- It should put nothing else in that request. -/
abbrev deviceInfoAlone : Rule (Step buildsSmRequest) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .should
  actors := ["UE"]
  applies x := x.inCase deviceInfoAloneCases
  demands x := x.done = false
  respected := { facts := [(modifiesForDeviceQos, true), (buildsEstablishment, false)], deed := smDeed "parameters other than the Non-3GPP device information IE in the request", done := false }
  broken := { facts := [(modifiesForDeviceQos, true), (buildsEstablishment, false)], deed := smDeed "parameters other than the Non-3GPP device information IE in the request", done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deviceInfoAlone.watch : Watch deviceInfoAlone where read := fun es => onlyAbout (deviceInfoAloneCases.flatMap (·.2.2)) (ueSteps buildsSmRequest .whole es)

def readsSteeringBitsCases : List StepCase :=
  [([smMessageIs modificationRequestName, forMaModification, newSteeringBits], [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [readsSteeringFrom "ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP and MPQUIC-E bits"]),
   ([smMessageIs modificationRequestName, forMaModification], [newSteeringBits, sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [readsSteeringFrom "ATSSS-ST bits"])]

/-- For an MA PDU session modification the SMF reads the steering support from the newer bits if any is set, else from the ATSSS-ST bits. -/
abbrev readsSteeringBits : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase readsSteeringBitsCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRequestName, true), (forMaModification, true), (newSteeringBits, true), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := readsSteeringFrom "ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP and MPQUIC-E bits", done := true }
  broken := { facts := [(smMessageIs modificationRequestName, true), (forMaModification, true), (newSteeringBits, true), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := readsSteeringFrom "ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP and MPQUIC-E bits", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def readsSteeringBits.watch : Watch readsSteeringBits where read := fun es => onlyAbout (readsSteeringBitsCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

def ensuresSteeringCapabilityCases : List StepCase :=
  [([smMessageIs modificationRequestName, forMaModification, requestIndicates "other steering functionalities with ATSSS-LL in active-standby mode only", dnnAllows "the steering functionalities indicated and ATSSS-LL in any of its modes"], [dnnAllows "RTT measurement without PMF", sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [ensuresCapability "DL: those indicated but MPQUIC-E, and ATSSS-LL in active-standby, load balancing or priority based mode; UL: those indicated but MPQUIC-E, and ATSSS-LL in active-standby mode"]),
   ([smMessageIs modificationRequestName, forMaModification, requestIndicates "other steering functionalities with ATSSS-LL in active-standby mode only", dnnAllows "the steering functionalities indicated and ATSSS-LL in any of its modes", dnnAllows "RTT measurement without PMF"], [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [ensuresCapability "DL: those indicated but MPQUIC-E, and ATSSS-LL in any of its modes; UL: those indicated but MPQUIC-E, and ATSSS-LL in active-standby mode"]),
   ([smMessageIs modificationRequestName, forMaModification, requestIndicates "other steering functionalities with ATSSS-LL in active-standby mode only", dnnAllows "the steering functionalities indicated and ATSSS-LL in active-standby mode only"], [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [ensuresCapability "DL and UL: those indicated but MPQUIC-E, and ATSSS-LL in active-standby mode"]),
   ([smMessageIs modificationRequestName, forMaModification, requestIndicates "ATSSS-LL in any of its modes", dnnAllows "ATSSS-LL in any of its modes"], [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [ensuresCapability "DL and UL: ATSSS-LL in any of its modes"]),
   ([smMessageIs modificationRequestName, forMaModification, requestIndicates "other steering functionalities with ATSSS-LL in any of its modes", dnnAllows "ATSSS-LL in any of its modes"], [dnnAllows "the steering functionalities indicated", sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [ensuresCapability "DL and UL: ATSSS-LL in any of its modes"]),
   ([smMessageIs modificationRequestName, forMaModification, requestIndicates "other steering functionalities with at least ATSSS-LL in active-standby mode", dnnAllows "at least ATSSS-LL in active-standby mode"], [dnnAllows "the steering functionalities indicated", sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [ensuresCapability "DL and UL: ATSSS-LL in active-standby mode"]),
   ([smMessageIs modificationRequestName, forMaModification, requestIndicates "MPQUIC-IP only, in any steering mode", dnnAllows "MPQUIC-IP in any steering mode"], [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [ensuresCapability "DL and UL: MPQUIC-IP in any steering mode"])]

/-- What the modified MA PDU session can do follows what the request supports and what the DNN configuration allows, as items a), b), h), i) and j) list; MPQUIC-E is never taken from a), and the uplink keeps ATSSS-LL to active-standby mode there. -/
abbrev ensuresSteeringCapability : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.4.2.2"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase ensuresSteeringCapabilityCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRequestName, true), (forMaModification, true), (requestIndicates "other steering functionalities with ATSSS-LL in active-standby mode only", true), (dnnAllows "the steering functionalities indicated and ATSSS-LL in any of its modes", true), (dnnAllows "RTT measurement without PMF", false), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := ensuresCapability "DL: those indicated but MPQUIC-E, and ATSSS-LL in active-standby, load balancing or priority based mode; UL: those indicated but MPQUIC-E, and ATSSS-LL in active-standby mode", done := true }
  broken := { facts := [(smMessageIs modificationRequestName, true), (forMaModification, true), (requestIndicates "other steering functionalities with ATSSS-LL in active-standby mode only", true), (dnnAllows "the steering functionalities indicated and ATSSS-LL in any of its modes", true), (dnnAllows "RTT measurement without PMF", false), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := ensuresCapability "DL: those indicated but MPQUIC-E, and ATSSS-LL in active-standby, load balancing or priority based mode; UL: those indicated but MPQUIC-E, and ATSSS-LL in active-standby mode", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def ensuresSteeringCapability.watch : Watch ensuresSteeringCapability where read := fun es => onlyAbout (ensuresSteeringCapabilityCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

def handlesPortContainerCases : List StepCase :=
  [([smMessageIs modificationRequestName, withIe "Port management information container"], [sessionState stateInactive, smMessageIs authCompleteName, smMessageIs commandRejectName, smMessageIs establishmentRequestName, smMessageIs modificationCompleteName, smMessageIs releaseCompleteName, smMessageIs releaseRequestName, smMessageIs remoteReportName, smMessageIs slaCompleteName], [smDeed "port management information container handled as 23.501 and 23.502 say"])]

/-- A port management information container in the request is handled as 23.501 and 23.502 say. -/
abbrev handlesPortContainer : Rule (Step getsUeSm) where
  sources := [⟨"24.501", "6.4.2.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase handlesPortContainerCases
  demands x := x.done = true
  respected := { facts := [(smMessageIs modificationRequestName, true), (withIe "Port management information container", true), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := smDeed "port management information container handled as 23.501 and 23.502 say", done := true }
  broken := { facts := [(smMessageIs modificationRequestName, true), (withIe "Port management information container", true), (sessionState stateInactive, false), (smMessageIs authCompleteName, false), (smMessageIs commandRejectName, false), (smMessageIs establishmentRequestName, false), (smMessageIs modificationCompleteName, false), (smMessageIs releaseCompleteName, false), (smMessageIs releaseRequestName, false), (smMessageIs remoteReportName, false), (smMessageIs slaCompleteName, false)], deed := smDeed "port management information container handled as 23.501 and 23.502 say", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def handlesPortContainer.watch : Watch handlesPortContainer where read := fun es => onlyAbout (handlesPortContainerCases.flatMap (·.2.2)) (networkSteps getsUeSm .whole es)

end FiveG.Nas
