import FiveG.Nas.Reading

/-! What the network does with the service request (24.501 5.6.1.2.1, 5.6.1.3, 5.6.1.4). -/
namespace FiveG.Nas

/-- If SERVICE REQUEST includes a NAS message container IE, the AMF processes the SERVICE REQUEST obtained from it, as 4.4.6 describes. -/
abbrev processesContainer : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot asksControlPlane ∧ x.is (serviceCarries 0x71) ∧ x.concerns [performs containerProcessing]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, false), (serviceCarries 0x71, true)], deed := performs containerProcessing, done := true }
  broken := { facts := [(asksControlPlane, false), (serviceCarries 0x71, true)], deed := performs containerProcessing, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def processesContainer.watch : Watch processesContainer where read := fun es => onlyAbout [performs containerProcessing] (networkSteps getsServiceRequest .whole es)

/-- Upon receipt of SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST, the AMF may initiate the common procedures. -/
abbrev mayStartCommon : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.3"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.concerns [performs commonInitiation]
  demands x := x.done = true
  respected := { facts := [], deed := performs commonInitiation, done := true }
  broken := { facts := [], deed := performs commonInitiation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStartCommon.watch : Watch mayStartCommon where read := fun es => onlyAbout [performs commonInitiation] (networkSteps getsServiceRequest .whole es)

/-- For case h, the AMF does not check for CAG restrictions. -/
abbrev noCagCheckForFallback : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is forFallback ∧ x.concerns [performs cagCheck]
  demands x := x.done = false
  respected := { facts := [(forFallback, true)], deed := performs cagCheck, done := false }
  broken := { facts := [(forFallback, true)], deed := performs cagCheck, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCagCheckForFallback.watch : Watch noCagCheckForFallback where read := fun es => onlyAbout [performs cagCheck] (networkSteps getsServiceRequest .whole es)

/-- If the request is for emergency services fallback, the AMF triggers the emergency services fallback procedure of 23.502 4.13.4.2. -/
abbrev triggersFallback : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is forFallback ∧ ¬ x.is cannotAccept ∧ x.concerns [performs emergencyFallback]
  demands x := x.done = true
  respected := { facts := [(forFallback, true)], deed := performs emergencyFallback, done := true }
  broken := { facts := [(forFallback, true)], deed := performs emergencyFallback, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def triggersFallback.watch : Watch triggersFallback where read := fun es => onlyAbout [performs emergencyFallback] (networkSteps getsServiceRequest .whole es)

/-- For cases a, b and e, or a, b and d of CONTROL PLANE SERVICE REQUEST, if the AMF has a service area list, LADN information or S-NSSAI location validity information that is applicable where the UE is and was not yet provided to it, the AMF initiates the generic UE configuration update procedure with it before sending SERVICE ACCEPT. -/
abbrev providesFirst : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.isFor [caseA, caseB] ∨ x.is (serviceFor caseE) ∧ x.isNot asksControlPlane ∨ x.is (serviceFor caseD) ∧ x.is asksControlPlane) ∧ ¬ x.is cannotAccept ∧ ∃ i ∈ [serviceAreaList, ladnInformation, locationValidity], x.is (toBeProvided i) ∧ x.deed = updatesConfiguration i
  demands x := x.done = true
  respected := { facts := [(serviceFor caseA, true), (toBeProvided ladnInformation, true)], deed := updatesConfiguration ladnInformation, done := true }
  broken := { facts := [(serviceFor caseA, true), (toBeProvided ladnInformation, true)], deed := updatesConfiguration ladnInformation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def providesFirst.watch : Watch providesFirst where read := fun es => onlyAbout ([serviceAreaList, ladnInformation, locationValidity].map updatesConfiguration) (networkSteps getsServiceRequest .whole es)

/-- If the MUSIM UE does not include the Paging restriction IE in the request, the AMF deletes any stored paging restriction for the UE and stops restricting paging. -/
abbrev forgetsPagingRestriction : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is musimUe ∧ x.isNot (serviceCarries 0x28) ∧ x.concerns [deletes pagingRestriction, performs restrictionStop]
  demands x := x.done = true
  respected := { facts := [(musimUe, true), (serviceCarries 0x28, false)], deed := deletes pagingRestriction, done := true }
  broken := { facts := [(musimUe, true), (serviceCarries 0x28, false)], deed := deletes pagingRestriction, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forgetsPagingRestriction.watch : Watch forgetsPagingRestriction where read := fun es => onlyAbout [deletes pagingRestriction, performs restrictionStop] (networkSteps getsServiceRequest .whole es)

/-- For cases o and p with the Paging restriction IE, if the AMF accepts the paging restriction, it stores the paging restriction of the UE and enforces it in the paging procedure. -/
abbrev storesPagingRestriction : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (∃ n ∈ [1, 2], x.is (requestTypeIs n)) ∧ x.is (serviceCarries 0x28) ∧ x.is restrictionAccepted ∧ x.concerns [stores pagingRestriction, performs restrictionEnforcement]
  demands x := x.done = true
  respected := { facts := [(requestTypeIs 1, true), (serviceCarries 0x28, true), (restrictionAccepted, true)], deed := stores pagingRestriction, done := true }
  broken := { facts := [(requestTypeIs 1, true), (serviceCarries 0x28, true), (restrictionAccepted, true)], deed := stores pagingRestriction, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesPagingRestriction.watch : Watch storesPagingRestriction where read := fun es => onlyAbout [stores pagingRestriction, performs restrictionEnforcement] (networkSteps getsServiceRequest .whole es)

/-- If the AMF rejects the paging restriction, it discards the received paging restriction, deletes any stored one for the UE and stops restricting paging. -/
abbrev refusesPagingRestriction : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (∃ n ∈ [1, 2], x.is (requestTypeIs n)) ∧ x.is (serviceCarries 0x28) ∧ x.isNot restrictionAccepted ∧ x.concerns [performs restrictionDiscard, deletes pagingRestriction, performs restrictionStop]
  demands x := x.done = true
  respected := { facts := [(requestTypeIs 1, true), (serviceCarries 0x28, true), (restrictionAccepted, false)], deed := performs restrictionDiscard, done := true }
  broken := { facts := [(requestTypeIs 1, true), (serviceCarries 0x28, true), (restrictionAccepted, false)], deed := performs restrictionDiscard, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def refusesPagingRestriction.watch : Watch refusesPagingRestriction where read := fun es => onlyAbout [performs restrictionDiscard, deletes pagingRestriction, performs restrictionStop] (networkSteps getsServiceRequest .whole es)

/-- The AMF then includes the 5GS additional request result IE in SERVICE ACCEPT, with the Paging restriction decision "paging restriction is accepted" (1). -/
abbrev decidesAccepted : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩, ⟨"24.501", "8.2.17.7"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ (∃ n ∈ [1, 2], x.is (requestTypeIs n)) ∧ x.is (serviceCarries 0x28) ∧ x.is restrictionAccepted ∧ x.concerns [includes 0x34, decidesRestriction 1]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, false), (requestTypeIs 1, true), (serviceCarries 0x28, true), (restrictionAccepted, true)], deed := includes 0x34, done := true }
  broken := { facts := [(serviceRefused, false), (requestTypeIs 1, true), (serviceCarries 0x28, true), (restrictionAccepted, true)], deed := includes 0x34, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decidesAccepted.watch : Watch decidesAccepted where read := fun es => onlyAbout [includes 0x34, decidesRestriction 1] (networkSteps answersService .whole es)

/-- When it rejects the paging restriction, the AMF includes the 5GS additional request result IE in SERVICE ACCEPT, with the Paging restriction decision "paging restriction is rejected" (2). -/
abbrev decidesRejected : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩, ⟨"24.501", "8.2.17.7"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ (∃ n ∈ [1, 2], x.is (requestTypeIs n)) ∧ x.is (serviceCarries 0x28) ∧ x.isNot restrictionAccepted ∧ x.concerns [includes 0x34, decidesRestriction 2]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, false), (requestTypeIs 1, true), (serviceCarries 0x28, true), (restrictionAccepted, false)], deed := includes 0x34, done := true }
  broken := { facts := [(serviceRefused, false), (requestTypeIs 1, true), (serviceCarries 0x28, true), (restrictionAccepted, false)], deed := includes 0x34, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def decidesRejected.watch : Watch decidesRejected where read := fun es => onlyAbout [includes 0x34, decidesRestriction 2] (networkSteps answersService .whole es)

/-- The AMF initiates the release of the N1 NAS signalling connection after the completion of the procedure: for case m when the Request type is "NAS signalling connection release"; for case o when the UE requests restriction of paging by including the Paging restriction IE. -/
abbrev releasesAfterService : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ x.is (requestTypeIs 1) ∧ ¬ x.is (serviceFor caseP) ∧ (x.is (serviceFor caseM) ∨ x.is (serviceFor caseO) ∧ x.is (serviceCarries 0x28)) ∧ x.concerns [performs connectionRelease]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, false), (requestTypeIs 1, true), (serviceFor caseM, true)], deed := performs connectionRelease, done := true }
  broken := { facts := [(serviceRefused, false), (requestTypeIs 1, true), (serviceFor caseM, true)], deed := performs connectionRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesAfterService.watch : Watch releasesAfterService where read := fun es => onlyAbout [performs connectionRelease] (networkSteps answersService .whole es)

/-- For case p with the Paging restriction IE, the AMF does not initiate this release at the completion of the service request procedure: the generic UE configuration update procedure that it triggers comes first. -/
abbrev waitsForConfiguration : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ x.is (serviceFor caseP) ∧ x.is (serviceCarries 0x28) ∧ x.concerns [performs connectionRelease]
  demands x := x.done = false
  respected := { facts := [(serviceRefused, false), (serviceFor caseP, true), (serviceCarries 0x28, true)], deed := performs connectionRelease, done := false }
  broken := { facts := [(serviceRefused, false), (serviceFor caseP, true), (serviceCarries 0x28, true)], deed := performs connectionRelease, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def waitsForConfiguration.watch : Watch waitsForConfiguration where read := fun es => onlyAbout [performs connectionRelease] (networkSteps answersService .whole es)

/-- For case p, when the accepted request asked for restriction of paging with the Paging restriction IE, the AMF initiates the release after the completion of the generic UE configuration update procedure triggered after the completion of the service request procedure. -/
abbrev releasesAfterConfiguration : Rule (Step (gets configurationCompleteName)) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (serviceFor caseP) ∧ x.is acceptedWithRestriction ∧ x.concerns [performs connectionRelease]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseP, true), (acceptedWithRestriction, true)], deed := performs connectionRelease, done := true }
  broken := { facts := [(serviceFor caseP, true), (acceptedWithRestriction, true)], deed := performs connectionRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesAfterConfiguration.watch : Watch releasesAfterConfiguration where read := fun es => onlyAbout [performs connectionRelease] (networkSteps (gets configurationCompleteName) .whole es)

/-- After the common procedures, if any, the AMF sends SERVICE ACCEPT upon CONTROL PLANE SERVICE REQUEST: for case a with "mobile terminating request"; for cases c, d and m with "mobile originating request", except for case d when the DDX field indicates that no further uplink and no further downlink data is expected; for cases o and p when the UE requests restriction of paging. -/
abbrev acceptsControlPlane : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is asksControlPlane ∧ x.isNot cannotAccept ∧ (¬ x.is (serviceFor caseD) ∨ ¬ x.is (ddxIs 1)) ∧ (x.is (serviceFor caseA) ∧ x.is (controlPlaneTypeIs 1) ∨ x.isFor [caseC, caseM] ∧ x.is (controlPlaneTypeIs 0) ∨ x.is (serviceFor caseD) ∧ x.is (controlPlaneTypeIs 0) ∧ x.isNot (ddxIs 1) ∨ x.isFor [caseO, caseP] ∧ (∃ n ∈ [1, 2], x.is (requestTypeIs n)) ∧ x.is (serviceCarries 0x28)) ∧ x.concerns [comesToSend serviceAcceptName]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, true), (cannotAccept, false), (serviceFor caseA, true), (controlPlaneTypeIs 1, true)], deed := comesToSend serviceAcceptName, done := true }
  broken := { facts := [(asksControlPlane, true), (cannotAccept, false), (serviceFor caseA, true), (controlPlaneTypeIs 1, true)], deed := comesToSend serviceAcceptName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptsControlPlane.watch : Watch acceptsControlPlane where read := fun es => onlyAbout [comesToSend serviceAcceptName] (networkSteps getsServiceRequest .whole es)

/-- For case d, when the DDX field indicates "No further uplink and no further downlink data transmission subsequent to the uplink data transmission is expected", the AMF does not send SERVICE ACCEPT, except to give a T3448 value or to indicate that the PDU session of the data is inactive. -/
abbrev noAcceptAfterLastData : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is asksControlPlane ∧ x.is (serviceFor caseD) ∧ x.is (ddxIs 1) ∧ x.isNot dataCongestion ∧ x.isNot dataForInactiveSession ∧ x.concerns [comesToSend serviceAcceptName]
  demands x := x.done = false
  respected := { facts := [(asksControlPlane, true), (serviceFor caseD, true), (ddxIs 1, true), (dataCongestion, false), (dataForInactiveSession, false)], deed := comesToSend serviceAcceptName, done := false }
  broken := { facts := [(asksControlPlane, true), (serviceFor caseD, true), (ddxIs 1, true), (dataCongestion, false), (dataForInactiveSession, false)], deed := comesToSend serviceAcceptName, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAcceptAfterLastData.watch : Watch noAcceptAfterLastData where read := fun es => onlyAbout [comesToSend serviceAcceptName] (networkSteps getsServiceRequest .whole es)

/-- Upon CONTROL PLANE SERVICE REQUEST with uplink data and a DDX field that indicates no further uplink and no further downlink data, if the AMF decides to forward the uplink data and to activate the congestion control for transport of user data via the control plane, it sends SERVICE ACCEPT. -/
abbrev acceptsUnderDataCongestion : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is asksControlPlane ∧ (∃ n ∈ [0, 1, 2], x.is (dataTypeIs n)) ∧ x.is (ddxIs 1) ∧ x.is forwardsData ∧ x.is dataCongestion ∧ x.concerns [comesToSend serviceAcceptName]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, true), (dataTypeIs 0, true), (ddxIs 1, true), (forwardsData, true), (dataCongestion, true)], deed := comesToSend serviceAcceptName, done := true }
  broken := { facts := [(asksControlPlane, true), (dataTypeIs 0, true), (ddxIs 1, true), (forwardsData, true), (dataCongestion, true)], deed := comesToSend serviceAcceptName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptsUnderDataCongestion.watch : Watch acceptsUnderDataCongestion where read := fun es => onlyAbout [comesToSend serviceAcceptName] (networkSteps getsServiceRequest .whole es)

/-- This SERVICE ACCEPT includes the T3448 value IE. -/
abbrev givesT3448InAccept : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ x.is asksControlPlane ∧ (∃ n ∈ [0, 1, 2], x.is (dataTypeIs n)) ∧ x.is (ddxIs 1) ∧ x.is forwardsData ∧ x.is dataCongestion ∧ x.concerns [includes 0x6b]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, false), (asksControlPlane, true), (dataTypeIs 0, true), (ddxIs 1, true), (forwardsData, true), (dataCongestion, true)], deed := includes 0x6b, done := true }
  broken := { facts := [(serviceRefused, false), (asksControlPlane, true), (dataTypeIs 0, true), (ddxIs 1, true), (forwardsData, true), (dataCongestion, true)], deed := includes 0x6b, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesT3448InAccept.watch : Watch givesT3448InAccept where read := fun es => onlyAbout [includes 0x6b] (networkSteps answersService .whole es)

/-- The network may include the T3448 value IE in SERVICE ACCEPT or SERVICE REJECT if the congestion control for transport of user data via the control plane is active and the UE supports the control plane CIoT 5GS optimizations. -/
abbrev mayGiveT3448 : Rule (Step answersService) where
  sources := [⟨"24.501", "8.2.17.6"⟩, ⟨"24.501", "8.2.18.5"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is dataCongestion ∧ x.is supportsControlPlane ∧ x.concerns [includes 0x6b]
  demands x := x.done = true
  respected := { facts := [(dataCongestion, true), (supportsControlPlane, true)], deed := includes 0x6b, done := true }
  broken := { facts := [(dataCongestion, true), (supportsControlPlane, true)], deed := includes 0x6b, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveT3448.watch : Watch mayGiveT3448 where read := fun es => onlyAbout [includes 0x6b] (networkSteps answersService .whole es)

/-- It does not include this IE otherwise. The congestion control that a rejection activates counts as active. -/
abbrev onlyGiveT3448 : Rule (Step answersService) where
  sources := [⟨"24.501", "8.2.17.6"⟩, ⟨"24.501", "8.2.18.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := ¬ x.is (rejectedBecause controlPlaneCongestion) ∧ (x.isNot dataCongestion ∨ x.isNot supportsControlPlane ∧ ¬ x.is asksControlPlane) ∧ x.concerns [includes 0x6b]
  demands x := x.done = false
  respected := { facts := [(dataCongestion, false)], deed := includes 0x6b, done := false }
  broken := { facts := [(dataCongestion, false)], deed := includes 0x6b, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def onlyGiveT3448.watch : Watch onlyGiveT3448 where read := fun es => onlyAbout [includes 0x6b] (networkSteps answersService .whole es)

/-- If the AMF decides to deactivate the congestion control for transport of user data via the control plane, it deletes the stored control plane data back-off time for the UE. -/
abbrev endsControlPlaneBackOff : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is asksControlPlane ∧ x.is endsDataCongestion ∧ x.concerns [deletes controlPlaneBackOff]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, true), (endsDataCongestion, true)], deed := deletes controlPlaneBackOff, done := true }
  broken := { facts := [(asksControlPlane, true), (endsDataCongestion, true)], deed := deletes controlPlaneBackOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def endsControlPlaneBackOff.watch : Watch endsControlPlaneBackOff where read := fun es => onlyAbout [deletes controlPlaneBackOff] (networkSteps getsServiceRequest .whole es)

/-- It then does not include the T3448 value IE in SERVICE ACCEPT. -/
abbrev noT3448AfterCongestion : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ x.is asksControlPlane ∧ x.is endsDataCongestion ∧ ¬ x.is dataCongestion ∧ x.concerns [includes 0x6b]
  demands x := x.done = false
  respected := { facts := [(serviceRefused, false), (asksControlPlane, true), (endsDataCongestion, true)], deed := includes 0x6b, done := false }
  broken := { facts := [(serviceRefused, false), (asksControlPlane, true), (endsDataCongestion, true)], deed := includes 0x6b, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noT3448AfterCongestion.watch : Watch noT3448AfterCongestion where read := fun es => onlyAbout [includes 0x6b] (networkSteps answersService .whole es)

/-- For cases a, c and d, the AMF deciphers the value part of the CIoT small data container IE if it is included, otherwise that of the NAS message container IE. -/
abbrev deciphersRequest : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is asksControlPlane ∧ x.isFor [caseA, caseC, caseD] ∧ (x.is (serviceCarries 0x6f) ∧ x.deed = deciphers smallContainer ∨ x.isNot (serviceCarries 0x6f) ∧ x.is (serviceCarries 0x71) ∧ x.deed = deciphers nasContainer)
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, true), (serviceFor caseD, true), (serviceCarries 0x6f, false), (serviceCarries 0x71, true)], deed := deciphers nasContainer, done := true }
  broken := { facts := [(asksControlPlane, true), (serviceFor caseD, true), (serviceCarries 0x6f, false), (serviceCarries 0x71, true)], deed := deciphers nasContainer, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deciphersRequest.watch : Watch deciphersRequest where read := fun es => onlyAbout [deciphers smallContainer, deciphers nasContainer] (networkSteps getsServiceRequest .whole es)

/-- For cases a, c and d, the AMF forwards the uplink data, if it can: CIoT user data to the SMF of the UE; SMS to the SMSF of the UE; a location services message in the CIoT small data container IE to the LMF of the routing information or, with a length of additional information of zero, to the location services application; one in the Payload container IE to the LMF of the routing information of the Additional information IE. -/
abbrev forwardsUplinkData : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is asksControlPlane ∧ x.isFor [caseA, caseC, caseD] ∧ x.is forwardsData ∧ (x.is (dataTypeIs 0) ∧ x.deed = forwardsTo smf ∨ x.is (dataTypeIs 1) ∧ x.deed = forwardsTo smsf ∨ x.is (dataTypeIs 2) ∧ x.is carriesRouting ∧ x.deed = forwardsTo lmf ∨ x.is (dataTypeIs 2) ∧ x.isNot carriesRouting ∧ x.is (serviceCarries 0x6f) ∧ x.deed = forwardsTo locationApplication)
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, true), (serviceFor caseD, true), (forwardsData, true), (dataTypeIs 1, true)], deed := forwardsTo smsf, done := true }
  broken := { facts := [(asksControlPlane, true), (serviceFor caseD, true), (forwardsData, true), (dataTypeIs 1, true)], deed := forwardsTo smsf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardsUplinkData.watch : Watch forwardsUplinkData where read := fun es => onlyAbout ([smf, smsf, lmf, locationApplication].map forwardsTo) (networkSteps getsServiceRequest .whole es)

/-- If the DDX field indicates that no further uplink and no further downlink data transmission is expected and there is no downlink signalling or downlink data for the UE, the AMF initiates the release of the N1 NAS signalling connection. -/
abbrev releasesAfterLastData : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is asksControlPlane ∧ x.is (ddxIs 1) ∧ x.isNot downlinkPending ∧ x.concerns [performs connectionRelease]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, true), (ddxIs 1, true), (downlinkPending, false)], deed := performs connectionRelease, done := true }
  broken := { facts := [(asksControlPlane, true), (ddxIs 1, true), (downlinkPending, false)], deed := performs connectionRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesAfterLastData.watch : Watch releasesAfterLastData where read := fun es => onlyAbout [performs connectionRelease] (networkSteps getsServiceRequest .whole es)

/-- If the DDX field indicates that only a single downlink data transmission is expected, the AMF initiates this release upon delivery of the next downlink data to the UE, if there is no additional downlink signalling or downlink data for it. -/
abbrev releasesAfterDownlink : Rule (Step downlinkDelivered) where
  sources := [⟨"24.501", "5.6.1.4.2"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is (ddxAvailable 2) ∧ x.isNot downlinkPending ∧ x.concerns [performs connectionRelease]
  demands x := x.done = true
  respected := { facts := [(ddxAvailable 2, true), (downlinkPending, false)], deed := performs connectionRelease, done := true }
  broken := { facts := [(ddxAvailable 2, true), (downlinkPending, false)], deed := performs connectionRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesAfterDownlink.watch : Watch releasesAfterDownlink where read := fun es => onlyAbout [performs connectionRelease] (networkSteps downlinkDelivered .whole es)

end FiveG.Nas
