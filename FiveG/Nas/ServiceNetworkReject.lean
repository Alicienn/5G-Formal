import FiveG.Nas.Reading

/-! The service request that the network rejects (24.501 5.6.1.5, 8.2.18) and the abnormal cases in the network (24.501 5.6.1.8). -/
namespace FiveG.Nas

/-- The network returns SERVICE REJECT if the service request cannot be accepted, if it determines to apply the access technology utilization control to a UE that supports it and has a secure exchange of NAS messages, or if the AMF decides not to forward the uplink data of CONTROL PLANE SERVICE REQUEST and to activate the congestion control for transport of user data via the control plane. -/
abbrev networkRejects : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.is cannotAccept ∨ x.is (rejectedBecause utilizationUpdate) ∧ x.is supportsUtilizationControl ∧ x.is secureExchange ∨ x.is asksControlPlane ∧ x.is (rejectedBecause controlPlaneCongestion)) ∧ x.concerns [comesToSend serviceRejectName]
  demands x := x.done = true
  respected := { facts := [(cannotAccept, true)], deed := comesToSend serviceRejectName, done := true }
  broken := { facts := [(cannotAccept, true)], deed := comesToSend serviceRejectName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkRejects.watch : Watch networkRejects where read := fun es => onlyAbout [comesToSend serviceRejectName] (networkSteps getsServiceRequest .whole es)

/-- The 5GMM cause of SERVICE REJECT is #22 for general NAS level mobility management congestion control, operator determined barring in NB-N1 mode, service gap control, these three for a service request for mobile originated services, and for congestion control for transport of user data via the control plane; #28 for service area restrictions; #31 for core network redirection for CIoT optimizations; #78 for a location where the network is not allowed to operate, via a satellite NG-RAN cell or, if the UE has indicated NonSATLSP supported, via a cell where the PLMN supports selected features of the satellite access; #15 for the access technology utilization control, for a UE that supports it and with a secure exchange of NAS messages; #76 for CAG restrictions, for a UE supporting CAG; and, when a disaster condition is no longer applicable, for a UE supporting MINT, #11 if the PLMN is a forbidden PLMN of the UE. Left out: a request with a protocol error. -/
abbrev rejectionCause : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ ¬ x.is malformed ∧ ((∃ p ∈ [(generalCongestion, 22), (operatorBarring, 22), (serviceGap, 22), (controlPlaneCongestion, 22), (areaRestriction, 28), (epcRedirection, 31), (locationNotAllowed, 78)], x.deed = givesCause p.2 ∧ x.is (rejectedBecause p.1) ∧ (p.1 ∉ [generalCongestion, operatorBarring, serviceGap] ∨ x.is forOriginated) ∧ (p.2 ≠ 78 ∨ x.is satelliteAccess ∨ x.is satelliteFeatures ∧ x.is nonSatLspSupported)) ∨ x.deed = givesCause 15 ∧ x.is (rejectedBecause utilizationUpdate) ∧ x.is supportsUtilizationControl ∧ x.is secureExchange ∨ x.deed = givesCause 76 ∧ x.is (rejectedBecause cagRestrictions) ∧ x.is supportsCag ∨ x.deed = givesCause 11 ∧ x.is (rejectedBecause disasterOver) ∧ x.is supportsMint ∧ x.is forbiddenPlmn)
  demands x := x.done = true
  respected := { facts := [(serviceRefused, true), (rejectedBecause epcRedirection, true)], deed := givesCause 31, done := true }
  broken := { facts := [(serviceRefused, true), (rejectedBecause epcRedirection, true)], deed := givesCause 31, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectionCause.watch : Watch rejectionCause where read := fun es => onlyAbout ([22, 28, 31, 78, 15, 76, 11].map givesCause) (networkSteps answersService .whole es)

/-- When a disaster condition is no longer applicable in the current location of a UE supporting MINT, and the PLMN is not a forbidden PLMN of the UE, the 5GMM cause is #13. -/
abbrev disasterCause : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ ¬ x.is malformed ∧ x.is (rejectedBecause disasterOver) ∧ x.is supportsMint ∧ x.isNot forbiddenPlmn ∧ x.concerns [givesCause 13]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, true), (rejectedBecause disasterOver, true), (supportsMint, true), (forbiddenPlmn, false)], deed := givesCause 13, done := true }
  broken := { facts := [(serviceRefused, true), (rejectedBecause disasterOver, true), (supportsMint, true), (forbiddenPlmn, false)], deed := givesCause 13, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def disasterCause.watch : Watch disasterCause where read := fun es => onlyAbout [givesCause 13] (networkSteps answersService .whole es)

/-- For a service request for mobile originated services rejected because of general NAS level mobility management congestion control or operator determined barring, the network assigns a value for the back-off timer T3346. -/
abbrev assignsT3346 : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ x.is forOriginated ∧ (x.is (rejectedBecause generalCongestion) ∨ x.is (rejectedBecause operatorBarring)) ∧ x.concerns [includes 0x5f]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, true), (forOriginated, true), (rejectedBecause generalCongestion, true)], deed := includes 0x5f, done := true }
  broken := { facts := [(serviceRefused, true), (forOriginated, true), (rejectedBecause generalCongestion, true)], deed := includes 0x5f, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assignsT3346.watch : Watch assignsT3346 where read := fun es => onlyAbout [includes 0x5f] (networkSteps answersService .whole es)

/-- The AMF may include the T3346 value IE when the general NAS level mobility management congestion control is active, and, for service gap control, with the remaining time of T3447. -/
abbrev mayAssignT3346 : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "8.2.18.3"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ (x.is congestionControl ∧ (¬ x.is (rejectedBecause localizedCongestion) ∨ x.is (causeIs 22)) ∨ x.is (rejectedBecause serviceGap)) ∧ x.concerns [includes 0x5f]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, true), (rejectedBecause serviceGap, true)], deed := includes 0x5f, done := true }
  broken := { facts := [(serviceRefused, true), (rejectedBecause serviceGap, true)], deed := includes 0x5f, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAssignT3346.watch : Watch mayAssignT3346 where read := fun es => onlyAbout [includes 0x5f] (networkSteps answersService .whole es)

/-- Otherwise, SERVICE REJECT does not include the T3346 value IE. -/
abbrev noOtherT3346 : Rule (Step answersService) where
  sources := [⟨"24.501", "8.2.18.3"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ x.isNot congestionControl ∧ (∀ w ∈ [generalCongestion, operatorBarring, serviceGap], ¬ x.is (rejectedBecause w)) ∧ x.concerns [includes 0x5f]
  demands x := x.done = false
  respected := { facts := [(serviceRefused, true), (congestionControl, false)], deed := includes 0x5f, done := false }
  broken := { facts := [(serviceRefused, true), (congestionControl, false)], deed := includes 0x5f, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherT3346.watch : Watch noOtherT3346 where read := fun es => onlyAbout [includes 0x5f] (networkSteps answersService .whole es)

/-- When the AMF decides not to forward the uplink data of CONTROL PLANE SERVICE REQUEST and to activate the congestion control for transport of user data via the control plane, it assigns a value for the control plane data back-off timer T3448. -/
abbrev assignsT3448 : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ x.is (rejectedBecause controlPlaneCongestion) ∧ x.concerns [includes 0x6b]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, true), (rejectedBecause controlPlaneCongestion, true)], deed := includes 0x6b, done := true }
  broken := { facts := [(serviceRefused, true), (rejectedBecause controlPlaneCongestion, true)], deed := includes 0x6b, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def assignsT3448.watch : Watch assignsT3448 where read := fun es => onlyAbout [includes 0x6b] (networkSteps answersService .whole es)

/-- For this congestion control in the SNPN selected for localized services in SNPN, the network may set another 5GMM cause than #22. -/
abbrev localizedOtherCause : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ x.is (rejectedBecause localizedCongestion) ∧ ¬ x.is malformed ∧ (∀ w ∈ [generalCongestion, operatorBarring, serviceGap, controlPlaneCongestion], ¬ x.is (rejectedBecause w)) ∧ x.concerns [givesCause 22]
  demands x := x.done = false
  respected := { facts := [(serviceRefused, true), (rejectedBecause localizedCongestion, true)], deed := givesCause 22, done := false }
  broken := { facts := [(serviceRefused, true), (rejectedBecause localizedCongestion, true)], deed := givesCause 22, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localizedOtherCause.watch : Watch localizedOtherCause where read := fun es => onlyAbout [givesCause 22] (networkSteps answersService .whole es)

/-- With this other cause, and no other reason that asks for one, it does not assign a value for T3346. -/
abbrev localizedNoT3346 : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ x.is (rejectedBecause localizedCongestion) ∧ ¬ x.is (causeIs 22) ∧ (∀ w ∈ [generalCongestion, operatorBarring, serviceGap], ¬ x.is (rejectedBecause w)) ∧ x.concerns [includes 0x5f]
  demands x := x.done = false
  respected := { facts := [(serviceRefused, true), (rejectedBecause localizedCongestion, true)], deed := includes 0x5f, done := false }
  broken := { facts := [(serviceRefused, true), (rejectedBecause localizedCongestion, true)], deed := includes 0x5f, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def localizedNoT3346.watch : Watch localizedNoT3346 where read := fun es => onlyAbout [includes 0x5f] (networkSteps answersService .whole es)

/-- When the network rejects the service request of a UE supporting CAG due to CAG restrictions, it should include the "CAG information list" in the Extended CAG information list IE or the CAG information list IE. -/
abbrev shouldGiveCagList : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .should
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ ¬ x.is malformed ∧ x.is (rejectedBecause cagRestrictions) ∧ x.is supportsCag ∧ x.deed = givesCause 76 ∧ x.done = true
  demands x := x.is (carries 0x75) ∨ x.is (carries 0x71)
  respected := { facts := [(serviceRefused, true), (rejectedBecause cagRestrictions, true), (supportsCag, true), (carries 0x75, true)], deed := givesCause 76, done := true }
  broken := { facts := [(serviceRefused, true), (rejectedBecause cagRestrictions, true), (supportsCag, true), (carries 0x75, false), (carries 0x71, false)], deed := givesCause 76, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def shouldGiveCagList.watch : Watch shouldGiveCagList where read := fun es => onlyAbout [givesCause 76] (networkSteps answersService .whole es)

/-- If the UE does not support extended CAG information list, SERVICE REJECT does not include the Extended CAG information list IE. -/
abbrev noExtendedCagList : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "8.2.18.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ x.isNot supportsExtendedCagList ∧ x.concerns [includes 0x71]
  demands x := x.done = false
  respected := { facts := [(serviceRefused, true), (supportsExtendedCagList, false)], deed := includes 0x71, done := false }
  broken := { facts := [(serviceRefused, true), (supportsExtendedCagList, false)], deed := includes 0x71, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noExtendedCagList.watch : Watch noExtendedCagList where read := fun es => onlyAbout [includes 0x71] (networkSteps answersService .whole es)

/-- To assign a new "CAG information list" to the UE or delete it at the UE side, the CAG information list IE and, if the UE supports extended CAG information list, the Extended CAG information list IE may be included. -/
abbrev mayGiveCagListToo : Rule (Step answersService) where
  sources := [⟨"24.501", "8.2.18.6"⟩, ⟨"24.501", "8.2.18.8"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ x.is hasNewCagList ∧ (x.otherThan (includes 0x71) ∨ x.is supportsExtendedCagList) ∧ x.concerns [includes 0x75, includes 0x71]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, true), (hasNewCagList, true)], deed := includes 0x75, done := true }
  broken := { facts := [(serviceRefused, true), (hasNewCagList, true)], deed := includes 0x75, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveCagListToo.watch : Watch mayGiveCagListToo where read := fun es => onlyAbout [includes 0x75, includes 0x71] (networkSteps answersService .whole es)

/-- When the service request of a UE not supporting CAG is rejected due to CAG restrictions, the 5GMM cause is another one than #76. -/
abbrev no76ToOthers : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "5.6.1.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ x.is (rejectedBecause cagRestrictions) ∧ x.isNot supportsCag ∧ x.concerns [givesCause 76]
  demands x := x.done = false
  respected := { facts := [(serviceRefused, true), (rejectedBecause cagRestrictions, true), (supportsCag, false)], deed := givesCause 76, done := false }
  broken := { facts := [(serviceRefused, true), (rejectedBecause cagRestrictions, true), (supportsCag, false)], deed := givesCause 76, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def no76ToOthers.watch : Watch no76ToOthers where read := fun es => onlyAbout [givesCause 76] (networkSteps answersService .whole es)

/-- SERVICE REJECT may include the Disaster return wait range IE to assign a new disaster return wait range, as when a disaster condition is no longer applicable. -/
abbrev mayGiveWaitRangeToo : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "8.2.18.7"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ (x.is hasNewWaitRange ∨ x.is (rejectedBecause disasterOver) ∧ x.is supportsMint) ∧ x.concerns [includes 0x2c]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, true), (hasNewWaitRange, true)], deed := includes 0x2c, done := true }
  broken := { facts := [(serviceRefused, true), (hasNewWaitRange, true)], deed := includes 0x2c, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveWaitRangeToo.watch : Watch mayGiveWaitRangeToo where read := fun es => onlyAbout [includes 0x2c] (networkSteps answersService .whole es)

/-- The AMF may include the Lower bound timer value IE when the 5GMM cause is #78. -/
abbrev mayGiveLowerBoundToo : Rule (Step answersService) where
  sources := [⟨"24.501", "8.2.18.9"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ x.is (causeIs 78) ∧ x.concerns [includes 0x3a]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, true), (causeIs 78, true)], deed := includes 0x3a, done := true }
  broken := { facts := [(serviceRefused, true), (causeIs 78, true)], deed := includes 0x3a, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveLowerBoundToo.watch : Watch mayGiveLowerBoundToo where read := fun es => onlyAbout [includes 0x3a] (networkSteps answersService .whole es)

/-- With another 5GMM cause, SERVICE REJECT does not include the Lower bound timer value IE. -/
abbrev noOtherLowerBound : Rule (Step answersService) where
  sources := [⟨"24.501", "8.2.18.9"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ ¬ x.is (causeIs 78) ∧ x.concerns [includes 0x3a]
  demands x := x.done = false
  respected := { facts := [(serviceRefused, true)], deed := includes 0x3a, done := false }
  broken := { facts := [(serviceRefused, true)], deed := includes 0x3a, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherLowerBound.watch : Watch noOtherLowerBound where read := fun es => onlyAbout [includes 0x3a] (networkSteps answersService .whole es)

/-- When the network applies the access technology utilization control to a UE that supports it, with a secure exchange of NAS messages, SERVICE REJECT is integrity protected and includes the Access technology utilization control IE, which indicates as restricted the access technology of the NG-RAN cell on which the request was received. -/
abbrev givesUtilization : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "8.2.18.12"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is serviceRefused ∧ x.is (rejectedBecause utilizationUpdate) ∧ x.is supportsUtilizationControl ∧ x.is secureExchange ∧ (x.otherThan (restrictsNgRan false) ∨ x.isNot satelliteAccess) ∧ (x.otherThan (restrictsNgRan true) ∨ x.is satelliteAccess) ∧ x.concerns [performs integrityProtection, includes 0x63, restrictsNgRan false, restrictsNgRan true]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, true), (rejectedBecause utilizationUpdate, true), (supportsUtilizationControl, true), (secureExchange, true)], deed := performs integrityProtection, done := true }
  broken := { facts := [(serviceRefused, true), (rejectedBecause utilizationUpdate, true), (supportsUtilizationControl, true), (secureExchange, true)], deed := performs integrityProtection, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesUtilization.watch : Watch givesUtilization where read := fun es => onlyAbout [performs integrityProtection, includes 0x63, restrictsNgRan false, restrictsNgRan true] (networkSteps answersService .whole es)

/-- If the UE is in a non-allowed area or not in an allowed area, the AMF sends SERVICE REJECT with #28 when the service type is "signalling" or "data", or "high priority access" while service area restrictions are applicable to it by operator policy. -/
abbrev rejectsInArea : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is nonAllowedArea ∧ x.isNot asksControlPlane ∧ (∀ n ∈ [2, 3, 4, 6], ¬ x.is (serviceTypeIs n)) ∧ (¬ x.is (serviceTypeIs 5) ∨ x.is restrictsHighPriority) ∧ (x.is (serviceTypeIs 0) ∨ x.is (serviceTypeIs 1) ∨ x.is (serviceTypeIs 5) ∧ x.is restrictsHighPriority) ∧ x.concerns [withCause (comesToSend serviceRejectName) 28]
  demands x := x.done = true
  respected := { facts := [(nonAllowedArea, true), (asksControlPlane, false), (serviceTypeIs 0, true)], deed := withCause (comesToSend serviceRejectName) 28, done := true }
  broken := { facts := [(nonAllowedArea, true), (asksControlPlane, false), (serviceTypeIs 0, true)], deed := withCause (comesToSend serviceRejectName) 28, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsInArea.watch : Watch rejectsInArea where read := fun es => onlyAbout [withCause (comesToSend serviceRejectName) 28] (networkSteps getsServiceRequest .whole es)

/-- It continues the process of 5.6.1.4 when the service type is "mobile terminated services", "emergency services", "emergency services fallback" or "elevated signalling", or "high priority access" while service area restrictions are not applicable to it, unless the service request cannot be accepted for other reasons. -/
abbrev continuesInArea : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is nonAllowedArea ∧ x.isNot asksControlPlane ∧ (x.is (serviceTypeIs 5) ∧ x.isNot restrictsHighPriority ∨ ∃ n ∈ [2, 3, 4, 6], x.is (serviceTypeIs n)) ∧ ¬ x.is cannotAccept ∧ x.concerns [continues serviceProcedure]
  demands x := x.done = true
  respected := { facts := [(nonAllowedArea, true), (asksControlPlane, false), (serviceTypeIs 6, true)], deed := continues serviceProcedure, done := true }
  broken := { facts := [(nonAllowedArea, true), (asksControlPlane, false), (serviceTypeIs 6, true)], deed := continues serviceProcedure, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def continuesInArea.watch : Watch continuesInArea where read := fun es => onlyAbout [continues serviceProcedure] (networkSteps getsServiceRequest .whole es)

/-- With these service types, the AMF does not send SERVICE REJECT with #28. -/
abbrev no28InArea : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.5"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is nonAllowedArea ∧ x.isNot asksControlPlane ∧ (x.is (serviceTypeIs 5) ∧ x.isNot restrictsHighPriority ∨ ∃ n ∈ [2, 3, 4, 6], x.is (serviceTypeIs n)) ∧ x.concerns [withCause (comesToSend serviceRejectName) 28]
  demands x := x.done = false
  respected := { facts := [(nonAllowedArea, true), (asksControlPlane, false), (serviceTypeIs 6, true)], deed := withCause (comesToSend serviceRejectName) 28, done := false }
  broken := { facts := [(nonAllowedArea, true), (asksControlPlane, false), (serviceTypeIs 6, true)], deed := withCause (comesToSend serviceRejectName) 28, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def no28InArea.watch : Watch no28InArea where read := fun es => onlyAbout [withCause (comesToSend serviceRejectName) 28] (networkSteps getsServiceRequest .whole es)

/-- If a lower layer failure occurs before SERVICE REJECT has been sent or the procedure has been completed, the AMF enters or stays in 5GMM-IDLE. -/
abbrev networkLosesUe : Rule (Step lowerLayerFailure) where
  sources := [⟨"24.501", "5.6.1.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is servicePending ∧ x.concerns [entersIdle]
  demands x := x.done = true
  respected := { facts := [(servicePending, true)], deed := entersIdle, done := true }
  broken := { facts := [(servicePending, true)], deed := entersIdle, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def networkLosesUe.watch : Watch networkLosesUe where read := fun es => onlyAbout [entersIdle] (networkSteps lowerLayerFailure .whole es)

/-- If the request is received with a protocol error, the AMF returns SERVICE REJECT. -/
abbrev rejectsMalformed : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is malformed ∧ x.concerns [comesToSend serviceRejectName]
  demands x := x.done = true
  respected := { facts := [(malformed, true)], deed := comesToSend serviceRejectName, done := true }
  broken := { facts := [(malformed, true)], deed := comesToSend serviceRejectName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsMalformed.watch : Watch rejectsMalformed where read := fun es => onlyAbout [comesToSend serviceRejectName] (networkSteps getsServiceRequest .whole es)

/-- The AMF then stays in the current 5GMM mode. -/
abbrev malformedStays : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is malformed ∧ x.concerns [entersIdle]
  demands x := x.done = false
  respected := { facts := [(malformed, true)], deed := entersIdle, done := false }
  broken := { facts := [(malformed, true)], deed := entersIdle, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def malformedStays.watch : Watch malformedStays where read := fun es => onlyAbout [entersIdle] (networkSteps getsServiceRequest .whole es)

/-- The 5GMM cause is then no other than #96, #99, #100 or #111. -/
abbrev malformedCause : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is malformed ∧ x.is serviceRefused ∧ x.concerns ((rejectCauses.filter (· ∉ [96, 99, 100, 111])).map givesCause)
  demands x := x.done = false
  respected := { facts := [(malformed, true), (serviceRefused, true)], deed := givesCause 22, done := false }
  broken := { facts := [(malformed, true), (serviceRefused, true)], deed := givesCause 22, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def malformedCause.watch : Watch malformedCause where read := fun es => onlyAbout [givesCause 22] (networkSteps answersService .whole es)

/-- If another SERVICE REQUEST or CONTROL PLANE SERVICE REQUEST is received before the procedure has been completed and one or more of its information elements differ, the AMF aborts the previous service request procedure and progresses the new one. -/
abbrev newRequestReplaces : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is againstPending ∧ x.is differsFromPending ∧ x.concerns [aborts previousServiceRequest, continues newServiceRequest]
  demands x := x.done = true
  respected := { facts := [(againstPending, true), (differsFromPending, true)], deed := aborts previousServiceRequest, done := true }
  broken := { facts := [(againstPending, true), (differsFromPending, true)], deed := aborts previousServiceRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def newRequestReplaces.watch : Watch newRequestReplaces where read := fun es => onlyAbout [aborts previousServiceRequest, continues newServiceRequest] (networkSteps getsServiceRequest .whole es)

/-- If the information elements do not differ, the AMF continues with the previous service request procedure. -/
abbrev sameRequestContinues : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is againstPending ∧ x.isNot differsFromPending ∧ x.concerns [continues previousServiceRequest]
  demands x := x.done = true
  respected := { facts := [(againstPending, true), (differsFromPending, false)], deed := continues previousServiceRequest, done := true }
  broken := { facts := [(againstPending, true), (differsFromPending, false)], deed := continues previousServiceRequest, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameRequestContinues.watch : Watch sameRequestContinues where read := fun es => onlyAbout [continues previousServiceRequest] (networkSteps getsServiceRequest .whole es)

/-- It then does not treat the new message any further. -/
abbrev sameRequestIgnored : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is againstPending ∧ x.isNot differsFromPending ∧ x.concerns [continues newServiceRequest]
  demands x := x.done = false
  respected := { facts := [(againstPending, true), (differsFromPending, false)], deed := continues newServiceRequest, done := false }
  broken := { facts := [(againstPending, true), (differsFromPending, false)], deed := continues newServiceRequest, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sameRequestIgnored.watch : Watch sameRequestIgnored where read := fun es => onlyAbout [continues newServiceRequest] (networkSteps getsServiceRequest .whole es)

/-- If REGISTRATION REQUEST with "initial registration" (1), "emergency registration" (4), "mobility registration updating" (2) or "periodic registration updating" (3) is received before the service request procedure has been completed, the AMF may initiate the common procedures, abort the service request procedure and progress the new REGISTRATION REQUEST; for the first two types, also delete the 5GMM context and tell the SMF. -/
abbrev registrationMayOvertakeService : Rule (Step (gets registrationRequestName)) where
  sources := [⟨"24.501", "5.6.1.8"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is servicePending ∧ (∃ n ∈ [1, 2, 3, 4], x.is (registrationType n)) ∧ (x.otherThan (deletes mmContext) ∨ x.is (registrationType 1) ∨ x.is (registrationType 4)) ∧ x.concerns [performs commonInitiation, aborts serviceProcedure, continues registrationProcedure, deletes mmContext]
  demands x := x.done = true
  respected := { facts := [(servicePending, true), (registrationType 1, true)], deed := performs commonInitiation, done := true }
  broken := { facts := [(servicePending, true), (registrationType 1, true)], deed := performs commonInitiation, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def registrationMayOvertakeService.watch : Watch registrationMayOvertakeService where read := fun es => onlyAbout [performs commonInitiation, aborts serviceProcedure, continues registrationProcedure, deletes mmContext] (networkSteps (gets registrationRequestName) .whole es)

/-- If CONTROL PLANE SERVICE REQUEST with "mobile originating request" is received after the AMF initiated a paging procedure, the AMF treats it as a paging response. -/
abbrev answersThePaging : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is asksControlPlane ∧ x.is (controlPlaneTypeIs 0) ∧ x.is pagingUnderWay ∧ x.concerns [performs pagingResponse]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, true), (controlPlaneTypeIs 0, true), (pagingUnderWay, true)], deed := performs pagingResponse, done := true }
  broken := { facts := [(asksControlPlane, true), (controlPlaneTypeIs 0, true), (pagingUnderWay, true)], deed := performs pagingResponse, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def answersThePaging.watch : Watch answersThePaging where read := fun es => onlyAbout [performs pagingResponse] (networkSteps getsServiceRequest .whole es)

/-- If the AMF has no PDU session routing context for the CIoT user data of CONTROL PLANE SERVICE REQUEST, or did not succeed in forwarding them, it may send them back to the UE as 5.4.5.3.1 specifies. -/
abbrev mayReturnData : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.8"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is asksControlPlane ∧ x.is (dataTypeIs 0) ∧ x.is noRoute ∧ x.concerns [returnsData]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, true), (dataTypeIs 0, true), (noRoute, true)], deed := returnsData, done := true }
  broken := { facts := [(asksControlPlane, true), (dataTypeIs 0, true), (noRoute, true)], deed := returnsData, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReturnData.watch : Watch mayReturnData where read := fun es => onlyAbout [returnsData] (networkSteps getsServiceRequest .whole es)

/-- The AMF may discard the Payload container IE of CONTROL PLANE SERVICE REQUEST: for SMS, if it has no SMSF address for the UE or cannot forward to it; for a location services message, if the Additional information IE is included and it cannot forward to the LMF, or if the content is related to PRU and the UE has no valid PRU subscription information; for both, if the UE registered via a satellite NG-RAN cell not allowed to operate at the present UE location, or if T3447 is running, the UE supports service gap control and is not configured for high priority access, and paging did not trigger the connection. -/
abbrev mayDiscardData : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.8"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.is asksControlPlane ∧ x.is (serviceCarries 0x80) ∧ (x.is (dataTypeIs 1) ∧ x.is noSmsf ∨ x.is (dataTypeIs 2) ∧ (x.is (serviceCarries 0x24) ∧ x.is noLmf ∨ x.is pruWithoutSubscription) ∨ (∃ n ∈ [1, 2], x.is (dataTypeIs n)) ∧ (x.is satelliteNotAllowedHere ∨ x.is (runs t3447) ∧ x.is supportsServiceGap ∧ x.isNot highPriority ∧ x.isNot pagingUnderWay)) ∧ x.concerns [discardsData]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, true), (serviceCarries 0x80, true), (dataTypeIs 1, true), (noSmsf, true)], deed := discardsData, done := true }
  broken := { facts := [(asksControlPlane, true), (serviceCarries 0x80, true), (dataTypeIs 1, true), (noSmsf, true)], deed := discardsData, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayDiscardData.watch : Watch mayDiscardData where read := fun es => onlyAbout [discardsData] (networkSteps getsServiceRequest .whole es)

/-- When the AMF receives CONTROL PLANE SERVICE REQUEST with CIoT user data for a PDU session that is inactive in the network, it discards the data and sends SERVICE ACCEPT. -/
abbrev inactiveSessionData : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is asksControlPlane ∧ x.is (dataTypeIs 0) ∧ x.is dataForInactiveSession ∧ x.concerns [discardsData, comesToSend serviceAcceptName]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, true), (dataTypeIs 0, true), (dataForInactiveSession, true)], deed := discardsData, done := true }
  broken := { facts := [(asksControlPlane, true), (dataTypeIs 0, true), (dataForInactiveSession, true)], deed := discardsData, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveSessionData.watch : Watch inactiveSessionData where read := fun es => onlyAbout [discardsData, comesToSend serviceAcceptName] (networkSteps getsServiceRequest .whole es)

/-- This SERVICE ACCEPT includes the PDU session status IE. -/
abbrev inactiveSessionStatus : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ x.is asksControlPlane ∧ x.is (dataTypeIs 0) ∧ x.is dataForInactiveSession ∧ x.concerns [includes 0x50]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, false), (asksControlPlane, true), (dataTypeIs 0, true), (dataForInactiveSession, true)], deed := includes 0x50, done := true }
  broken := { facts := [(serviceRefused, false), (asksControlPlane, true), (dataTypeIs 0, true), (dataForInactiveSession, true)], deed := includes 0x50, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveSessionStatus.watch : Watch inactiveSessionStatus where read := fun es => onlyAbout [includes 0x50] (networkSteps answersService .whole es)

/-- This IE indicates the PDU session as inactive. -/
abbrev inactiveSessionShown : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.8"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ x.is asksControlPlane ∧ x.is (dataTypeIs 0) ∧ x.is dataForInactiveSession ∧ x.concerns [saysDataSessionActive]
  demands x := x.done = false
  respected := { facts := [(serviceRefused, false), (asksControlPlane, true), (dataTypeIs 0, true), (dataForInactiveSession, true)], deed := saysDataSessionActive, done := false }
  broken := { facts := [(serviceRefused, false), (asksControlPlane, true), (dataTypeIs 0, true), (dataForInactiveSession, true)], deed := saysDataSessionActive, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def inactiveSessionShown.watch : Watch inactiveSessionShown where read := fun es => onlyAbout [saysDataSessionActive] (networkSteps answersService .whole es)

end FiveG.Nas
