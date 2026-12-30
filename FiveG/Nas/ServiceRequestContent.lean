import FiveG.Nas.Reading

/-! What SERVICE REQUEST contains, and what it shares with CONTROL PLANE SERVICE REQUEST (24.501 5.6.1.1, 5.6.1.2, 8.2.16). -/
namespace FiveG.Nas

/-- A UE that sends SERVICE REQUEST from 5GMM-IDLE mode and needs to send non-cleartext IEs includes the NAS message container IE, as 4.4.6 describes. -/
abbrev containerFromIdle : Rule (Step (sendsService [])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "8.2.16.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is fromIdle ∧ x.is needsNonCleartext ∧ x.concerns [includes 0x71]
  demands x := x.done = true
  respected := { facts := [(fromIdle, true), (needsNonCleartext, true)], deed := includes 0x71, done := true }
  broken := { facts := [(fromIdle, true), (needsNonCleartext, true)], deed := includes 0x71, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def containerFromIdle.watch : Watch containerFromIdle where read := fun es => onlyAbout [includes 0x71] (ueSteps (sendsService []) .whole es)

/-- In cases a, b, g and p of 5.6.1.1, the service type is "mobile terminated services" (2). -/
abbrev typeMobileTerminated : Rule (Step (sendsService [caseA, caseB, caseG, caseP])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [setsServiceType 2]
  demands x := x.done = true
  respected := { facts := [], deed := setsServiceType 2, done := true }
  broken := { facts := [], deed := setsServiceType 2, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeMobileTerminated.watch : Watch typeMobileTerminated where read := fun es => onlyAbout [setsServiceType 2] (ueSteps (sendsService [caseA, caseB, caseG, caseP]) .whole es)

/-- In cases c, d, e, f, i, j, l, la, m, n and q, a UE configured for high priority access in the selected PLMN or SNPN sets the service type to "high priority access" (5). Left out: the indication of a change of 3GPP PS data off UE status from a non-allowed area, for which the text asks "elevated signalling" of any UE. -/
abbrev typeHighPriority : Rule (Step (sendsService [caseC, caseD, caseE, caseF, caseI, caseJ, caseL, caseLa, caseM, caseN, caseQ])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is highPriority ∧ x.notElevated ∧ x.concerns [setsServiceType 5]
  demands x := x.done = true
  respected := { facts := [(highPriority, true), (serviceFor caseC, false)], deed := setsServiceType 5, done := true }
  broken := { facts := [(highPriority, true), (serviceFor caseC, false)], deed := setsServiceType 5, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeHighPriority.watch : Watch typeHighPriority where read := fun es => onlyAbout [setsServiceType 5] (ueSteps (sendsService [caseC, caseD, caseE, caseF, caseI, caseJ, caseL, caseLa, caseM, caseN, caseQ]) .whole es)

/-- The service type is "signalling" (0) in case o and, for a UE not configured for high priority access, in case m; in cases c and i, unless the request is for emergency services or an emergency PDU session, or for elevated signalling; in case f without uplink user data pending; in cases l, la, n and q, unless an emergency PDU session is indicated in the Uplink data status IE. -/
abbrev typeSignalling : Rule (Step (sendsService [caseC, caseF, caseI, caseL, caseLa, caseM, caseN, caseO, caseQ])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (serviceFor caseO) ∨ x.isNot highPriority ∧ (x.is (serviceFor caseM) ∨ x.isFor [caseC, caseI] ∧ x.isNot forEmergency ∧ x.notElevated ∨ x.is (serviceFor caseF) ∧ x.isNot uplinkPending ∨ x.isFor [caseL, caseLa, caseN, caseQ] ∧ x.isNot uplinkForEmergency)) ∧ x.concerns [setsServiceType 0]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseO, true)], deed := setsServiceType 0, done := true }
  broken := { facts := [(serviceFor caseO, true)], deed := setsServiceType 0, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeSignalling.watch : Watch typeSignalling where read := fun es => onlyAbout [setsServiceType 0] (ueSteps (sendsService [caseC, caseF, caseI, caseL, caseLa, caseM, caseN, caseO, caseQ]) .whole es)

/-- For a UE not configured for high priority access, the service type is "emergency services" (3) in case c when upper layers request emergency services, in case i when the pending message is an UL NAS TRANSPORT for an emergency PDU session, and in cases d, e, j, l, la, n and q when an emergency PDU session is indicated in the Uplink data status IE. -/
abbrev typeEmergency : Rule (Step (sendsService [caseC, caseD, caseE, caseI, caseJ, caseL, caseLa, caseN, caseQ])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot highPriority ∧ (x.isFor [caseC, caseI] ∧ x.is forEmergency ∨ x.isFor [caseD, caseE, caseJ, caseL, caseLa, caseN, caseQ] ∧ x.is uplinkForEmergency) ∧ x.concerns [setsServiceType 3]
  demands x := x.done = true
  respected := { facts := [(highPriority, false), (serviceFor caseC, true), (forEmergency, true)], deed := setsServiceType 3, done := true }
  broken := { facts := [(highPriority, false), (serviceFor caseC, true), (forEmergency, true)], deed := setsServiceType 3, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeEmergency.watch : Watch typeEmergency where read := fun es => onlyAbout [setsServiceType 3] (ueSteps (sendsService [caseC, caseD, caseE, caseI, caseJ, caseL, caseLa, caseN, caseQ]) .whole es)

/-- For a UE not configured for high priority access, the service type is "data" (1) in cases d, e and j when no emergency PDU session is indicated in the Uplink data status IE, and in case f when uplink user data is pending. -/
abbrev typeData : Rule (Step (sendsService [caseD, caseE, caseF, caseJ])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot highPriority ∧ (x.isNot (serviceFor caseF) ∧ x.isNot uplinkForEmergency ∨ x.is (serviceFor caseF) ∧ x.is uplinkPending) ∧ x.concerns [setsServiceType 1]
  demands x := x.done = true
  respected := { facts := [(highPriority, false), (serviceFor caseF, false), (uplinkForEmergency, false)], deed := setsServiceType 1, done := true }
  broken := { facts := [(highPriority, false), (serviceFor caseF, false), (uplinkForEmergency, false)], deed := setsServiceType 1, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeData.watch : Watch typeData where read := fun es => onlyAbout [setsServiceType 1] (ueSteps (sendsService [caseD, caseE, caseF, caseJ]) .whole es)

/-- In case h, the service type is "emergency services fallback" (4). -/
abbrev typeFallback : Rule (Step (sendsService [caseH])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [setsServiceType 4]
  demands x := x.done = true
  respected := { facts := [], deed := setsServiceType 4, done := true }
  broken := { facts := [], deed := setsServiceType 4, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeFallback.watch : Watch typeFallback where read := fun es => onlyAbout [setsServiceType 4] (ueSteps (sendsService [caseH]) .whole es)

/-- In a non-allowed area or outside the allowed area, if the pending uplink signalling serves to indicate a change of 3GPP PS data off UE status, the service type is "elevated signalling" (6). -/
abbrev typeElevated : Rule (Step (sendsService [caseC])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is nonAllowedArea ∧ x.is dataOffChange ∧ x.concerns [setsServiceType 6]
  demands x := x.done = true
  respected := { facts := [(nonAllowedArea, true), (dataOffChange, true)], deed := setsServiceType 6, done := true }
  broken := { facts := [(nonAllowedArea, true), (dataOffChange, true)], deed := setsServiceType 6, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def typeElevated.watch : Watch typeElevated where read := fun es => onlyAbout [setsServiceType 6] (ueSteps (sendsService [caseC]) .whole es)

/-- A UE with an emergency PDU session over the non-current access does not send SERVICE REQUEST with service type "emergency services" over the current access, unless it hands this PDU session over to the current access. -/
abbrev noEmergencyBesideOther : Rule (Step (sendsService [])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is emergencyOnOther ∧ x.isNot emergencyHandover ∧ x.concerns [setsServiceType 3]
  demands x := x.done = false
  respected := { facts := [(emergencyOnOther, true), (emergencyHandover, false)], deed := setsServiceType 3, done := false }
  broken := { facts := [(emergencyOnOther, true), (emergencyHandover, false)], deed := setsServiceType 3, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noEmergencyBesideOther.watch : Watch noEmergencyBesideOther where read := fun es => onlyAbout [setsServiceType 3] (ueSteps (sendsService []) .whole es)

/-- The 5G-S-TMSI IE of SERVICE REQUEST contains a valid 5G-S-TMSI. -/
abbrev givesTmsi : Rule (Step (sendsService [])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [givesValidTmsi]
  demands x := x.done = true
  respected := { facts := [], deed := givesValidTmsi, done := true }
  broken := { facts := [], deed := givesValidTmsi, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesTmsi.watch : Watch givesTmsi where read := fun es => onlyAbout [givesValidTmsi] (ueSteps (sendsService []) .whole es)

/-- The Uplink data status IE is included in case j; in cases d and e of SERVICE REQUEST and case k; and in cases a, b, d, f and g when uplink user data is pending to be sent via user-plane resources. Left out: a non-allowed area, for which 5.3.5.2 restricts this IE. -/
abbrev includesUplinkStatus : Rule (Step (sendsEither [caseA, caseB, caseD, caseE, caseF, caseG, caseJ, caseK])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩, ⟨"24.501", "8.2.16.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot nonAllowedArea ∧ (x.isFor [caseJ, caseK] ∨ x.isFor [caseD, caseE] ∧ x.isNot asksControlPlane ∨ x.isNot (serviceFor caseE) ∧ x.is uplinkPending) ∧ x.concerns [includes 0x40]
  demands x := x.done = true
  respected := { facts := [(nonAllowedArea, false), (serviceFor caseJ, true)], deed := includes 0x40, done := true }
  broken := { facts := [(nonAllowedArea, false), (serviceFor caseJ, true)], deed := includes 0x40, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def includesUplinkStatus.watch : Watch includesUplinkStatus where read := fun es => onlyAbout [includes 0x40] (ueSteps (sendsEither [caseA, caseB, caseD, caseE, caseF, caseG, caseJ, caseK]) .whole es)

/-- The Uplink data status IE is not included in cases h, o and p, nor in case m if the UE requests the release of the NAS signalling connection. -/
abbrev noUplinkStatus : Rule (Step (sendsEither [caseH, caseM, caseO, caseP])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isNot (serviceFor caseM) ∨ x.is (requestTypeIs 1)) ∧ x.concerns [includes 0x40]
  demands x := x.done = false
  respected := { facts := [(serviceFor caseM, false)], deed := includes 0x40, done := false }
  broken := { facts := [(serviceFor caseM, false)], deed := includes 0x40, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUplinkStatus.watch : Watch noUplinkStatus where read := fun es => onlyAbout [includes 0x40] (ueSteps (sendsEither [caseH, caseM, caseO, caseP]) .whole es)

/-- In SERVICE REQUEST, the Uplink data status IE is not included in case c, nor in cases a and b without uplink user data pending over 3GPP access, except for active always-on PDU sessions; in case c with "elevated signalling", not even for these. Left out: PDU sessions with active multicast MBS sessions, for which the text allows the IE. -/
abbrev noUplinkStatusWithoutData : Rule (Step (sendsService [caseA, caseB, caseC])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := ((x.is (serviceFor caseC) ∨ x.isNot uplinkPending) ∧ x.isNot hasAlwaysOn ∧ x.isNot hasMulticast ∨ x.elevated) ∧ x.concerns [includes 0x40]
  demands x := x.done = false
  respected := { facts := [(serviceFor caseC, true), (hasAlwaysOn, false), (hasMulticast, false)], deed := includes 0x40, done := false }
  broken := { facts := [(serviceFor caseC, true), (hasAlwaysOn, false), (hasMulticast, false)], deed := includes 0x40, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUplinkStatusWithoutData.watch : Watch noUplinkStatusWithoutData where read := fun es => onlyAbout [includes 0x40] (ueSteps (sendsService [caseA, caseB, caseC]) .whole es)

/-- The Allowed PDU session status IE is included in case b, and in case a if the paging request indicates non-3GPP access type; in CONTROL PLANE SERVICE REQUEST, if at least one PDU session of the UE is not associated with control plane only indication. -/
abbrev includesAllowedStatus : Rule (Step (sendsEither [caseA, caseB])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩, ⟨"24.501", "8.2.16.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is (serviceFor caseB) ∨ x.is pagedForNon3gpp) ∧ (x.isNot asksControlPlane ∨ x.is hasOtherThanControlPlaneOnly) ∧ x.concerns [includes 0x25]
  demands x := x.done = true
  respected := { facts := [(serviceFor caseB, true), (asksControlPlane, false)], deed := includes 0x25, done := true }
  broken := { facts := [(serviceFor caseB, true), (asksControlPlane, false)], deed := includes 0x25, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def includesAllowedStatus.watch : Watch includesAllowedStatus where read := fun es => onlyAbout [includes 0x25] (ueSteps (sendsEither [caseA, caseB]) .whole es)

/-- The Allowed PDU session status IE is not included in cases o and p, nor in any other case than b and, for a paging request that indicates non-3GPP access type, a: it only answers these. -/
abbrev noAllowedStatus : Rule (Step (sendsEither [caseA, caseC, caseD, caseE, caseF, caseG, caseH, caseI, caseJ, caseK, caseL, caseLa, caseM, caseN, caseO, caseP, caseQ])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩, ⟨"24.501", "8.2.16.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isNot (serviceFor caseA) ∨ x.isNot pagedForNon3gpp) ∧ x.concerns [includes 0x25]
  demands x := x.done = false
  respected := { facts := [(serviceFor caseA, false)], deed := includes 0x25, done := false }
  broken := { facts := [(serviceFor caseA, false)], deed := includes 0x25, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noAllowedStatus.watch : Watch noAllowedStatus where read := fun es => onlyAbout [includes 0x25] (ueSteps (sendsEither [caseA, caseC, caseD, caseE, caseF, caseG, caseH, caseI, caseJ, caseK, caseL, caseLa, caseM, caseN, caseO, caseP, caseQ]) .whole es)

/-- In case o, the UE request type IE is included with Request type "NAS signalling connection release" (1). -/
abbrev asksRelease : Rule (Step (sendsEither [caseO])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩, ⟨"24.501", "8.2.16.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [includes 0x29, setsRequestType 1]
  demands x := x.done = true
  respected := { facts := [], deed := includes 0x29, done := true }
  broken := { facts := [], deed := includes 0x29, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksRelease.watch : Watch asksRelease where read := fun es => onlyAbout [includes 0x29, setsRequestType 1] (ueSteps (sendsEither [caseO]) .whole es)

/-- In case p, the UE request type IE is included with Request type "Rejection of paging" (2). -/
abbrev rejectsPaging : Rule (Step (sendsEither [caseP])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩, ⟨"24.501", "8.2.16.6"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [includes 0x29, setsRequestType 2]
  demands x := x.done = true
  respected := { facts := [], deed := includes 0x29, done := true }
  broken := { facts := [], deed := includes 0x29, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rejectsPaging.watch : Watch rejectsPaging where read := fun es => onlyAbout [includes 0x29, setsRequestType 2] (ueSteps (sendsEither [caseP]) .whole es)

/-- In case m, the UE may include the UE request type IE with Request type "NAS signalling connection release" (1), to remove the paging restriction and request the release of the connection at the same time. -/
abbrev mayAskReleaseToo : Rule (Step (sendsEither [caseM])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.concerns [includes 0x29, setsRequestType 1]
  demands x := x.done = true
  respected := { facts := [], deed := includes 0x29, done := true }
  broken := { facts := [], deed := includes 0x29, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskReleaseToo.watch : Watch mayAskReleaseToo where read := fun es => onlyAbout [includes 0x29, setsRequestType 1] (ueSteps (sendsEither [caseM]) .whole es)

/-- In case m, the UE request type is never "Rejection of paging". -/
abbrev noOtherRequestTypeInM : Rule (Step (sendsEither [caseM])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.concerns [setsRequestType 2]
  demands x := x.done = false
  respected := { facts := [], deed := setsRequestType 2, done := false }
  broken := { facts := [], deed := setsRequestType 2, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherRequestTypeInM.watch : Watch noOtherRequestTypeInM where read := fun es => onlyAbout [setsRequestType 2] (ueSteps (sendsEither [caseM]) .whole es)

/-- In cases o and p, if the network supports the paging restriction and the UE requests the network to restrict paging, the Paging restriction IE is included. -/
abbrev includesPagingRestriction : Rule (Step (sendsEither [caseO, caseP])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩, ⟨"24.501", "8.2.16.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is wantsPagingRestriction ∧ x.concerns [includes 0x28]
  demands x := x.done = true
  respected := { facts := [(wantsPagingRestriction, true)], deed := includes 0x28, done := true }
  broken := { facts := [(wantsPagingRestriction, true)], deed := includes 0x28, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def includesPagingRestriction.watch : Watch includesPagingRestriction where read := fun es => onlyAbout [includes 0x28] (ueSteps (sendsEither [caseO, caseP]) .whole es)

/-- The Paging restriction IE is not included in case m, nor in any other case than o and p; the UE request type IE in no other case than m, o and p. -/
abbrev noMusimIes : Rule (Step (sendsEither [caseA, caseB, caseC, caseD, caseE, caseF, caseG, caseH, caseI, caseJ, caseK, caseL, caseLa, caseM, caseN, caseQ])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩, ⟨"24.501", "8.2.16.6"⟩, ⟨"24.501", "8.2.16.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isNot (serviceFor caseM) ∨ x.deed = includes 0x28) ∧ x.concerns [includes 0x28, includes 0x29]
  demands x := x.done = false
  respected := { facts := [(serviceFor caseM, false)], deed := includes 0x28, done := false }
  broken := { facts := [(serviceFor caseM, false)], deed := includes 0x28, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMusimIes.watch : Watch noMusimIes where read := fun es => onlyAbout [includes 0x28, includes 0x29] (ueSteps (sendsEither [caseA, caseB, caseC, caseD, caseE, caseF, caseG, caseH, caseI, caseJ, caseK, caseL, caseLa, caseM, caseN, caseQ]) .whole es)

/-- When the UE needs to indicate the PDU sessions that are active within it, the PDU session status IE is included. -/
abbrev includesSessionStatus : Rule (Step (sendsEither [])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩, ⟨"24.501", "8.2.16.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is needsSessionStatus ∧ x.concerns [includes 0x50]
  demands x := x.done = true
  respected := { facts := [(needsSessionStatus, true)], deed := includes 0x50, done := true }
  broken := { facts := [(needsSessionStatus, true)], deed := includes 0x50, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def includesSessionStatus.watch : Watch includesSessionStatus where read := fun es => onlyAbout [includes 0x50] (ueSteps (sendsEither []) .whole es)

/-- The PDU session status IE may be included. -/
abbrev mayIncludeSessionStatus : Rule (Step (sendsEither [])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.concerns [includes 0x50]
  demands x := x.done = true
  respected := { facts := [], deed := includes 0x50, done := true }
  broken := { facts := [], deed := includes 0x50, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayIncludeSessionStatus.watch : Watch mayIncludeSessionStatus where read := fun es => onlyAbout [includes 0x50] (ueSteps (sendsEither []) .whole es)

/-- In a non-allowed area or outside the allowed area, the UE applies the restrictions of 5.3.5.2 for the inclusion of the Uplink data status IE. -/
abbrev restrictsInNonAllowedArea : Rule (Step (sendsEither [])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is nonAllowedArea ∧ x.concerns [performs uplinkStatusRestrictions]
  demands x := x.done = true
  respected := { facts := [(nonAllowedArea, true)], deed := performs uplinkStatusRestrictions, done := true }
  broken := { facts := [(nonAllowedArea, true)], deed := performs uplinkStatusRestrictions, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def restrictsInNonAllowedArea.watch : Watch restrictsInNonAllowedArea where read := fun es => onlyAbout [performs uplinkStatusRestrictions] (ueSteps (sendsEither []) .whole es)

/-- In cases a and b, in a non-allowed area or outside the allowed area, the UE sets the Allowed PDU session status IE, if it includes it, as 5.3.5.2 specifies. -/
abbrev allowedStatusInNonAllowedArea : Rule (Step (sendsEither [caseA, caseB])) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is nonAllowedArea ∧ x.is (serviceCarries 0x25) ∧ x.concerns [performs allowedStatusRestrictions]
  demands x := x.done = true
  respected := { facts := [(nonAllowedArea, true), (serviceCarries 0x25, true)], deed := performs allowedStatusRestrictions, done := true }
  broken := { facts := [(nonAllowedArea, true), (serviceCarries 0x25, true)], deed := performs allowedStatusRestrictions, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowedStatusInNonAllowedArea.watch : Watch allowedStatusInNonAllowedArea where read := fun es => onlyAbout [performs allowedStatusRestrictions] (ueSteps (sendsEither [caseA, caseB]) .whole es)

/-- In NB-N1 mode, the procedure is not used to request user-plane resources so that the UE would have them for more PDU sessions than its maximum number of supported user-plane resources. -/
abbrev notTooManyInNb : Rule (Step (sendsEither [])) where
  sources := [⟨"24.501", "5.6.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is nbN1 ∧ x.concerns [asksTooMany]
  demands x := x.done = false
  respected := { facts := [(nbN1, true)], deed := asksTooMany, done := false }
  broken := { facts := [(nbN1, true)], deed := asksTooMany, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notTooManyInNb.watch : Watch notTooManyInNb where read := fun es => onlyAbout [asksTooMany] (ueSteps (sendsEither []) .whole es)

/-- In cases a, b, d, e, f, g, j and k, the Uplink data status IE indicates the PDU sessions of the access with uplink user data pending; in case j, also those whose user-plane resources were active before the fallback indication or "RRC Connection failure". Left out: a PDU session for LADN or of a network slice that the UE is out of, and a non-allowed area. -/
abbrev asksForPendingData : Rule (Step (sendsEither [caseA, caseB, caseD, caseE, caseF, caseG, caseJ, caseK]) .session) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.here ∧ (x.is dataPending ∨ x.is (serviceFor caseJ) ∧ x.is userPlaneBefore) ∧ ¬ x.is outsideLadn ∧ ¬ x.is outsideNsAos ∧ ¬ x.is outsideSliceTas ∧ x.isNot nonAllowedArea ∧ x.concerns [asksUserPlane]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (sessionOn .gpp, true), (dataPending, true), (nonAllowedArea, false)], deed := asksUserPlane, done := true }
  broken := { facts := [(over .gpp, true), (sessionOn .gpp, true), (dataPending, true), (nonAllowedArea, false)], deed := asksUserPlane, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksForPendingData.watch : Watch asksForPendingData where read := fun es => onlyAbout [asksUserPlane] (ueSteps (sendsEither [caseA, caseB, caseD, caseE, caseF, caseG, caseJ, caseK]) .session es)

/-- In SERVICE REQUEST, in all cases but h, o and p, the Uplink data status IE indicates the active always-on PDU sessions of the access whose user-plane resources are not established. Left out: those that the UE may not indicate, such as those of a network slice that the UE is out of, a request with "elevated signalling", case m with a request of release, and a non-allowed area. -/
abbrev asksForAlwaysOn : Rule (Step (sendsService [caseA, caseB, caseC, caseD, caseE, caseF, caseG, caseI, caseJ, caseL, caseLa, caseM, caseN, caseQ]) .session) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.here ∧ x.is alwaysOn ∧ x.isNot userPlaneOn ∧ ¬ x.is outsideLadn ∧ ¬ x.is outsideNsAos ∧ ¬ x.is outsideSliceTas ∧ x.isNot nonAllowedArea ∧ (x.isNot (serviceFor caseM) ∨ x.isNot (requestTypeIs 1)) ∧ x.concerns [asksUserPlane]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (sessionOn .gpp, true), (alwaysOn, true), (userPlaneOn, false), (nonAllowedArea, false), (serviceFor caseM, false)], deed := asksUserPlane, done := true }
  broken := { facts := [(over .gpp, true), (sessionOn .gpp, true), (alwaysOn, true), (userPlaneOn, false), (nonAllowedArea, false), (serviceFor caseM, false)], deed := asksUserPlane, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def asksForAlwaysOn.watch : Watch asksForAlwaysOn where read := fun es => onlyAbout [asksUserPlane] (ueSteps (sendsService [caseA, caseB, caseC, caseD, caseE, caseF, caseG, caseI, caseJ, caseL, caseLa, caseM, caseN, caseQ]) .session es)

/-- The UE does not indicate in the Uplink data status IE a PDU session, always-on or not, whose S-NSSAI is in the partially allowed NSSAI when the current TA is not one for which it is allowed, or whose S-NSSAI has location validity information when the UE is outside its NS-AoS. -/
abbrev notOutsideTheSlice : Rule (Step (sendsEither []) .session) where
  sources := [⟨"24.501", "5.6.1.1"⟩, ⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.is outsideNsAos ∨ x.is outsideSliceTas) ∧ x.concerns [asksUserPlane]
  demands x := x.done = false
  respected := { facts := [(outsideNsAos, true)], deed := asksUserPlane, done := false }
  broken := { facts := [(outsideNsAos, true)], deed := asksUserPlane, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notOutsideTheSlice.watch : Watch notOutsideTheSlice where read := fun es => onlyAbout [asksUserPlane] (ueSteps (sendsEither []) .session es)

/-- A UE outside the LADN service area of a PDU session for LADN does not indicate it in the Uplink data status IE, and does not send CIoT user data for it via the control plane. -/
abbrev notOutsideLadn : Rule (Step (sendsEither []) .session) where
  sources := [⟨"24.501", "5.6.1.1"⟩, ⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩, ⟨"24.501", "6.4.1.4.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is outsideLadn ∧ x.concerns [asksUserPlane, sendsCiotData]
  demands x := x.done = false
  respected := { facts := [(outsideLadn, true)], deed := asksUserPlane, done := false }
  broken := { facts := [(outsideLadn, true)], deed := asksUserPlane, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notOutsideLadn.watch : Watch notOutsideLadn where read := fun es => onlyAbout [asksUserPlane, sendsCiotData] (ueSteps (sendsEither []) .session es)

/-- The UE does not indicate in the Uplink data status IE of SERVICE REQUEST a PDU session that is not accepted as an always-on PDU session and has no uplink user data pending. Left out: one associated with an active multicast MBS session, and in case j one whose user-plane resources were active before. -/
abbrev notWithoutData : Rule (Step (sendsService []) .session) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.isNot alwaysOn ∧ x.isNot dataPending ∧ x.isNot inMulticast ∧ (x.isNot (serviceFor caseJ) ∨ x.isNot userPlaneBefore) ∧ x.concerns [asksUserPlane]
  demands x := x.done = false
  respected := { facts := [(alwaysOn, false), (dataPending, false), (inMulticast, false), (serviceFor caseJ, false)], deed := asksUserPlane, done := false }
  broken := { facts := [(alwaysOn, false), (dataPending, false), (inMulticast, false), (serviceFor caseJ, false)], deed := asksUserPlane, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def notWithoutData.watch : Watch notWithoutData where read := fun es => onlyAbout [asksUserPlane] (ueSteps (sendsService []) .session es)

/-- The Uplink data status IE may indicate the PDU sessions that are associated with active multicast MBS sessions, except where the UE is outside the LADN service area or outside the area of the network slice of the PDU session. -/
abbrev mayAskForMulticast : Rule (Step (sendsEither []) .session) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.is inMulticast ∧ x.here ∧ ¬ x.is outsideLadn ∧ ¬ x.is outsideNsAos ∧ ¬ x.is outsideSliceTas ∧ x.concerns [asksUserPlane]
  demands x := x.done = true
  respected := { facts := [(inMulticast, true), (over .gpp, true), (sessionOn .gpp, true)], deed := asksUserPlane, done := true }
  broken := { facts := [(inMulticast, true), (over .gpp, true), (sessionOn .gpp, true)], deed := asksUserPlane, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAskForMulticast.watch : Watch mayAskForMulticast where read := fun es => onlyAbout [asksUserPlane] (ueSteps (sendsEither []) .session es)

/-- In the Allowed PDU session status IE, the UE indicates the PDU sessions over non-3GPP access for which it allows the user-plane resources to be re-established over 3GPP access, if their S-NSSAIs are in the allowed NSSAI for 3GPP access, or in the partially allowed one with the current TAI in the list of TAs, and the UE is inside the NS-AoS, if there is location validity information. Left out: PDU sessions with 3GPP PS data off, and a non-allowed area. -/
abbrev allowsOver3gpp : Rule (Step (sendsEither [caseA, caseB]) .session) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is (sessionOn .non) ∧ x.is sliceAllowed ∧ x.isNot outsideNsAos ∧ x.is allowedOver3gpp ∧ (x.isNot dataOff ∨ x.is dataOffExempt) ∧ x.isNot nonAllowedArea ∧ x.concerns [allowsUserPlane]
  demands x := x.done = true
  respected := { facts := [(sessionOn .non, true), (sliceAllowed, true), (outsideNsAos, false), (allowedOver3gpp, true), (dataOff, false), (nonAllowedArea, false)], deed := allowsUserPlane, done := true }
  broken := { facts := [(sessionOn .non, true), (sliceAllowed, true), (outsideNsAos, false), (allowedOver3gpp, true), (dataOff, false), (nonAllowedArea, false)], deed := allowsUserPlane, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowsOver3gpp.watch : Watch allowsOver3gpp where read := fun es => onlyAbout [allowsUserPlane] (ueSteps (sendsEither [caseA, caseB]) .session es)

/-- In the Allowed PDU session status IE, the UE does not indicate a PDU session whose S-NSSAI is not allowed for 3GPP access in the current TA, one outside the NS-AoS of its S-NSSAI, or one that it does not allow over 3GPP access. Left out: a non-allowed area, for which 5.3.5.2 says how to set the IE. -/
abbrev allowsNoOther : Rule (Step (sendsEither [caseA, caseB]) .session) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := (x.isNot sliceAllowed ∨ x.is outsideNsAos ∨ x.isNot allowedOver3gpp) ∧ x.isNot nonAllowedArea ∧ x.concerns [allowsUserPlane]
  demands x := x.done = false
  respected := { facts := [(sliceAllowed, false), (nonAllowedArea, false)], deed := allowsUserPlane, done := false }
  broken := { facts := [(sliceAllowed, false), (nonAllowedArea, false)], deed := allowsUserPlane, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def allowsNoOther.watch : Watch allowsNoOther where read := fun es => onlyAbout [allowsUserPlane] (ueSteps (sendsEither [caseA, caseB]) .session es)

/-- The Allowed PDU session status IE, when SERVICE REQUEST includes it, indicates that a PDU session is not allowed over 3GPP access if its 3GPP PS data off UE status is "activated" and the UE does not use it for a 3GPP PS data off exempt service. -/
abbrev dataOffNotAllowed : Rule (Step (sendsService []) .session) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.is dataOff ∧ x.isNot dataOffExempt ∧ x.concerns [allowsUserPlane]
  demands x := x.done = false
  respected := { facts := [(dataOff, true), (dataOffExempt, false)], deed := allowsUserPlane, done := false }
  broken := { facts := [(dataOff, true), (dataOffExempt, false)], deed := allowsUserPlane, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dataOffNotAllowed.watch : Watch dataOffNotAllowed where read := fun es => onlyAbout [allowsUserPlane] (ueSteps (sendsService []) .session es)

/-- The PDU session status IE of the request indicates as active the PDU sessions of the access that are not in 5GSM state PDU SESSION INACTIVE; of the MA PDU sessions, those whose user plane resources are being established or established on this access. -/
abbrev statusOfActiveSessions : Rule (Step (sendsEither []) .session) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩, ⟨"24.501", "8.2.16.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.here ∧ x.concerns [saysActive]
  demands x := x.done = true
  respected := { facts := [(over .gpp, true), (sessionOn .gpp, true)], deed := saysActive, done := true }
  broken := { facts := [(over .gpp, true), (sessionOn .gpp, true)], deed := saysActive, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusOfActiveSessions.watch : Watch statusOfActiveSessions where read := fun es => onlyAbout [saysActive] (ueSteps (sendsEither []) .session es)

/-- The PDU session status IE of the request does not indicate as active a PDU session that is not on this access, or an MA PDU session without user plane resources on it. -/
abbrev statusOfOtherSessions : Rule (Step (sendsEither []) .session) where
  sources := [⟨"24.501", "5.6.1.2.1"⟩, ⟨"24.501", "5.6.1.2.2"⟩, ⟨"24.501", "8.2.16.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.notHere ∧ x.elsewhere ∧ x.concerns [saysActive]
  demands x := x.done = false
  respected := { facts := [(over .gpp, true), (sessionOn .gpp, false), (sessionOn .non, true)], deed := saysActive, done := false }
  broken := { facts := [(over .gpp, true), (sessionOn .gpp, false), (sessionOn .non, true)], deed := saysActive, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def statusOfOtherSessions.watch : Watch statusOfOtherSessions where read := fun es => onlyAbout [saysActive] (ueSteps (sendsEither []) .session es)

end FiveG.Nas
