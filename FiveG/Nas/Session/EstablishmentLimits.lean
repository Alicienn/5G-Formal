import FiveG.Nas.Session.EstablishmentVocabulary

/-! When the UE does not request a PDU session establishment, and how it handles the maximum number of PDU sessions and, in NB-N1 mode, of active user-plane resources (24.501 6.4.1.1, 6.4.1.5, 6.4.1.5A). -/
namespace FiveG.Nas

def noLadnRequestOutsideCases : List StepCase :=
  [([dnnInLadn, outsideLadnOfInfo], [], [initiates establishmentProc, establishmentTransfer]),
   ([dnnInExtended, noSliceForLadn], [], [initiates establishmentProc, establishmentTransfer]),
   ([dnnInExtended, sliceNotOfLadn], [], [initiates establishmentProc, establishmentTransfer]),
   ([dnnSliceInExtended, outsideLadnOfExtended], [], [initiates establishmentProc, establishmentTransfer])]

/-- The UE does not request a PDU session for an LADN whose DNN is in the LADN information while it is outside that LADN service area; nor, when the DNN is in the extended LADN information, without an S-NSSAI or with an S-NSSAI not associated with the LADN; nor, when DNN and S-NSSAI are there, outside the LADN service area of the extended LADN information. -/
abbrev noLadnRequestOutside : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noLadnRequestOutsideCases
  demands x := x.done = false
  respected := { facts := [(dnnInLadn, true), (outsideLadnOfInfo, true)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(dnnInLadn, true), (outsideLadnOfInfo, true)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noLadnRequestOutside.watch : Watch noLadnRequestOutside where read := fun es => onlyAbout (noLadnRequestOutsideCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def noTransferTo3gppWithDataOffCases : List StepCase :=
  [([forTransferTo3gpp, dataOff], [dataOffExempt], [establishmentTransfer])]

/-- The UE does not ask to transfer a PDU session from non-3GPP access to 3GPP access while its 3GPP PS data off UE status is activated, unless it uses the PDU session for uplink IP packets of a 3GPP PS data off exempt service. -/
abbrev noTransferTo3gppWithDataOff : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noTransferTo3gppWithDataOffCases
  demands x := x.done = false
  respected := { facts := [(forTransferTo3gpp, true), (dataOff, true), (dataOffExempt, false)], deed := establishmentTransfer, done := false }
  broken := { facts := [(forTransferTo3gpp, true), (dataOff, true), (dataOffExempt, false)], deed := establishmentTransfer, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTransferTo3gppWithDataOff.watch : Watch noTransferTo3gppWithDataOff where read := fun es => onlyAbout (noTransferTo3gppWithDataOffCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def noRequestBeyondUserPlaneCases : List StepCase :=
  [([nbN1, prefersUserPlaneCiot, userPlaneCiotAccepted, userPlaneAtMaximum], [], [initiates establishmentProc, establishmentTransfer])]

/-- In NB-N1 mode, with user plane CIoT 5GS optimization preferred and accepted, and as many PDU sessions with user-plane resources as its maximum number of supported user-plane resources, the UE requests no PDU session establishment, a transfer from non-3GPP access included (cases c and e). -/
abbrev noRequestBeyondUserPlane : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRequestBeyondUserPlaneCases
  demands x := x.done = false
  respected := { facts := [(nbN1, true), (prefersUserPlaneCiot, true), (userPlaneCiotAccepted, true), (userPlaneAtMaximum, true)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(nbN1, true), (prefersUserPlaneCiot, true), (userPlaneCiotAccepted, true), (userPlaneAtMaximum, true)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRequestBeyondUserPlane.watch : Watch noRequestBeyondUserPlane where read := fun es => onlyAbout (noRequestBeyondUserPlaneCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def noTransferToNon3gppControlPlaneOnlyCases : List StepCase :=
  [([movesToNon3gpp, prefersControlPlaneCiot, controlPlaneCiotAccepted, controlPlaneOnly], [], [establishmentTransfer])]

/-- With control plane CIoT 5GS optimization preferred and accepted, the UE does not ask to transfer to non-3GPP access a PDU session whose establishment accept had the Control plane only indication. -/
abbrev noTransferToNon3gppControlPlaneOnly : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noTransferToNon3gppControlPlaneOnlyCases
  demands x := x.done = false
  respected := { facts := [(movesToNon3gpp, true), (prefersControlPlaneCiot, true), (controlPlaneCiotAccepted, true), (controlPlaneOnly, true)], deed := establishmentTransfer, done := false }
  broken := { facts := [(movesToNon3gpp, true), (prefersControlPlaneCiot, true), (controlPlaneCiotAccepted, true), (controlPlaneOnly, true)], deed := establishmentTransfer, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTransferToNon3gppControlPlaneOnly.watch : Watch noTransferToNon3gppControlPlaneOnly where read := fun es => onlyAbout (noTransferToNon3gppControlPlaneOnlyCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def noRequestOutsideSliceAreaCases : List StepCase :=
  [([outsideNsAos], [], [initiates establishmentProc, establishmentTransfer]),
   ([outsideSliceTas], [], [initiates establishmentProc, establishmentTransfer])]

/-- The UE does not request a PDU session of an S-NSSAI when it is not in the NS-AoS of the S-NSSAI, nor of an S-NSSAI of the partially allowed NSSAI in a TA outside those listed as allowed for it. -/
abbrev noRequestOutsideSliceArea : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRequestOutsideSliceAreaCases
  demands x := x.done = false
  respected := { facts := [(outsideNsAos, true)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(outsideNsAos, true)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRequestOutsideSliceArea.watch : Watch noRequestOutsideSliceArea where read := fun es => onlyAbout (noRequestOutsideSliceAreaCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def noRequestAtMaxCases : List StepCase :=
  [([atMaxSessions, connectivityAsked], [], [initiates establishmentProc])]

/-- At the maximum number of established PDU sessions, when upper layers ask connectivity to a DNN, the UE sends no PDU SESSION ESTABLISHMENT REQUEST until an established PDU session is released. -/
abbrev noRequestAtMax : Rule (Step wantsEstablishment) where
  sources := [⟨"24.501", "6.4.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRequestAtMaxCases
  demands x := x.done = false
  respected := { facts := [(atMaxSessions, true), (connectivityAsked, true)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(atMaxSessions, true), (connectivityAsked, true)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRequestAtMax.watch : Watch noRequestAtMax where read := fun es => onlyAbout (noRequestAtMaxCases.flatMap (·.2.2)) (ueSteps wantsEstablishment .whole es)

def keepsEmergencyWhenReleasingCases : List StepCase :=
  [([estEmergencyOne], [], [releasesThisOne])]

/-- The UE that releases a PDU session to make room chooses which one as it likes, but not the emergency PDU session. -/
abbrev keepsEmergencyWhenReleasing : Rule (Step releasesForRoom) where
  sources := [⟨"24.501", "6.4.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsEmergencyWhenReleasingCases
  demands x := x.done = false
  respected := { facts := [(estEmergencyOne, true)], deed := releasesThisOne, done := false }
  broken := { facts := [(estEmergencyOne, true)], deed := releasesThisOne, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsEmergencyWhenReleasing.watch : Watch keepsEmergencyWhenReleasing where read := fun es => onlyAbout (keepsEmergencyWhenReleasingCases.flatMap (·.2.2)) (ueSteps releasesForRoom .whole es)

def tellsAfterLocalReleaseForEmergencyCases : List StepCase :=
  [([forEmergencyRoom, releasesLocallyChosen, maSession], [], [registersOverEach]),
   ([forEmergencyRoom, releasesLocallyChosen, maSession, estPdnAsResource], [], [updatesTrackingArea]),
   ([forEmergencyRoom, releasesLocallyChosen], [maSession], [registersOverItsAccess])]

/-- After a local release made to request an emergency PDU session, the UE indicates the PDU session status: for an MA PDU session by a registration for mobility and periodic registration update over each access with user-plane resources, and by a normal and periodic tracking area updating when a PDN connection was one of its user-plane resources; for a single access PDU session by such a registration over its access. -/
abbrev tellsAfterLocalReleaseForEmergency : Rule (Step releasesForRoom) where
  sources := [⟨"24.501", "6.4.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase tellsAfterLocalReleaseForEmergencyCases
  demands x := x.done = true
  respected := { facts := [(forEmergencyRoom, true), (releasesLocallyChosen, true), (maSession, true)], deed := registersOverEach, done := true }
  broken := { facts := [(forEmergencyRoom, true), (releasesLocallyChosen, true), (maSession, true)], deed := registersOverEach, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsAfterLocalReleaseForEmergency.watch : Watch tellsAfterLocalReleaseForEmergency where read := fun es => onlyAbout (tellsAfterLocalReleaseForEmergencyCases.flatMap (·.2.2)) (ueSteps releasesForRoom .whole es)

def takesMaxWhenNotForwardedCases : List StepCase :=
  [([notForwardedFor maxSessions], [], [determinesMax plmnScope]),
   ([notForwardedFor snpnMaxSessions], [supportsCredentialsHolder, supportsEquivalentSnpns], [determinesMax snpnEntryScope]),
   ([notForwardedFor snpnMaxSessions, supportsCredentialsHolder], [], [determinesMax snpnSelectedScope]),
   ([notForwardedFor snpnMaxSessions, supportsEquivalentSnpns], [], [determinesMax snpnSelectedScope])]

/-- Told that its request was not forwarded because the maximum number of PDU sessions of the PLMN is reached, the UE takes this maximum as the number of its active PDU sessions; for that of the SNPN, likewise, for the entry of the current SNPN if it supports neither credentials from a credentials holder nor equivalent SNPNs, otherwise for the selected entry or the selected PLMN subscription. -/
abbrev takesMaxWhenNotForwarded : Rule (Step establishmentNotForwarded) where
  sources := [⟨"24.501", "6.4.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase takesMaxWhenNotForwardedCases
  demands x := x.done = true
  respected := { facts := [(notForwardedFor maxSessions, true)], deed := determinesMax plmnScope, done := true }
  broken := { facts := [(notForwardedFor maxSessions, true)], deed := determinesMax plmnScope, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def takesMaxWhenNotForwarded.watch : Watch takesMaxWhenNotForwarded where read := fun es => onlyAbout (takesMaxWhenNotForwardedCases.flatMap (·.2.2)) (ueSteps establishmentNotForwarded .whole es)

def clearsMaxAtSwitchOffCases : List StepCase :=
  [([], [], [clearsMax allPlmnScope, clearsMax allSnpnScope])]

/-- Switched off, the UE clears the maximum numbers of PDU sessions it determined for PLMNs and for SNPNs. -/
abbrev clearsMaxAtSwitchOff : Rule (Step estSwitchedOff) where
  sources := [⟨"24.501", "6.4.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase clearsMaxAtSwitchOffCases
  demands x := x.done = true
  respected := { facts := [], deed := clearsMax allPlmnScope, done := true }
  broken := { facts := [], deed := clearsMax allPlmnScope, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clearsMaxAtSwitchOff.watch : Watch clearsMaxAtSwitchOff where read := fun es => onlyAbout (clearsMaxAtSwitchOffCases.flatMap (·.2.2)) (ueSteps estSwitchedOff .whole es)

def clearsMaxWithUsimCases : List StepCase :=
  [([], [], [clearsMax allPlmnScope]),
   ([selectedPlmnUsim, supportsCredentialsHolder], [], [clearsMax subscriptionSnpnScope]),
   ([selectedPlmnUsim, supportsEquivalentSnpns], [], [clearsMax subscriptionSnpnScope])]

/-- When the USIM is removed, the UE clears the maximum numbers of PDU sessions it determined for PLMNs; when it is the USIM of the selected PLMN subscription of a UE supporting credentials from a credentials holder or equivalent SNPNs, also those of SNPNs associated with this subscription. -/
abbrev clearsMaxWithUsim : Rule (Step estUsimRemoved) where
  sources := [⟨"24.501", "6.4.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase clearsMaxWithUsimCases
  demands x := x.done = true
  respected := { facts := [], deed := clearsMax allPlmnScope, done := true }
  broken := { facts := [], deed := clearsMax allPlmnScope, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clearsMaxWithUsim.watch : Watch clearsMaxWithUsim where read := fun es => onlyAbout (clearsMaxWithUsimCases.flatMap (·.2.2)) (ueSteps estUsimRemoved .whole es)

def clearsMaxOnEntryUpdateCases : List StepCase :=
  [([entryOfCurrentSnpn], [supportsCredentialsHolder, supportsEquivalentSnpns], [clearsMax entrySnpnScope]),
   ([selectedEntry, supportsCredentialsHolder], [], [clearsMax selectedSnpnScope]),
   ([selectedEntry, supportsEquivalentSnpns], [], [clearsMax selectedSnpnScope])]

/-- When the entry for the current SNPN is updated, a UE supporting neither credentials from a credentials holder nor equivalent SNPNs clears the maximum numbers of PDU sessions of SNPNs associated with it; when the selected entry is updated, a UE supporting one of them clears those associated with the selected entry. -/
abbrev clearsMaxOnEntryUpdate : Rule (Step estEntryUpdated) where
  sources := [⟨"24.501", "6.4.1.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase clearsMaxOnEntryUpdateCases
  demands x := x.done = true
  respected := { facts := [(entryOfCurrentSnpn, true), (supportsCredentialsHolder, false), (supportsEquivalentSnpns, false)], deed := clearsMax entrySnpnScope, done := true }
  broken := { facts := [(entryOfCurrentSnpn, true), (supportsCredentialsHolder, false), (supportsEquivalentSnpns, false)], deed := clearsMax entrySnpnScope, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def clearsMaxOnEntryUpdate.watch : Watch clearsMaxOnEntryUpdate where read := fun es => onlyAbout (clearsMaxOnEntryUpdateCases.flatMap (·.2.2)) (ueSteps estEntryUpdated .whole es)

def mayClearMaxOnNewNetworkCases : List StepCase :=
  [([], [previousOnBoth], [clearsMax anyScope])]

/-- Registered with a new PLMN or SNPN, the UE may clear the maximum numbers of PDU sessions it determined, unless the previous PLMN or SNPN is registered over both accesses. -/
abbrev mayClearMaxOnNewNetwork : Rule (Step estNewNetwork) where
  sources := [⟨"24.501", "6.4.1.5"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayClearMaxOnNewNetworkCases
  demands x := x.done = true
  respected := { facts := [(previousOnBoth, false)], deed := clearsMax anyScope, done := true }
  broken := { facts := [(previousOnBoth, false)], deed := clearsMax anyScope, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayClearMaxOnNewNetwork.watch : Watch mayClearMaxOnNewNetwork where read := fun es => onlyAbout (mayClearMaxOnNewNetworkCases.flatMap (·.2.2)) (ueSteps estNewNetwork .whole es)

def mayReleaseForUserPlaneCases : List StepCase :=
  [([nbN1], [exceptionReportingSession], [releasesThisOne])]

/-- In NB-N1 mode at the maximum number of active user-plane resources, the UE may release PDU sessions with active user-plane resources, chosen as it likes, for the new request of upper layers, except one used for exception data reporting. -/
abbrev mayReleaseForUserPlane : Rule (Step wantsUserPlaneAtMax) where
  sources := [⟨"24.501", "6.4.1.5A"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayReleaseForUserPlaneCases
  demands x := x.done = true
  respected := { facts := [(nbN1, true), (exceptionReportingSession, false)], deed := releasesThisOne, done := true }
  broken := { facts := [(nbN1, true), (exceptionReportingSession, false)], deed := releasesThisOne, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayReleaseForUserPlane.watch : Watch mayReleaseForUserPlane where read := fun es => onlyAbout (mayReleaseForUserPlaneCases.flatMap (·.2.2)) (ueSteps wantsUserPlaneAtMax .whole es)

def keepsExceptionReportingSessionCases : List StepCase :=
  [([nbN1, exceptionReportingSession], [], [releasesThisOne])]

/-- It does not release the PDU session with active user-plane resources used for exception data reporting. -/
abbrev keepsExceptionReportingSession : Rule (Step wantsUserPlaneAtMax) where
  sources := [⟨"24.501", "6.4.1.5A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsExceptionReportingSessionCases
  demands x := x.done = false
  respected := { facts := [(nbN1, true), (exceptionReportingSession, true)], deed := releasesThisOne, done := false }
  broken := { facts := [(nbN1, true), (exceptionReportingSession, true)], deed := releasesThisOne, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsExceptionReportingSession.watch : Watch keepsExceptionReportingSession where read := fun es => onlyAbout (keepsExceptionReportingSessionCases.flatMap (·.2.2)) (ueSteps wantsUserPlaneAtMax .whole es)

def releasesForExceptionReportingCases : List StepCase :=
  [([nbN1, exceptionReportingAsked], [], [releasesOne])]

/-- When upper layers ask user-plane resources for exception data reporting at that maximum, the UE releases a PDU session with user-plane resources, chosen as it likes. -/
abbrev releasesForExceptionReporting : Rule (Step wantsUserPlaneAtMax) where
  sources := [⟨"24.501", "6.4.1.5A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesForExceptionReportingCases
  demands x := x.done = true
  respected := { facts := [(nbN1, true), (exceptionReportingAsked, true)], deed := releasesOne, done := true }
  broken := { facts := [(nbN1, true), (exceptionReportingAsked, true)], deed := releasesOne, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesForExceptionReporting.watch : Watch releasesForExceptionReporting where read := fun es => onlyAbout (releasesForExceptionReportingCases.flatMap (·.2.2)) (ueSteps wantsUserPlaneAtMax .whole es)

def releasesForUserPlaneBySignallingCases : List StepCase :=
  [([nbN1, forUserPlaneRoom], [], [releasesBySignalling])]

/-- A PDU session released in NB-N1 mode to make room for user-plane resources is released by explicit 5GSM signalling, not locally. -/
abbrev releasesForUserPlaneBySignalling : Rule (Step releasesForRoom) where
  sources := [⟨"24.501", "6.4.1.5A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase releasesForUserPlaneBySignallingCases
  demands x := x.done = true
  respected := { facts := [(nbN1, true), (forUserPlaneRoom, true)], deed := releasesBySignalling, done := true }
  broken := { facts := [(nbN1, true), (forUserPlaneRoom, true)], deed := releasesBySignalling, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def releasesForUserPlaneBySignalling.watch : Watch releasesForUserPlaneBySignalling where read := fun es => onlyAbout (releasesForUserPlaneBySignallingCases.flatMap (·.2.2)) (ueSteps releasesForRoom .whole es)

def noLocalReleaseForUserPlaneCases : List StepCase :=
  [([nbN1, forUserPlaneRoom], [], [releasesLocally])]

/-- It is not released locally. -/
abbrev noLocalReleaseForUserPlane : Rule (Step releasesForRoom) where
  sources := [⟨"24.501", "6.4.1.5A"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noLocalReleaseForUserPlaneCases
  demands x := x.done = false
  respected := { facts := [(nbN1, true), (forUserPlaneRoom, true)], deed := releasesLocally, done := false }
  broken := { facts := [(nbN1, true), (forUserPlaneRoom, true)], deed := releasesLocally, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noLocalReleaseForUserPlane.watch : Watch noLocalReleaseForUserPlane where read := fun es => onlyAbout (noLocalReleaseForUserPlaneCases.flatMap (·.2.2)) (ueSteps releasesForRoom .whole es)

end FiveG.Nas
