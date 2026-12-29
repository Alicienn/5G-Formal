import FiveG.Nas.Reading

/-! Emergency PDU sessions of a UE that is not allowed where it is, forbidden TAIs from a satellite NG-RAN, and the EAP message (24.501 5.6.1.4.1, 5.6.1.5, 8.2.17, 8.2.18). -/
namespace FiveG.Nas

/-- If the UE is not allowed to access the TA due to regional subscription restrictions or access restrictions, or the cell due to CAG restrictions, but has an emergency PDU session, the AMF may accept SERVICE REQUEST. -/
abbrev mayAcceptInEmergency : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩]
  strength := .may
  actors := ["AMF", "network"]
  applies x := x.isNot asksControlPlane ∧ x.is hasEmergency ∧ (x.is taNotAllowed ∨ x.is cellNotAllowed) ∧ x.concerns [comesToSend serviceAcceptName]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, false), (hasEmergency, true), (taNotAllowed, true)], deed := comesToSend serviceAcceptName, done := true }
  broken := { facts := [(asksControlPlane, false), (hasEmergency, true), (taNotAllowed, true)], deed := comesToSend serviceAcceptName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayAcceptInEmergency.watch : Watch mayAcceptInEmergency where read := fun es => onlyAbout [comesToSend serviceAcceptName] (networkSteps getsServiceRequest .whole es)

/-- If the UE has an emergency PDU session associated with 3GPP access and sent SERVICE REQUEST via a CAG cell none of whose CAG-IDs is authorized, or via a non-CAG cell while its subscription only allows CAG cells, the network accepts SERVICE REQUEST. -/
abbrev acceptsInEmergency : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot asksControlPlane ∧ x.is emergencyOver3gpp ∧ x.is cellNotAllowed ∧ x.concerns [comesToSend serviceAcceptName]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, false), (emergencyOver3gpp, true), (cellNotAllowed, true)], deed := comesToSend serviceAcceptName, done := true }
  broken := { facts := [(asksControlPlane, false), (emergencyOver3gpp, true), (cellNotAllowed, true)], deed := comesToSend serviceAcceptName, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acceptsInEmergency.watch : Watch acceptsInEmergency where read := fun es => onlyAbout [comesToSend serviceAcceptName] (networkSteps getsServiceRequest .whole es)

/-- When it accepts, the AMF indicates to the SMF to perform a local release of all non-emergency PDU sessions, only of those associated with 3GPP access if it is due to CAG restrictions. -/
abbrev dropsOtherSessions : Rule (Step getsServiceRequest .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot asksControlPlane ∧ x.is hasEmergency ∧ ¬ x.is cannotAccept ∧ x.isNot emergencySession ∧ (x.is taNotAllowed ∨ x.is cellNotAllowed ∧ x.is (sessionOn .gpp)) ∧ x.concerns [asksSmfRelease]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, false), (hasEmergency, true), (emergencySession, false), (taNotAllowed, true)], deed := asksSmfRelease, done := true }
  broken := { facts := [(asksControlPlane, false), (hasEmergency, true), (emergencySession, false), (taNotAllowed, true)], deed := asksSmfRelease, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsOtherSessions.watch : Watch dropsOtherSessions where read := fun es => onlyAbout [asksSmfRelease] (networkSteps getsServiceRequest .session es)

/-- The AMF does not indicate to the SMF to release the emergency PDU session, and the network does not release it. -/
abbrev keepsEmergencySession : Rule (Step getsServiceRequest .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot asksControlPlane ∧ x.is hasEmergency ∧ ¬ x.is cannotAccept ∧ x.is emergencySession ∧ (x.is taNotAllowed ∨ x.is cellNotAllowed) ∧ x.isNot requestInactive ∧ x.concerns [asksSmfRelease, releases]
  demands x := x.done = false
  respected := { facts := [(asksControlPlane, false), (hasEmergency, true), (emergencySession, true), (taNotAllowed, true), (requestInactive, false)], deed := asksSmfRelease, done := false }
  broken := { facts := [(asksControlPlane, false), (hasEmergency, true), (emergencySession, true), (taNotAllowed, true), (requestInactive, false)], deed := asksSmfRelease, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsEmergencySession.watch : Watch keepsEmergencySession where read := fun es => onlyAbout [asksSmfRelease, releases] (networkSteps getsServiceRequest .session es)

/-- If this is due to CAG restrictions, the PDU sessions associated with non-3GPP access are not released. -/
abbrev keepsNon3gppSessions : Rule (Step getsServiceRequest .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot asksControlPlane ∧ x.is hasEmergency ∧ ¬ x.is cannotAccept ∧ x.is cellNotAllowed ∧ x.isNot taNotAllowed ∧ x.is (sessionOn .non) ∧ x.isNot (sessionOn .gpp) ∧ x.is (over .gpp) ∧ x.concerns [asksSmfRelease, releases]
  demands x := x.done = false
  respected := { facts := [(asksControlPlane, false), (hasEmergency, true), (cellNotAllowed, true), (taNotAllowed, false), (sessionOn .non, true), (sessionOn .gpp, false), (over .gpp, true)], deed := asksSmfRelease, done := false }
  broken := { facts := [(asksControlPlane, false), (hasEmergency, true), (cellNotAllowed, true), (taNotAllowed, false), (sessionOn .non, true), (sessionOn .gpp, false), (over .gpp, true)], deed := asksSmfRelease, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsNon3gppSessions.watch : Watch keepsNon3gppSessions where read := fun es => onlyAbout [asksSmfRelease, releases] (networkSteps getsServiceRequest .session es)

/-- If the AMF indicated to the SMF to release all these non-emergency PDU sessions, the network behaves as if the UE is registered for emergency services. -/
abbrev treatsAsEmergency : Rule (Step getsServiceRequest) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot asksControlPlane ∧ x.is hasEmergency ∧ ¬ x.is cannotAccept ∧ (x.is taNotAllowed ∨ x.is cellNotAllowed) ∧ x.concerns [performs emergencyTreatment]
  demands x := x.done = true
  respected := { facts := [(asksControlPlane, false), (hasEmergency, true), (taNotAllowed, true)], deed := performs emergencyTreatment, done := true }
  broken := { facts := [(asksControlPlane, false), (hasEmergency, true), (taNotAllowed, true)], deed := performs emergencyTreatment, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def treatsAsEmergency.watch : Watch treatsAsEmergency where read := fun es => onlyAbout [performs emergencyTreatment] (networkSteps getsServiceRequest .whole es)

/-- The AMF informs the UE of the release of these non-emergency PDU sessions with the PDU session status IE in SERVICE ACCEPT. -/
abbrev informsOfDropped : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ x.isNot asksControlPlane ∧ x.is hasEmergency ∧ (x.is taNotAllowed ∨ x.is cellNotAllowed) ∧ x.concerns [includes 0x50]
  demands x := x.done = true
  respected := { facts := [(serviceRefused, false), (asksControlPlane, false), (hasEmergency, true), (taNotAllowed, true)], deed := includes 0x50, done := true }
  broken := { facts := [(serviceRefused, false), (asksControlPlane, false), (hasEmergency, true), (taNotAllowed, true)], deed := includes 0x50, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def informsOfDropped.watch : Watch informsOfDropped where read := fun es => onlyAbout [includes 0x50] (networkSteps answersService .whole es)

/-- This IE does not indicate as active the PDU sessions released. -/
abbrev droppedInactive : Rule (Step answersService .session) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot serviceRefused ∧ x.isNot asksControlPlane ∧ x.is hasEmergency ∧ x.isNot emergencySession ∧ (x.is taNotAllowed ∨ x.is cellNotAllowed ∧ x.is (sessionOn .gpp)) ∧ x.concerns [saysActive]
  demands x := x.done = false
  respected := { facts := [(serviceRefused, false), (asksControlPlane, false), (hasEmergency, true), (emergencySession, false), (taNotAllowed, true)], deed := saysActive, done := false }
  broken := { facts := [(serviceRefused, false), (asksControlPlane, false), (hasEmergency, true), (emergencySession, false), (taNotAllowed, true)], deed := saysActive, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def droppedInactive.watch : Watch droppedInactive where read := fun es => onlyAbout [saysActive] (networkSteps answersService .session es)

/-- If the AMF received several TAIs from the satellite NG-RAN and determines that some of them but not all, for SERVICE ACCEPT, or all of them, for SERVICE REJECT, are forbidden for roaming or for regional provision of service, it includes the forbidden TAIs in the IE of the list for roaming, in that of the list for regional provision of service, or in both. -/
abbrev givesForbiddenTais : Rule (Step answersService) where
  sources := [⟨"24.501", "5.6.1.4.1"⟩, ⟨"24.501", "5.6.1.5"⟩, ⟨"24.501", "8.2.17.8"⟩, ⟨"24.501", "8.2.17.9"⟩, ⟨"24.501", "8.2.18.10"⟩, ⟨"24.501", "8.2.18.11"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is satelliteAccess ∧ (x.is serviceRefused ∧ x.is allTaisForbidden ∨ x.isNot serviceRefused ∧ x.isNot allTaisForbidden) ∧ ∃ p ∈ [(roamingTaisForbidden, 0x1d), (regionalTaisForbidden, 0x1e)], x.is p.1 ∧ x.deed = includes p.2
  demands x := x.done = true
  respected := { facts := [(satelliteAccess, true), (serviceRefused, false), (allTaisForbidden, false), (regionalTaisForbidden, true)], deed := includes 0x1e, done := true }
  broken := { facts := [(satelliteAccess, true), (serviceRefused, false), (allTaisForbidden, false), (regionalTaisForbidden, true)], deed := includes 0x1e, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesForbiddenTais.watch : Watch givesForbiddenTais where read := fun es => onlyAbout [includes 0x1d, includes 0x1e] (networkSteps answersService .whole es)

/-- The two IEs with forbidden TAIs are included only if the message is sent via satellite NG-RAN access. -/
abbrev forbiddenTaisViaSatellite : Rule (Step answersService) where
  sources := [⟨"24.501", "8.2.17.8"⟩, ⟨"24.501", "8.2.17.9"⟩, ⟨"24.501", "8.2.18.10"⟩, ⟨"24.501", "8.2.18.11"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.isNot satelliteAccess ∧ x.concerns [includes 0x1d, includes 0x1e]
  demands x := x.done = false
  respected := { facts := [(satelliteAccess, false)], deed := includes 0x1d, done := false }
  broken := { facts := [(satelliteAccess, false)], deed := includes 0x1d, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forbiddenTaisViaSatellite.watch : Watch forbiddenTaisViaSatellite where read := fun es => onlyAbout [includes 0x1d, includes 0x1e] (networkSteps answersService .whole es)

/-- The EAP message IE is included in SERVICE REJECT, or in SERVICE ACCEPT to a UE registered for emergency services, if the message is used to convey an EAP-failure message. -/
abbrev conveysEap : Rule (Step answersService) where
  sources := [⟨"24.501", "8.2.17.5"⟩, ⟨"24.501", "8.2.18.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := x.is conveysEapFailure ∧ (x.is serviceRefused ∨ x.is registeredForEmergency) ∧ x.concerns [includes 0x78]
  demands x := x.done = true
  respected := { facts := [(conveysEapFailure, true), (serviceRefused, true)], deed := includes 0x78, done := true }
  broken := { facts := [(conveysEapFailure, true), (serviceRefused, true)], deed := includes 0x78, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def conveysEap.watch : Watch conveysEap where read := fun es => onlyAbout [includes 0x78] (networkSteps answersService .whole es)

/-- The EAP message IE is not included when there is no EAP-failure message to convey, nor in SERVICE ACCEPT to a UE that is not registered for emergency services. -/
abbrev noOtherEap : Rule (Step answersService) where
  sources := [⟨"24.501", "8.2.17.5"⟩, ⟨"24.501", "8.2.18.4"⟩]
  strength := .must
  actors := ["AMF", "network"]
  applies x := (x.isNot conveysEapFailure ∨ x.isNot serviceRefused ∧ x.isNot registeredForEmergency) ∧ x.concerns [includes 0x78]
  demands x := x.done = false
  respected := { facts := [(conveysEapFailure, false)], deed := includes 0x78, done := false }
  broken := { facts := [(conveysEapFailure, false)], deed := includes 0x78, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noOtherEap.watch : Watch noOtherEap where read := fun es => onlyAbout [includes 0x78] (networkSteps answersService .whole es)

end FiveG.Nas
