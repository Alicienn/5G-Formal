import FiveG.Nas.General.Vocabulary

/-! UE parameters update, ATSSS and wireline access (24.501 4.11, 4.12, 4.13) -/
namespace FiveG.Nas

def updatesParametersByNasCases : List StepCase :=
  [([], [], [updatesByDlTransport]),
   ([inPlmnUpdate], [], [updatesPlmnParameters]),
   ([snpnMode], [], [updatesSnpnParameters])]

/-- The network sends parameter updates by the downlink NAS transport; a PLMN may update the routing indicator on the USIM and the default configured NSSAI and disaster roaming information in the ME; an SNPN the routing indicator on the USIM it registered with, and the routing indicator and default configured NSSAI in the ME. -/
abbrev updatesParametersByNas : Rule (Step nwUpdatesUeParameters) where
  sources := [⟨"24.501", "4.11"⟩]
  strength := .must
  actors := ["network"]
  applies x := x.inCase updatesParametersByNasCases
  demands x := x.done = true
  respected := { facts := [], deed := updatesByDlTransport, done := true }
  broken := { facts := [], deed := updatesByDlTransport, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def updatesParametersByNas.watch : Watch updatesParametersByNas where read := fun es => onlyAbout (updatesParametersByNasCases.flatMap (·.2.2)) (networkSteps nwUpdatesUeParameters .whole es)

def acksParametersCases : List StepCase :=
  [([], [], [acksByUlTransport])]

/-- The ME acknowledges a successful update by the uplink NAS transport. -/
abbrev acksParameters : Rule (Step ueAcksParameters) where
  sources := [⟨"24.501", "4.11"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase acksParametersCases
  demands x := x.done = true
  respected := { facts := [], deed := acksByUlTransport, done := true }
  broken := { facts := [], deed := acksByUlTransport, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def acksParameters.watch : Watch acksParameters where read := fun es => onlyAbout (acksParametersCases.flatMap (·.2.2)) (ueSteps ueAcksParameters .whole es)

def atsssByMaSessionCases : List StepCase :=
  [([], [], [managesMaAs24193])]

/-- An MA PDU session is managed by the PDU session procedures and 24.193. -/
abbrev atsssByMaSession : Rule (Step ueWantsMaSession) where
  sources := [⟨"24.501", "4.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase atsssByMaSessionCases
  demands x := x.done = true
  respected := { facts := [], deed := managesMaAs24193, done := true }
  broken := { facts := [], deed := managesMaAs24193, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def atsssByMaSession.watch : Watch atsssByMaSession where read := fun es => onlyAbout (atsssByMaSessionCases.flatMap (·.2.2)) (ueSteps ueWantsMaSession .whole es)

def noMaWithCiotCases : List StepCase :=
  [([usesCiot], [], [asksMaSession])]

/-- No MA PDU session with CIoT 5GS optimizations. -/
abbrev noMaWithCiot : Rule (Step ueWantsMaSession) where
  sources := [⟨"24.501", "4.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noMaWithCiotCases
  demands x := x.done = false
  respected := { facts := [(usesCiot, true)], deed := asksMaSession, done := false }
  broken := { facts := [(usesCiot, true)], deed := asksMaSession, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noMaWithCiot.watch : Watch noMaWithCiot where read := fun es => onlyAbout (noMaWithCiotCases.flatMap (·.2.2)) (ueSteps ueWantsMaSession .whole es)

def rgFollowsUeDemandsCases : List StepCase :=
  [([], [rgOverWireline], [rgAppliesUe3gpp]),
   ([rgOverWireline], [], [rgAppliesUeNon3gpp]),
   ([rgOverWireline, rgSessionsGone], [], [rgKeepsN1Wireline]),
   ([rgBothSamePlmn], [], [rgOneAmf])]

/-- A 5G-RG also meets the demands on a UE of the same access, its own winning; over wireline it keeps the N1 NAS signalling connection when its sessions there are gone; connected to one 5GCN over both accesses it has a single AMF. -/
abbrev rgFollowsUeDemands : Rule (Step rgOverAccess) where
  sources := [⟨"24.501", "4.13"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgFollowsUeDemandsCases
  demands x := x.done = true
  respected := { facts := [(rgOverWireline, false)], deed := rgAppliesUe3gpp, done := true }
  broken := { facts := [(rgOverWireline, false)], deed := rgAppliesUe3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgFollowsUeDemands.watch : Watch rgFollowsUeDemands where read := fun es => onlyAbout (rgFollowsUeDemandsCases.flatMap (·.2.2)) (ueSteps rgOverAccess .whole es)

def wagfFollowsUeDemandsCases : List StepCase :=
  [([], [], [wagfAppliesUeNon3gpp]),
   ([forN5gc, wagfRegistered], [wagfHasSession], [wagfAsksSession])]

/-- A W-AGF acting for an FN-RG or N5GC device also meets the demands on a UE over non-3GPP access, its own winning, and asks a PDU session for an N5GC device upon registration. -/
abbrev wagfFollowsUeDemands : Rule (Step wagfActs) where
  sources := [⟨"24.501", "4.13"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.inCase wagfFollowsUeDemandsCases
  demands x := x.done = true
  respected := { facts := [], deed := wagfAppliesUeNon3gpp, done := true }
  broken := { facts := [], deed := wagfAppliesUeNon3gpp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfFollowsUeDemands.watch : Watch wagfFollowsUeDemands where read := fun es => onlyAbout (wagfFollowsUeDemandsCases.flatMap (·.2.2)) (networkSteps wagfActs .whole es)

def wagfLimitsCases : List StepCase :=
  [([wagfHasSession, forN5gc], [], [twifSecondSession]),
   ([wagfHasSession], [], [wagfSessionAuth])]

/-- One PDU session per N5GC device, and no PDU session authentication and authorization for a session of a W-AGF. -/
abbrev wagfLimits : Rule (Step wagfActs) where
  sources := [⟨"24.501", "4.13"⟩]
  strength := .must
  actors := ["W-AGF"]
  applies x := x.inCase wagfLimitsCases
  demands x := x.done = false
  respected := { facts := [(wagfHasSession, true), (forN5gc, true)], deed := twifSecondSession, done := false }
  broken := { facts := [(wagfHasSession, true), (forN5gc, true)], deed := twifSecondSession, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def wagfLimits.watch : Watch wagfLimits where read := fun es => onlyAbout (wagfLimitsCases.flatMap (·.2.2)) (networkSteps wagfActs .whole es)

def rgForDevicesCases : List StepCase :=
  [([forAun3, aun3Registered], [rgHasDeviceSession], [rgAsksDeviceSession]),
   ([], [forAun3, rgHasDeviceSession], [rgAsksDeviceSession])]

/-- A 5G-RG asks the PDU session of an AUN3 device upon its registration, and the one shared by a connectivity group of NAUN3 devices. -/
abbrev rgForDevices : Rule (Step rgActsForAun3) where
  sources := [⟨"24.501", "4.13"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgForDevicesCases
  demands x := x.done = true
  respected := { facts := [(forAun3, true), (aun3Registered, true), (rgHasDeviceSession, false)], deed := rgAsksDeviceSession, done := true }
  broken := { facts := [(forAun3, true), (aun3Registered, true), (rgHasDeviceSession, false)], deed := rgAsksDeviceSession, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgForDevices.watch : Watch rgForDevices where read := fun es => onlyAbout (rgForDevicesCases.flatMap (·.2.2)) (ueSteps rgActsForAun3 .whole es)

def rgDeviceLimitsCases : List StepCase :=
  [([forAun3], [rgWirelineUp], [rgRegistersAun3]),
   ([forAun3], [], [rgRequestedNssaiAun3]),
   ([rgHasDeviceSession], [], [rgSecondDeviceSession])]

/-- A 5G-RG not registered and connected over wireline registers no AUN3 device; it puts no requested NSSAI in a registration for an AUN3 device; one PDU session per AUN3 device or connectivity group. -/
abbrev rgDeviceLimits : Rule (Step rgActsForAun3) where
  sources := [⟨"24.501", "4.13"⟩]
  strength := .must
  actors := ["5G-RG"]
  applies x := x.inCase rgDeviceLimitsCases
  demands x := x.done = false
  respected := { facts := [(forAun3, true), (rgWirelineUp, false)], deed := rgRegistersAun3, done := false }
  broken := { facts := [(forAun3, true), (rgWirelineUp, false)], deed := rgRegistersAun3, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgDeviceLimits.watch : Watch rgDeviceLimits where read := fun es => onlyAbout (rgDeviceLimitsCases.flatMap (·.2.2)) (ueSteps rgActsForAun3 .whole es)

def rgClassmarkCases : List StepCase :=
  [([], [], [classmarkNoAndsp, classmarkNoUrspReport])]

/-- A 5G-RG, or a W-AGF for an FN-RG, indicates in the UE policy classmark IE that ANDSP and reporting of URSP rule enforcement are not supported. -/
abbrev rgClassmark : Rule (Step rgStateIndication) where
  sources := [⟨"24.501", "4.13"⟩]
  strength := .must
  actors := ["5G-RG", "W-AGF"]
  applies x := x.inCase rgClassmarkCases
  demands x := x.done = true
  respected := { facts := [], deed := classmarkNoAndsp, done := true }
  broken := { facts := [], deed := classmarkNoAndsp, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def rgClassmark.watch : Watch rgClassmark where read := fun es => onlyAbout (rgClassmarkCases.flatMap (·.2.2)) (ueSteps rgStateIndication .whole es)

def mayGiveN3qaiCases : List StepCase :=
  [([], [], [providesN3qai])]

/-- The network may give the N3QAI of a QoS flow at establishment or modification, to a 5G-RG or to a UE that supports it, a PEGC for one. -/
abbrev mayGiveN3qai : Rule (Step nwSetsUpQosFlow) where
  sources := [⟨"24.501", "4.13"⟩, ⟨"24.501", "4.26"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveN3qaiCases
  demands x := x.done = true
  respected := { facts := [], deed := providesN3qai, done := true }
  broken := { facts := [], deed := providesN3qai, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveN3qai.watch : Watch mayGiveN3qai where read := fun es => onlyAbout (mayGiveN3qaiCases.flatMap (·.2.2)) (networkSteps nwSetsUpQosFlow .whole es)

def dropsOrphanAun3Cases : List StepCase :=
  [([], [], [deregistersAun3Locally])]

/-- Told that no 5G-RG is on the wireline of an AUN3 device, the AMF de-registers it locally. -/
abbrev dropsOrphanAun3 : Rule (Step amfNoRgForAun3) where
  sources := [⟨"24.501", "4.13"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase dropsOrphanAun3Cases
  demands x := x.done = true
  respected := { facts := [], deed := deregistersAun3Locally, done := true }
  broken := { facts := [], deed := deregistersAun3Locally, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def dropsOrphanAun3.watch : Watch dropsOrphanAun3 where read := fun es => onlyAbout (dropsOrphanAun3Cases.flatMap (·.2.2)) (networkSteps amfNoRgForAun3 .whole es)

end FiveG.Nas
