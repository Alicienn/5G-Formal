import FiveG.Nas.General.Vocabulary

/-! Time synchronization, RACS, NB-N1 and WB-N1 timers, AKMA and UAV (24.501 4.15 to 4.22) -/
namespace FiveG.Nas

def forwardsTimingCases : List StepCase :=
  [([gets5gClock], [], [forwardsClockToDstt]),
   ([gptpFromSession], [], [forwardsGptpToDstt]),
   ([gptpFromDstt], [], [forwardsGptpToSession])]

/-- The UE forwards the 5G internal system clock to its DS-TTs and relays (g)PTP messages between a PDU session and its DS-TT both ways. -/
abbrev forwardsTiming : Rule (Step ueForwardsTiming) where
  sources := [⟨"24.501", "4.15.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forwardsTimingCases
  demands x := x.done = true
  respected := { facts := [(gets5gClock, true)], deed := forwardsClockToDstt, done := true }
  broken := { facts := [(gets5gClock, true)], deed := forwardsClockToDstt, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardsTiming.watch : Watch forwardsTiming where read := fun es => onlyAbout (forwardsTimingCases.flatMap (·.2.2)) (ueSteps ueForwardsTiming .whole es)

def noTscToEpsCases : List StepCase :=
  [([], [], [tscToEps])]

/-- No interworking with EPS for a PDU session of time synchronization or TSC. -/
abbrev noTscToEps : Rule (Step ueTscSession) where
  sources := [⟨"24.501", "4.15.1"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noTscToEpsCases
  demands x := x.done = false
  respected := { facts := [], deed := tscToEps, done := false }
  broken := { facts := [], deed := tscToEps, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noTscToEps.watch : Watch noTscToEps where read := fun es => onlyAbout (noTscToEpsCases.flatMap (·.2.2)) (ueSteps ueTscSession .whole es)

def givesPortInformationCases : List StepCase :=
  [([], [], [indicatesPmicSupport]),
   ([ethernetSession], [], [givesDsttMac]),
   ([residenceKnown], [], [givesResidenceTime])]

/-- Asking for a PDU session, a UE supporting port management information containers says so and gives a container, the DS-TT port MAC address for an Ethernet session, and the residence time if known. -/
abbrev givesPortInformation : Rule (Step ueAsksTscSession) where
  sources := [⟨"24.501", "4.15.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesPortInformationCases
  demands x := x.done = true
  respected := { facts := [], deed := indicatesPmicSupport, done := true }
  broken := { facts := [], deed := indicatesPmicSupport, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesPortInformation.watch : Watch givesPortInformation where read := fun es => onlyAbout (givesPortInformationCases.flatMap (·.2.2)) (ueSteps ueAsksTscSession .whole es)

def forwardsPmicCases : List StepCase :=
  [([], [], [forwardsPmicToDstt])]

/-- The UE forwards a port management information container from the network to the DS-TT. -/
abbrev forwardsPmic : Rule (Step ueGetsPmic) where
  sources := [⟨"24.501", "4.15.4"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase forwardsPmicCases
  demands x := x.done = true
  respected := { facts := [], deed := forwardsPmicToDstt, done := true }
  broken := { facts := [], deed := forwardsPmicToDstt, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def forwardsPmic.watch : Watch forwardsPmic where read := fun es => onlyAbout (forwardsPmicCases.flatMap (·.2.2)) (ueSteps ueGetsPmic .whole es)

def smfHandlesPmicCases : List StepCase :=
  [([], [], [smfPmicAs23502])]

/-- The SMF handles a port management information container from the UE as 23.502 says. -/
abbrev smfHandlesPmic : Rule (Step smfGetsPmic) where
  sources := [⟨"24.501", "4.15.4"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfHandlesPmicCases
  demands x := x.done = true
  respected := { facts := [], deed := smfPmicAs23502, done := true }
  broken := { facts := [], deed := smfPmicAs23502, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfHandlesPmic.watch : Watch smfHandlesPmic where read := fun es => onlyAbout (smfHandlesPmicCases.flatMap (·.2.2)) (networkSteps smfGetsPmic .whole es)

def racsInRequestCases : List StepCase :=
  [([], [racsN1Nb], [racsBitSet]),
   ([racsInitial, racsIdKnown], [racsN1Nb], [racsGivesId]),
   ([racsNewTa, racsIdKnown], [racsN1Nb], [racsGivesId]),
   ([racsBothKinds], [racsN1Nb], [racsPrefersNetworkId]),
   ([racsConfigChanged], [racsN1Nb], [racsUpdates]),
   ([racsConfigChanged, racsIdKnown], [racsN1Nb], [racsGivesId])]

/-- A UE supporting RACS sets the RACS bit; at initial registration, at a registration for a new TA, or after a change of radio configuration it gives its applicable UE radio capability ID, the network-assigned one if both kinds apply; a change of radio configuration makes it register with the NG-RAN-RCU bit set. -/
abbrev racsInRequest : Rule (Step ueUsesRacs) where
  sources := [⟨"24.501", "4.16"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase racsInRequestCases
  demands x := x.done = true
  respected := { facts := [(racsN1Nb, false)], deed := racsBitSet, done := true }
  broken := { facts := [(racsN1Nb, false)], deed := racsBitSet, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def racsInRequest.watch : Watch racsInRequest where read := fun es => onlyAbout (racsInRequestCases.flatMap (·.2.2)) (ueSteps ueUsesRacs .whole es)

def noRacsInNbOrNon3gppCases : List StepCase :=
  [([racsN1Nb], [], [racsUsesRacs])]

/-- No RACS in NB-N1 mode nor over non-3GPP access. -/
abbrev noRacsInNbOrNon3gpp : Rule (Step ueUsesRacs) where
  sources := [⟨"24.501", "4.16"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRacsInNbOrNon3gppCases
  demands x := x.done = false
  respected := { facts := [(racsN1Nb, true)], deed := racsUsesRacs, done := false }
  broken := { facts := [(racsN1Nb, true)], deed := racsUsesRacs, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRacsInNbOrNon3gpp.watch : Watch noRacsInNbOrNon3gpp where read := fun es => onlyAbout (noRacsInNbOrNon3gppCases.flatMap (·.2.2)) (ueSteps ueUsesRacs .whole es)

def storesRacsIdCases : List StepCase :=
  [([], [], [racsStoresId, racsKeeps16])]

/-- The UE stores a network-assigned UE radio capability ID with the serving network and its radio configuration, and can keep at least the last 16. -/
abbrev storesRacsId : Rule (Step ueGetsRacsId) where
  sources := [⟨"24.501", "4.16"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase storesRacsIdCases
  demands x := x.done = true
  respected := { facts := [], deed := racsStoresId, done := true }
  broken := { facts := [], deed := racsStoresId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesRacsId.watch : Watch storesRacsId where read := fun es => onlyAbout (storesRacsIdCases.flatMap (·.2.2)) (ueSteps ueGetsRacsId .whole es)

def noRacsIdInEquivalentsCases : List StepCase :=
  [([], [], [racsUsesForeignId])]

/-- A network-assigned UE radio capability ID is not used in networks equivalent to the one that assigned it. -/
abbrev noRacsIdInEquivalents : Rule (Step ueInEquivalentRacs) where
  sources := [⟨"24.501", "4.16"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRacsIdInEquivalentsCases
  demands x := x.done = false
  respected := { facts := [], deed := racsUsesForeignId, done := false }
  broken := { facts := [], deed := racsUsesForeignId, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRacsIdInEquivalents.watch : Watch noRacsIdInEquivalents where read := fun es => onlyAbout (noRacsIdInEquivalentsCases.flatMap (·.2.2)) (ueSteps ueInEquivalentRacs .whole es)

def deletesRacsIdsCases : List StepCase :=
  [([], [], [racsDeletesNetworkIds]),
   ([manufacturerIdKnown], [], [racsGivesManufacturerId])]

/-- On the deletion indication, the UE deletes its network-assigned IDs for the serving network and registers for mobility updating with its manufacturer-assigned ID if it has one. -/
abbrev deletesRacsIds : Rule (Step ueGetsRacsDeletion) where
  sources := [⟨"24.501", "4.16"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase deletesRacsIdsCases
  demands x := x.done = true
  respected := { facts := [], deed := racsDeletesNetworkIds, done := true }
  broken := { facts := [], deed := racsDeletesNetworkIds, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def deletesRacsIds.watch : Watch deletesRacsIds where read := fun es => onlyAbout (deletesRacsIdsCases.flatMap (·.2.2)) (ueSteps ueGetsRacsDeletion .whole es)

def mayRacsNetworkCases : List StepCase :=
  [([], [], [racsAssignsId]),
   ([], [], [racsAsksDeletion]),
   ([], [], [racsAsksPei])]

/-- The network may assign a UE radio capability ID, ask for deletion of the network-assigned ones, and ask for the PEI by IDENTITY REQUEST. -/
abbrev mayRacsNetwork : Rule (Step nwUsesRacs) where
  sources := [⟨"24.501", "4.16"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase mayRacsNetworkCases
  demands x := x.done = true
  respected := { facts := [], deed := racsAssignsId, done := true }
  broken := { facts := [], deed := racsAssignsId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayRacsNetwork.watch : Watch mayRacsNetwork where read := fun es => onlyAbout (mayRacsNetworkCases.flatMap (·.2.2)) (networkSteps nwUsesRacs .whole es)

def nasTimerValuesCases : List StepCase :=
  [([timerOfUeMm, usingNbN1], [], [timerPlus240Ue]),
   ([timerOfUeSm, usingNbN1], [], [timerPlus180Ue]),
   ([timerOfUeMm, ceModeBUnrestricted], [ceModeBNotYetFree, usingNbN1], [timerCeUeMm]),
   ([timerOfUeSm, ceModeBUnrestricted], [ceModeBNotYetFree, usingNbN1], [timerCeUeSm])]

/-- In NB-N1 mode, a UE timer takes the value of table 10.2.1 plus 240 s, or of table 10.3.1 plus 180 s; in WB-N1 mode with CE mode B supported and unrestricted and a usage setting not voice centric, the WB-N1/CE value of the table. -/
abbrev nasTimerValues : Rule (Step nasTimerStarts) where
  sources := [⟨"24.501", "4.17"⟩, ⟨"24.501", "4.18"⟩, ⟨"24.501", "4.19"⟩, ⟨"24.501", "4.20"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase nasTimerValuesCases
  demands x := x.done = true
  respected := { facts := [(timerOfUeMm, true), (usingNbN1, true)], deed := timerPlus240Ue, done := true }
  broken := { facts := [(timerOfUeMm, true), (usingNbN1, true)], deed := timerPlus240Ue, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nasTimerValues.watch : Watch nasTimerValues where read := fun es => onlyAbout (nasTimerValuesCases.flatMap (·.2.2)) (ueSteps nasTimerStarts .whole es)

def nwTimerValuesCases : List StepCase :=
  [([timerOfAmf, usingNbN1], [], [timerPlus240Amf]),
   ([timerOfSmf, usingNbN1], [], [timerPlus180Smf]),
   ([timerOfAmf, ceModeBUnrestricted], [usingNbN1], [timerCeAmf]),
   ([timerOfSmf, extendedTimerIndicated], [usingNbN1], [timerCeSmf])]

/-- With a UE in NB-N1 mode, the AMF takes the value of table 10.2.2 plus 240 s and the SMF that of table 10.3.2 plus 180 s; with a UE in WB-N1 mode with CE mode B unrestricted and not voice centric the AMF takes the WB-N1/CE value of table 10.2.2, and the SMF that of table 10.3.2 when the AMF indicates extended NAS timers. -/
abbrev nwTimerValues : Rule (Step nasTimerStarts) where
  sources := [⟨"24.501", "4.17"⟩, ⟨"24.501", "4.18"⟩, ⟨"24.501", "4.19"⟩, ⟨"24.501", "4.20"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.inCase nwTimerValuesCases
  demands x := x.done = true
  respected := { facts := [(timerOfAmf, true), (usingNbN1, true)], deed := timerPlus240Amf, done := true }
  broken := { facts := [(timerOfAmf, true), (usingNbN1, true)], deed := timerPlus240Amf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def nwTimerValues.watch : Watch nwTimerValues where read := fun es => onlyAbout (nwTimerValuesCases.flatMap (·.2.2)) (networkSteps nasTimerStarts .whole es)

def noCeTimerTooEarlyCases : List StepCase :=
  [([timerOfUeMm, ceModeBNotYetFree], [], [timerCeUeMm]),
   ([timerOfUeSm, ceModeBNotYetFree], [], [timerCeUeSm])]

/-- Before being told that enhanced coverage or CE mode B is not restricted, the UE does not use the WB-N1/CE values. -/
abbrev noCeTimerTooEarly : Rule (Step nasTimerStarts) where
  sources := [⟨"24.501", "4.19"⟩, ⟨"24.501", "4.20"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noCeTimerTooEarlyCases
  demands x := x.done = false
  respected := { facts := [(timerOfUeMm, true), (ceModeBNotYetFree, true)], deed := timerCeUeMm, done := false }
  broken := { facts := [(timerOfUeMm, true), (ceModeBNotYetFree, true)], deed := timerCeUeMm, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noCeTimerTooEarly.watch : Watch noCeTimerTooEarly where read := fun es => onlyAbout (noCeTimerTooEarlyCases.flatMap (·.2.2)) (ueSteps nasTimerStarts .whole es)

def timerFixedPerProcedureCases : List StepCase :=
  [([], [], [recomputesTimer])]

/-- A NAS timer value computed by the UE, the AMF or the SMF at the start of a procedure is not computed again before the procedure completes, restarts or aborts. -/
abbrev timerFixedPerProcedure : Rule (Step nasTimerRuns) where
  sources := [⟨"24.501", "4.17"⟩, ⟨"24.501", "4.18"⟩, ⟨"24.501", "4.19"⟩, ⟨"24.501", "4.20"⟩]
  strength := .must
  actors := ["UE", "AMF", "SMF"]
  applies x := x.inCase timerFixedPerProcedureCases
  demands x := x.done = false
  respected := { facts := [], deed := recomputesTimer, done := false }
  broken := { facts := [], deed := recomputesTimer, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def timerFixedPerProcedure.watch : Watch timerFixedPerProcedure where read := fun es => onlyAbout (timerFixedPerProcedureCases.flatMap (·.2.2)) (ueSteps nasTimerRuns .whole es ++ networkSteps nasTimerRuns .whole es)

def storesCeModeBCases : List StepCase :=
  [([], [], [storesCeB])]

/-- The AMF stores that the UE supports CE mode B. -/
abbrev storesCeModeB : Rule (Step amfLearnsCeB) where
  sources := [⟨"24.501", "4.19"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase storesCeModeBCases
  demands x := x.done = true
  respected := { facts := [], deed := storesCeB, done := true }
  broken := { facts := [], deed := storesCeB, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def storesCeModeB.watch : Watch storesCeModeB where read := fun es => onlyAbout (storesCeModeBCases.flatMap (·.2.2)) (networkSteps amfLearnsCeB .whole es)

def providesAkmaCases : List StepCase :=
  [([kausfValid], [authOngoing], [derivesAkma]),
   ([authOngoing], [], [derivesAkmaAfterAuth])]

/-- Asked by the upper layers, a UE supporting AKMA derives KAKMA, A-TID and A-KID from a valid KAUSF and gives KAKMA and A-KID; during a primary authentication, it does so after its completion. -/
abbrev providesAkma : Rule (Step ueAkmaRequest) where
  sources := [⟨"24.501", "4.21"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase providesAkmaCases
  demands x := x.done = true
  respected := { facts := [(kausfValid, true), (authOngoing, false)], deed := derivesAkma, done := true }
  broken := { facts := [(kausfValid, true), (authOngoing, false)], deed := derivesAkma, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def providesAkma.watch : Watch providesAkma where read := fun es => onlyAbout (providesAkmaCases.flatMap (·.2.2)) (ueSteps ueAkmaRequest .whole es)

def tellsKausfChangeCases : List StepCase :=
  [([], [], [tellsUpperKausf])]

/-- A UE supporting AKMA tells the upper layers of every change of KAUSF. -/
abbrev tellsKausfChange : Rule (Step ueKausfChanges) where
  sources := [⟨"24.501", "4.21"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase tellsKausfChangeCases
  demands x := x.done = true
  respected := { facts := [], deed := tellsUpperKausf, done := true }
  broken := { facts := [], deed := tellsUpperKausf, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def tellsKausfChange.watch : Watch tellsKausfChange where read := fun es => onlyAbout (tellsKausfChangeCases.flatMap (·.2.2)) (ueSteps ueKausfChanges .whole es)

def uasUeDemandsCases : List StepCase :=
  [([], [], [supportsUuaa]),
   ([wantsUasLater], [sgcOnNon3gpp], [registersForUas])]

/-- A UE supporting UAS services supports UUAA-MM and UUAA-SM, and registers for mobility updating to give its CAA-level UAV ID later. -/
abbrev uasUeDemands : Rule (Step ueUas) where
  sources := [⟨"24.501", "4.22.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase uasUeDemandsCases
  demands x := x.done = true
  respected := { facts := [], deed := supportsUuaa, done := true }
  broken := { facts := [], deed := supportsUuaa, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uasUeDemands.watch : Watch uasUeDemands where read := fun es => onlyAbout (uasUeDemandsCases.flatMap (·.2.2)) (ueSteps ueUas .whole es)

def uasUeGivesCases : List StepCase :=
  [([registersForUasServices], [sgcOnNon3gpp], [givesUavId]),
   ([asksUssSession], [sgcOnNon3gpp], [givesUavId]),
   ([authorizesC2], [sgcOnNon3gpp], [givesUavId]),
   ([registersForUasServices, ussAddressGiven], [sgcOnNon3gpp], [givesUssAddress]),
   ([asksUssSession, ussAddressGiven], [sgcOnNon3gpp], [givesUssAddress]),
   ([authorizesC2, flightAuthGiven], [sgcOnNon3gpp], [givesFlightAuth])]

/-- Not over non-3GPP access, a UE supporting UAS services gives its CAA-level UAV ID when it registers for these services, asks for a PDU session for USS communication or has its C2 communication authorized; in the first two it also gives the USS address, and in the third the UAV flight authorization information, when the upper layers give them. -/
abbrev uasUeGives : Rule (Step ueUas) where
  sources := [⟨"24.501", "4.22.2"⟩, ⟨"24.501", "4.22.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase uasUeGivesCases
  demands x := x.done = true
  respected := { facts := [(registersForUasServices, true), (sgcOnNon3gpp, false)], deed := givesUavId, done := true }
  broken := { facts := [(registersForUasServices, true), (sgcOnNon3gpp, false)], deed := givesUavId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def uasUeGives.watch : Watch uasUeGives where read := fun es => onlyAbout (uasUeGivesCases.flatMap (·.2.2)) (ueSteps ueUas .whole es)

def noUavIdOverNon3gppCases : List StepCase :=
  [([sgcOnNon3gpp], [], [givesUavId])]

/-- No CAA-level UAV ID over non-3GPP access. -/
abbrev noUavIdOverNon3gpp : Rule (Step ueUas) where
  sources := [⟨"24.501", "4.22.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noUavIdOverNon3gppCases
  demands x := x.done = false
  respected := { facts := [(sgcOnNon3gpp, true)], deed := givesUavId, done := false }
  broken := { facts := [(sgcOnNon3gpp, true)], deed := givesUavId, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUavIdOverNon3gpp.watch : Watch noUavIdOverNon3gpp where read := fun es => onlyAbout (noUavIdOverNon3gppCases.flatMap (·.2.2)) (ueSteps ueUas .whole es)

def amfUasDemandsCases : List StepCase :=
  [([noUavIdUuaaMm], [], [acceptsMarksNoUas]),
   ([uuaaMmReauthFails], [], [asksSmfReleaseUas])]

/-- Accepting a registration without UAV ID where UUAA-MM is configured, the AMF marks that the UE may not ask for UAS services; when UUAA-MM fails at re-authentication, it asks the SMF to release the sessions of UAS services. -/
abbrev amfUasDemands : Rule (Step amfUas) where
  sources := [⟨"24.501", "4.22.2"⟩]
  strength := .must
  actors := ["AMF"]
  applies x := x.inCase amfUasDemandsCases
  demands x := x.done = true
  respected := { facts := [(noUavIdUuaaMm, true)], deed := acceptsMarksNoUas, done := true }
  broken := { facts := [(noUavIdUuaaMm, true)], deed := acceptsMarksNoUas, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfUasDemands.watch : Watch amfUasDemands where read := fun es => onlyAbout (amfUasDemandsCases.flatMap (·.2.2)) (networkSteps amfUas .whole es)

def amfUasOptionsCases : List StepCase :=
  [([noUavIdUuaaMm], [], [acceptsWithoutUavId]),
   ([], [], [triggersUuaaMm]),
   ([uuaaMmReauthFails], [], [deregistersForUas]),
   ([uasAuthRevoked], [], [deregistersForUas]),
   ([], [], [startsUavReauth])]

/-- The AMF may accept such a registration, trigger UUAA-MM, start a re-authentication of the UAV, and de-register the UE after a failed re-authentication or a revocation. -/
abbrev amfUasOptions : Rule (Step amfUas) where
  sources := [⟨"24.501", "4.22.2"⟩]
  strength := .may
  actors := ["AMF"]
  applies x := x.inCase amfUasOptionsCases
  demands x := x.done = true
  respected := { facts := [(noUavIdUuaaMm, true)], deed := acceptsWithoutUavId, done := true }
  broken := { facts := [(noUavIdUuaaMm, true)], deed := acceptsWithoutUavId, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def amfUasOptions.watch : Watch amfUasOptions where read := fun es => onlyAbout (amfUasOptionsCases.flatMap (·.2.2)) (networkSteps amfUas .whole es)

def noUuaaOverNon3gppCases : List StepCase :=
  [([sgcOnNon3gpp], [], [uuaaOverNon3gpp])]

/-- No UUAA nor aerial services for non-3GPP access. -/
abbrev noUuaaOverNon3gpp : Rule (Step amfUas) where
  sources := [⟨"24.501", "4.22.2"⟩]
  strength := .must
  actors := ["AMF", "SMF"]
  applies x := x.inCase noUuaaOverNon3gppCases
  demands x := x.done = false
  respected := { facts := [(sgcOnNon3gpp, true)], deed := uuaaOverNon3gpp, done := false }
  broken := { facts := [(sgcOnNon3gpp, true)], deed := uuaaOverNon3gpp, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noUuaaOverNon3gpp.watch : Watch noUuaaOverNon3gpp where read := fun es => onlyAbout (noUuaaOverNon3gppCases.flatMap (·.2.2)) (networkSteps amfUas .whole es)

def smfUasDemandsCases : List StepCase :=
  [([uuaaSmRequiredNoId], [], [rejectsUasSession]),
   ([uuaaSmReauthFails], [], [releasesUasSession]),
   ([uasAuthRevoked], [], [releasesUasSession]),
   ([pairingRevokedCommon], [], [disablesC2]),
   ([pairingRevokedSeparate], [], [releasesUasSession])]

/-- The network rejects a session for UAS services without UAV ID when UUAA-SM is needed; the SMF releases the session after a failed UUAA-SM re-authentication or a revoked UUAA; a revoked pairing disables C2 communication on a common session and releases a separate C2 session. -/
abbrev smfUasDemands : Rule (Step smfUas) where
  sources := [⟨"24.501", "4.22.2"⟩, ⟨"24.501", "4.22.3"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase smfUasDemandsCases
  demands x := x.done = true
  respected := { facts := [(uuaaSmRequiredNoId, true)], deed := rejectsUasSession, done := true }
  broken := { facts := [(uuaaSmRequiredNoId, true)], deed := rejectsUasSession, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfUasDemands.watch : Watch smfUasDemands where read := fun es => onlyAbout (smfUasDemandsCases.flatMap (·.2.2)) (networkSteps smfUas .whole es)

def smfUasOptionsCases : List StepCase :=
  [([], [], [triggersUuaaSm]),
   ([], [], [startsUavReauth])]

/-- The SMF may trigger UUAA-SM and start a re-authentication of the UAV. -/
abbrev smfUasOptions : Rule (Step smfUas) where
  sources := [⟨"24.501", "4.22.2"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase smfUasOptionsCases
  demands x := x.done = true
  respected := { facts := [], deed := triggersUuaaSm, done := true }
  broken := { facts := [], deed := triggersUuaaSm, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def smfUasOptions.watch : Watch smfUasOptions where read := fun es => onlyAbout (smfUasOptionsCases.flatMap (·.2.2)) (networkSteps smfUas .whole es)

def givesNtzCases : List StepCase :=
  [([], [], [givesLowerNtz])]

/-- A UE with NTZ assistance information gives the lower layers the most recent one. -/
abbrev givesNtz : Rule (Step ueHasNtz) where
  sources := [⟨"24.501", "4.22.5"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase givesNtzCases
  demands x := x.done = true
  respected := { facts := [], deed := givesLowerNtz, done := true }
  broken := { facts := [], deed := givesLowerNtz, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def givesNtz.watch : Watch givesNtz where read := fun es => onlyAbout (givesNtzCases.flatMap (·.2.2)) (ueSteps ueHasNtz .whole es)

end FiveG.Nas
