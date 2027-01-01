import FiveG.Nas.Session.Vocabulary

/-! DNN based and S-NSSAI based congestion control, and the back-off after a rejection not due to congestion control (24.501 6.2.7, 6.2.8, 6.2.12). -/
namespace FiveG.Nas

def mayStartDnnCongestionCases : List StepCase :=
  [([dnnCriteria], [], [startsDnnCongestion])]

/-- The network may start DNN based congestion control when criteria of 23.501 for it are met. -/
abbrev mayStartDnnCongestion : Rule (Step meetsCongestion) where
  sources := [⟨"24.501", "6.2.7"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayStartDnnCongestionCases
  demands x := x.done = true
  respected := { facts := [(dnnCriteria, true)], deed := startsDnnCongestion, done := true }
  broken := { facts := [(dnnCriteria, true)], deed := startsDnnCongestion, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStartDnnCongestion.watch : Watch mayStartDnnCongestion where read := fun es => onlyAbout (mayStartDnnCongestionCases.flatMap (·.2.2)) (networkSteps meetsCongestion .whole es)

def noDnnCongestionWithoutCriteriaCases : List StepCase :=
  [([], [dnnCriteria], [startsDnnCongestion])]

/-- It does not start it while none of these criteria is met. -/
abbrev noDnnCongestionWithoutCriteria : Rule (Step meetsCongestion) where
  sources := [⟨"24.501", "6.2.7"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noDnnCongestionWithoutCriteriaCases
  demands x := x.done = false
  respected := { facts := [(dnnCriteria, false)], deed := startsDnnCongestion, done := false }
  broken := { facts := [(dnnCriteria, false)], deed := startsDnnCongestion, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noDnnCongestionWithoutCriteria.watch : Watch noDnnCongestionWithoutCriteria where read := fun es => onlyAbout (noDnnCongestionWithoutCriteriaCases.flatMap (·.2.2)) (networkSteps meetsCongestion .whole es)

def usesSelectedDnnAndSliceCases : List StepCase :=
  [([noDnnGiven], [emergencyRequest], [usesSelectedDnn]),
   ([noSliceGiven], [emergencyRequest], [usesSelectedSlice])]

/-- For a request of a non-emergency PDU session without DNN, congestion control takes the DNN that the network selected; without S-NSSAI, the S-NSSAI that it selected. -/
abbrev usesSelectedDnnAndSlice : Rule (Step checksCongestion) where
  sources := [⟨"24.501", "6.2.7"⟩, ⟨"24.501", "6.2.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase usesSelectedDnnAndSliceCases
  demands x := x.done = true
  respected := { facts := [(noDnnGiven, true), (emergencyRequest, false)], deed := usesSelectedDnn, done := true }
  broken := { facts := [(noDnnGiven, true), (emergencyRequest, false)], deed := usesSelectedDnn, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def usesSelectedDnnAndSlice.watch : Watch usesSelectedDnnAndSlice where read := fun es => onlyAbout (usesSelectedDnnAndSliceCases.flatMap (·.2.2)) (networkSteps checksCongestion .whole es)

def t3396BasisCases : List StepCase :=
  [([backOffIs t3396], [snpnMode, ladnDnn], [timerScope t3396 "per DNN"]),
   ([backOffIs t3396, ladnDnn], [snpnMode], [timerScope t3396 "the LADN DNN in the registered PLMN and its equivalent PLMNs"]),
   ([backOffIs t3396, snpnMode], [supportsCredentialsHolder, supportsEquivalentSnpns], [timerScope t3396 "per DNN and SNPN"]),
   ([backOffIs t3396, snpnMode, supportsCredentialsHolder], [], [timerScope t3396 "per DNN, SNPN and selected entry or PLMN subscription"]),
   ([backOffIs t3396, snpnMode, supportsEquivalentSnpns], [], [timerScope t3396 "per DNN, SNPN and selected entry or PLMN subscription"])]

/-- T3396 is started and stopped per DNN in a PLMN, except for an LADN DNN, for which it holds in the registered PLMN and its equivalent PLMNs; per DNN and SNPN in an SNPN; per DNN, SNPN and selected entry of the list of subscriber data or PLMN subscription for a UE that supports credentials holders or equivalent SNPNs. -/
abbrev t3396Basis : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3396BasisCases
  demands x := x.done = true
  respected := { facts := [(backOffIs t3396, true), (snpnMode, false), (ladnDnn, false)], deed := timerScope t3396 "per DNN", done := true }
  broken := { facts := [(backOffIs t3396, true), (snpnMode, false), (ladnDnn, false)], deed := timerScope t3396 "per DNN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3396Basis.watch : Watch t3396Basis where read := fun es => onlyAbout (t3396BasisCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def t3396InSnpnCases : List StepCase :=
  [([backOffIs t3396, snpnMode, supportsEquivalentSnpns], [], [timerScope t3396 "all the equivalent SNPNs"]),
   ([backOffIs t3396, snpnMode], [supportsEquivalentSnpns], [timerScope t3396 "the registered SNPN"])]

/-- In an SNPN, T3396 holds for all the equivalent SNPNs for a UE that supports them, for the registered SNPN otherwise. -/
abbrev t3396InSnpn : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.7"⟩, ⟨"24.501", "6.4.1.4.2"⟩, ⟨"24.501", "6.4.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3396InSnpnCases
  demands x := x.done = true
  respected := { facts := [(backOffIs t3396, true), (snpnMode, true), (supportsEquivalentSnpns, true)], deed := timerScope t3396 "all the equivalent SNPNs", done := true }
  broken := { facts := [(backOffIs t3396, true), (snpnMode, true), (supportsEquivalentSnpns, true)], deed := timerScope t3396 "all the equivalent SNPNs", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3396InSnpn.watch : Watch t3396InSnpn where read := fun es => onlyAbout (t3396InSnpnCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def stopsLadnT3396StartedCases : List StepCase :=
  [([startedHere], [], [stops t3396])]

/-- A message that asks to stop the T3396 of an LADN DNN stops the one started in this PLMN or an equivalent one. -/
abbrev stopsLadnT3396Started : Rule (Step stopsLadnT3396) where
  sources := [⟨"24.501", "6.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase stopsLadnT3396StartedCases
  demands x := x.done = true
  respected := { facts := [(startedHere, true)], deed := stops t3396, done := true }
  broken := { facts := [(startedHere, true)], deed := stops t3396, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def stopsLadnT3396Started.watch : Watch stopsLadnT3396Started where read := fun es => onlyAbout (stopsLadnT3396StartedCases.flatMap (·.2.2)) (ueSteps stopsLadnT3396 .whole es)

def keepsOtherLadnT3396Cases : List StepCase :=
  [([], [startedHere], [stops t3396])]

/-- It does not stop the T3396 started elsewhere. -/
abbrev keepsOtherLadnT3396 : Rule (Step stopsLadnT3396) where
  sources := [⟨"24.501", "6.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase keepsOtherLadnT3396Cases
  demands x := x.done = false
  respected := { facts := [(startedHere, false)], deed := stops t3396, done := false }
  broken := { facts := [(startedHere, false)], deed := stops t3396, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def keepsOtherLadnT3396.watch : Watch keepsOtherLadnT3396 where read := fun es => onlyAbout (keepsOtherLadnT3396Cases.flatMap (·.2.2)) (ueSteps stopsLadnT3396 .whole es)

def memorizesDnnAndSliceCases : List StepCase :=
  [([], [], [memorizesProvided])]

/-- The UE memorizes the DNN and the S-NSSAI, if any, that it gives at the establishment of a PDU session, to associate back-off timers with them. -/
abbrev memorizesDnnAndSlice : Rule (Step (initiates establishmentProc)) where
  sources := [⟨"24.501", "6.2.7"⟩, ⟨"24.501", "6.2.8"⟩, ⟨"24.501", "6.2.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase memorizesDnnAndSliceCases
  demands x := x.done = true
  respected := { facts := [], deed := memorizesProvided, done := true }
  broken := { facts := [], deed := memorizesProvided, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def memorizesDnnAndSlice.watch : Watch memorizesDnnAndSlice where read := fun es => onlyAbout (memorizesDnnAndSliceCases.flatMap (·.2.2)) (ueSteps (initiates establishmentProc) .whole es)

def t3396AssociationCases : List StepCase :=
  [([backOffIs t3396, dnnProvided], [], [timerScope t3396 "the DNN given at the establishment"]),
   ([backOffIs t3396], [dnnProvided], [timerScope t3396 "no DNN"])]

/-- T3396 is associated with the DNN that the UE gave at the establishment, or with no DNN if it gave none. -/
abbrev t3396Association : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.7"⟩, ⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3396AssociationCases
  demands x := x.done = true
  respected := { facts := [(backOffIs t3396, true), (dnnProvided, true)], deed := timerScope t3396 "the DNN given at the establishment", done := true }
  broken := { facts := [(backOffIs t3396, true), (dnnProvided, true)], deed := timerScope t3396 "the DNN given at the establishment", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3396Association.watch : Watch t3396Association where read := fun es => onlyAbout (t3396AssociationCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def noT3396ForEmergencyCases : List StepCase :=
  [([backOffIs t3396, forEmergencyProcedure], [dnnProvided], [starts t3396])]

/-- A procedure of an emergency PDU session never starts the T3396 of no DNN. -/
abbrev noT3396ForEmergency : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.7"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noT3396ForEmergencyCases
  demands x := x.done = false
  respected := { facts := [(backOffIs t3396, true), (forEmergencyProcedure, true), (dnnProvided, false)], deed := starts t3396, done := false }
  broken := { facts := [(backOffIs t3396, true), (forEmergencyProcedure, true), (dnnProvided, false)], deed := starts t3396, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noT3396ForEmergency.watch : Watch noT3396ForEmergency where read := fun es => onlyAbout (noT3396ForEmergencyCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def blockedByT3396Cases : List StepCase :=
  [([blockedBy t3396], [snpnMode, emergencyRequest, highPriority, dataOffChange], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([blockedBy t3396, snpnMode], [emergencyRequest, highPriority, dataOffChange], [initiates establishmentProc, initiates ueModificationProc])]

/-- While T3396 runs or is deactivated for the DNN of the procedure, or for no DNN, as 6.2.7 matches it in a PLMN or an SNPN, the UE starts neither a PDU session establishment, nor a modification, nor in a PLMN a NAS transport of CIoT user data; except a UE of high priority access there, or to report a change of its 3GPP PS data off UE status. -/
abbrev blockedByT3396 : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.2.7"⟩, ⟨"24.501", "6.3.3.3"⟩, ⟨"24.501", "6.4.1.4.2"⟩, ⟨"24.501", "6.4.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase blockedByT3396Cases
  demands x := x.done = false
  respected := { facts := [(blockedBy t3396, true), (snpnMode, false), (emergencyRequest, false), (highPriority, false), (dataOffChange, false)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(blockedBy t3396, true), (snpnMode, false), (emergencyRequest, false), (highPriority, false), (dataOffChange, false)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def blockedByT3396.watch : Watch blockedByT3396 where read := fun es => onlyAbout (blockedByT3396Cases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def emergencyDespiteNoDnnTimerCases : List StepCase :=
  [([hasMmContext, emergencyRequest, blockedBy t3396], [], [emergencyEstablishment]),
   ([hasMmContext, emergencyRequest, blockedBy t3584], [], [emergencyEstablishment]),
   ([hasMmContext, emergencyRequest, blockedBy rejectionBackOff], [], [emergencyEstablishment])]

/-- A running T3396, T3584 or back-off timer of no DNN does not keep the UE from requesting an emergency PDU session. -/
abbrev emergencyDespiteNoDnnTimer : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.2.7"⟩, ⟨"24.501", "6.2.8"⟩, ⟨"24.501", "6.2.12"⟩, ⟨"24.501", "6.3.3.3"⟩, ⟨"24.501", "6.4.1.4.2"⟩, ⟨"24.501", "6.4.1.4.3"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase emergencyDespiteNoDnnTimerCases
  demands x := x.done = true
  respected := { facts := [(hasMmContext, true), (emergencyRequest, true), (blockedBy t3396, true)], deed := emergencyEstablishment, done := true }
  broken := { facts := [(hasMmContext, true), (emergencyRequest, true), (blockedBy t3396, true)], deed := emergencyEstablishment, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def emergencyDespiteNoDnnTimer.watch : Watch emergencyDespiteNoDnnTimer where read := fun es => onlyAbout (emergencyDespiteNoDnnTimerCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def mayBackOffLocallyFor26Cases : List StepCase :=
  [([smCauseIs 26], [], [usesLocalBackOff "for the DNN"])]

/-- Rejected with #26 without T3396, the UE may use a local back-off timer of exponential or default value, to send no 5GSM procedure for the DNN until it expires and allow them after. -/
abbrev mayBackOffLocallyFor26 : Rule (Step rejectedWithoutTimer) where
  sources := [⟨"24.501", "6.2.7"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayBackOffLocallyFor26Cases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 26, true)], deed := usesLocalBackOff "for the DNN", done := true }
  broken := { facts := [(smCauseIs 26, true)], deed := usesLocalBackOff "for the DNN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayBackOffLocallyFor26.watch : Watch mayBackOffLocallyFor26 where read := fun es => onlyAbout (mayBackOffLocallyFor26Cases.flatMap (·.2.2)) (ueSteps rejectedWithoutTimer .whole es)

def mayStartSliceCongestionCases : List StepCase :=
  [([sliceCriteria], [], [startsSliceCongestion])]

/-- The network may start S-NSSAI based congestion control when criteria of 23.501 for it are met. -/
abbrev mayStartSliceCongestion : Rule (Step meetsCongestion) where
  sources := [⟨"24.501", "6.2.8"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayStartSliceCongestionCases
  demands x := x.done = true
  respected := { facts := [(sliceCriteria, true)], deed := startsSliceCongestion, done := true }
  broken := { facts := [(sliceCriteria, true)], deed := startsSliceCongestion, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayStartSliceCongestion.watch : Watch mayStartSliceCongestion where read := fun es => onlyAbout (mayStartSliceCongestionCases.flatMap (·.2.2)) (networkSteps meetsCongestion .whole es)

def noSliceCongestionWithoutCriteriaCases : List StepCase :=
  [([], [sliceCriteria], [startsSliceCongestion])]

/-- It does not start it while none of these criteria is met. -/
abbrev noSliceCongestionWithoutCriteria : Rule (Step meetsCongestion) where
  sources := [⟨"24.501", "6.2.8"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noSliceCongestionWithoutCriteriaCases
  demands x := x.done = false
  respected := { facts := [(sliceCriteria, false)], deed := startsSliceCongestion, done := false }
  broken := { facts := [(sliceCriteria, false)], deed := startsSliceCongestion, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noSliceCongestionWithoutCriteria.watch : Watch noSliceCongestionWithoutCriteria where read := fun es => onlyAbout (noSliceCongestionWithoutCriteriaCases.flatMap (·.2.2)) (networkSteps meetsCongestion .whole es)

def t3584ReachCases : List StepCase :=
  [([backOffIs t3584, smCauseIs 67, aboSet], [], [timerScope t3584 "all PLMNs or all equivalent SNPNs"]),
   ([backOffIs t3584], [aboSet], [timerScope t3584 "the registered PLMN or SNPN"]),
   ([backOffIs t3584], [smCauseIs 67], [timerScope t3584 "the registered PLMN or SNPN"]),
   ([backOffIs t3584, smCauseIs 67, aboSet, inVplmnOrUnsubscribed, sliceProvided], [], [timerScope t3584 "the mapped S-NSSAI and DNN of the PDU session"])]

/-- T3584 given with #67 and the ABO bit holds in all PLMNs or all equivalent SNPNs, otherwise in the registered PLMN or SNPN. Holding everywhere and started in a VPLMN or an unsubscribed SNPN for a PDU session with an S-NSSAI given, it is associated with the mapped S-NSSAI and DNN of the session. -/
abbrev t3584Reach : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.8"⟩, ⟨"24.501", "6.3.3.3"⟩, ⟨"24.501", "6.4.1.4.2"⟩, ⟨"24.501", "6.4.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3584ReachCases
  demands x := x.done = true
  respected := { facts := [(backOffIs t3584, true), (smCauseIs 67, true), (aboSet, true)], deed := timerScope t3584 "all PLMNs or all equivalent SNPNs", done := true }
  broken := { facts := [(backOffIs t3584, true), (smCauseIs 67, true), (aboSet, true)], deed := timerScope t3584 "all PLMNs or all equivalent SNPNs", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3584Reach.watch : Watch t3584Reach where read := fun es => onlyAbout (t3584ReachCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def t3584BasisCases : List StepCase :=
  [([backOffIs t3584], [snpnMode], [timerScope t3584 "per S-NSSAI, DNN and PLMN"]),
   ([backOffIs t3584, snpnMode], [supportsCredentialsHolder, supportsEquivalentSnpns], [timerScope t3584 "per S-NSSAI, DNN and SNPN"]),
   ([backOffIs t3584, snpnMode, supportsCredentialsHolder], [], [timerScope t3584 "per S-NSSAI, DNN, SNPN and selected entry or PLMN subscription"]),
   ([backOffIs t3584, snpnMode, supportsEquivalentSnpns], [], [timerScope t3584 "per S-NSSAI, DNN, SNPN and selected entry or PLMN subscription"])]

/-- T3584 is started and stopped per S-NSSAI, DNN and PLMN or SNPN; in an SNPN, also per selected entry of the list of subscriber data or PLMN subscription for a UE that supports credentials holders or equivalent SNPNs. -/
abbrev t3584Basis : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3584BasisCases
  demands x := x.done = true
  respected := { facts := [(backOffIs t3584, true), (snpnMode, false)], deed := timerScope t3584 "per S-NSSAI, DNN and PLMN", done := true }
  broken := { facts := [(backOffIs t3584, true), (snpnMode, false)], deed := timerScope t3584 "per S-NSSAI, DNN and PLMN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3584Basis.watch : Watch t3584Basis where read := fun es => onlyAbout (t3584BasisCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def t3585ReachCases : List StepCase :=
  [([backOffIs t3585, smCauseIs 69, aboSet], [], [timerScope t3585 "all PLMNs or all equivalent SNPNs"]),
   ([backOffIs t3585], [aboSet], [timerScope t3585 "the registered PLMN or SNPN"]),
   ([backOffIs t3585], [smCauseIs 69], [timerScope t3585 "the registered PLMN or SNPN"]),
   ([backOffIs t3585, smCauseIs 69, aboSet, inVplmnOrUnsubscribed, sliceProvided], [], [timerScope t3585 "the mapped S-NSSAI of the PDU session"])]

/-- T3585 given with #69 and the ABO bit holds in all PLMNs or all equivalent SNPNs, otherwise in the registered PLMN or SNPN. Holding everywhere and started in a VPLMN or an unsubscribed SNPN for a PDU session with an S-NSSAI given, it is associated with the mapped S-NSSAI of the session. -/
abbrev t3585Reach : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.8"⟩, ⟨"24.501", "6.3.3.3"⟩, ⟨"24.501", "6.4.1.4.2"⟩, ⟨"24.501", "6.4.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3585ReachCases
  demands x := x.done = true
  respected := { facts := [(backOffIs t3585, true), (smCauseIs 69, true), (aboSet, true)], deed := timerScope t3585 "all PLMNs or all equivalent SNPNs", done := true }
  broken := { facts := [(backOffIs t3585, true), (smCauseIs 69, true), (aboSet, true)], deed := timerScope t3585 "all PLMNs or all equivalent SNPNs", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3585Reach.watch : Watch t3585Reach where read := fun es => onlyAbout (t3585ReachCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def t3585AccessCases : List StepCase :=
  [([backOffIs t3585, smCauseIs 69, catboSet], [], [timerScope t3585 "the current access type"]),
   ([backOffIs t3585], [catboSet], [timerScope t3585 "both access types", stopsOnOtherAccess]),
   ([backOffIs t3585], [smCauseIs 69], [timerScope t3585 "both access types", stopsOnOtherAccess])]

/-- T3585 given with #69 and the CATBO bit holds for the current access type; otherwise it holds for both access types, and the UE stops a T3585 running for this PLMN or SNPN on the other access. -/
abbrev t3585Access : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.8"⟩, ⟨"24.501", "6.3.3.3"⟩, ⟨"24.501", "6.4.1.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3585AccessCases
  demands x := x.done = true
  respected := { facts := [(backOffIs t3585, true), (smCauseIs 69, true), (catboSet, true)], deed := timerScope t3585 "the current access type", done := true }
  broken := { facts := [(backOffIs t3585, true), (smCauseIs 69, true), (catboSet, true)], deed := timerScope t3585 "the current access type", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3585Access.watch : Watch t3585Access where read := fun es => onlyAbout (t3585AccessCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def t3585BasisCases : List StepCase :=
  [([backOffIs t3585], [snpnMode], [timerScope t3585 "per S-NSSAI and PLMN"]),
   ([backOffIs t3585, snpnMode], [supportsCredentialsHolder, supportsEquivalentSnpns], [timerScope t3585 "per S-NSSAI and SNPN"]),
   ([backOffIs t3585, snpnMode, supportsCredentialsHolder], [], [timerScope t3585 "per S-NSSAI, SNPN and selected entry or PLMN subscription"]),
   ([backOffIs t3585, snpnMode, supportsEquivalentSnpns], [], [timerScope t3585 "per S-NSSAI, SNPN and selected entry or PLMN subscription"])]

/-- T3585 is started and stopped per S-NSSAI and PLMN or SNPN; in an SNPN, also per selected entry of the list of subscriber data or PLMN subscription for a UE that supports credentials holders or equivalent SNPNs. -/
abbrev t3585Basis : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3585BasisCases
  demands x := x.done = true
  respected := { facts := [(backOffIs t3585, true), (snpnMode, false)], deed := timerScope t3585 "per S-NSSAI and PLMN", done := true }
  broken := { facts := [(backOffIs t3585, true), (snpnMode, false)], deed := timerScope t3585 "per S-NSSAI and PLMN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3585Basis.watch : Watch t3585Basis where read := fun es => onlyAbout (t3585BasisCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def sliceTimerAtEstablishmentCases : List StepCase :=
  [([backOffIs t3584, atEstablishment], [], [timerScope t3584 "S-NSSAI: the one given at the establishment, or none"]),
   ([backOffIs t3585, atEstablishment], [], [timerScope t3585 "S-NSSAI: the one given at the establishment, or none"])]

/-- T3584 or T3585 given at the establishment is associated with the S-NSSAI that the UE gave then, or with no S-NSSAI. -/
abbrev sliceTimerAtEstablishment : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase sliceTimerAtEstablishmentCases
  demands x := x.done = true
  respected := { facts := [(backOffIs t3584, true), (atEstablishment, true)], deed := timerScope t3584 "S-NSSAI: the one given at the establishment, or none", done := true }
  broken := { facts := [(backOffIs t3584, true), (atEstablishment, true)], deed := timerScope t3584 "S-NSSAI: the one given at the establishment, or none", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def sliceTimerAtEstablishment.watch : Watch sliceTimerAtEstablishment where read := fun es => onlyAbout (sliceTimerAtEstablishmentCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def t3584AtModificationCases : List StepCase :=
  [([backOffIs t3584, atModificationOrRelease, dnnProvided], [], [timerScope t3584 "DNN: the one given at the establishment"]),
   ([backOffIs t3584, atModificationOrRelease], [dnnProvided], [timerScope t3584 "DNN: none"]),
   ([backOffIs t3584, atModificationOrRelease], [sliceProvided], [timerScope t3584 "S-NSSAI: none"]),
   ([backOffIs t3584, atModificationOrRelease, establishedInS1], [], [timerScope t3584 "S-NSSAI: none"]),
   ([backOffIs t3584, atModificationOrRelease, sliceProvided], [establishedInS1], [timerScope t3584 "S-NSSAI: the one of the PDU session"])]

/-- T3584 given at a modification or release is associated with the DNN given at the establishment, or no DNN, and with the S-NSSAI of the PDU session if one was given then, with no S-NSSAI if none was or if the PDN connection was established in S1 mode. -/
abbrev t3584AtModification : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3584AtModificationCases
  demands x := x.done = true
  respected := { facts := [(backOffIs t3584, true), (atModificationOrRelease, true), (dnnProvided, true)], deed := timerScope t3584 "DNN: the one given at the establishment", done := true }
  broken := { facts := [(backOffIs t3584, true), (atModificationOrRelease, true), (dnnProvided, true)], deed := timerScope t3584 "DNN: the one given at the establishment", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3584AtModification.watch : Watch t3584AtModification where read := fun es => onlyAbout (t3584AtModificationCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def t3585AtModificationCases : List StepCase :=
  [([backOffIs t3585, atModificationOrRelease, sliceProvided], [establishedInS1], [timerScope t3585 "S-NSSAI: the one of the PDU session"]),
   ([backOffIs t3585, atModificationOrRelease], [sliceProvided], [timerScope t3585 "S-NSSAI: none"]),
   ([backOffIs t3585, atModificationOrRelease, establishedInS1], [], [timerScope t3585 "S-NSSAI: none"])]

/-- T3585 given at a modification or release is associated with the S-NSSAI of the PDU session if one was given at the establishment, with no S-NSSAI if none was or if the PDN connection was established in S1 mode. -/
abbrev t3585AtModification : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase t3585AtModificationCases
  demands x := x.done = true
  respected := { facts := [(backOffIs t3585, true), (atModificationOrRelease, true), (sliceProvided, true), (establishedInS1, false)], deed := timerScope t3585 "S-NSSAI: the one of the PDU session", done := true }
  broken := { facts := [(backOffIs t3585, true), (atModificationOrRelease, true), (sliceProvided, true), (establishedInS1, false)], deed := timerScope t3585 "S-NSSAI: the one of the PDU session", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def t3585AtModification.watch : Watch t3585AtModification where read := fun es => onlyAbout (t3585AtModificationCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def noT3584ForEmergencyCases : List StepCase :=
  [([backOffIs t3584, forEmergencyProcedure, sliceProvided], [dnnProvided], [starts t3584])]

/-- A procedure of an emergency PDU session never starts the T3584 of no DNN and an S-NSSAI. -/
abbrev noT3584ForEmergency : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.8"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noT3584ForEmergencyCases
  demands x := x.done = false
  respected := { facts := [(backOffIs t3584, true), (forEmergencyProcedure, true), (sliceProvided, true), (dnnProvided, false)], deed := starts t3584, done := false }
  broken := { facts := [(backOffIs t3584, true), (forEmergencyProcedure, true), (sliceProvided, true), (dnnProvided, false)], deed := starts t3584, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noT3584ForEmergency.watch : Watch noT3584ForEmergency where read := fun es => onlyAbout (noT3584ForEmergencyCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def blockedByT3584Cases : List StepCase :=
  [([blockedBy t3584], [emergencyRequest, highPriority, dataOffChange], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc])]

/-- While T3584 runs or is deactivated for the S-NSSAI and DNN, or no DNN, of the procedure, the UE starts neither a PDU session establishment, nor a modification, nor a NAS transport of CIoT user data; except a UE of high priority access, or to report a change of its 3GPP PS data off UE status. -/
abbrev blockedByT3584 : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.2.8"⟩, ⟨"24.501", "6.3.3.3"⟩, ⟨"24.501", "6.4.1.4.2"⟩, ⟨"24.501", "6.4.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase blockedByT3584Cases
  demands x := x.done = false
  respected := { facts := [(blockedBy t3584, true), (emergencyRequest, false), (highPriority, false), (dataOffChange, false)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(blockedBy t3584, true), (emergencyRequest, false), (highPriority, false), (dataOffChange, false)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def blockedByT3584.watch : Watch blockedByT3584 where read := fun es => onlyAbout (blockedByT3584Cases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def blockedByT3584EverywhereCases : List StepCase :=
  [([allPlmnsTimer t3584, inHomePlmn, timerMatchesProvided], [snpnMode, mappedProvided, highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([allPlmnsTimer t3584, timerMatchesMapped], [snpnMode, inHomePlmn, highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([allPlmnsTimer t3584, inHomePlmn, mappedProvided, timerMatchesMapped], [snpnMode, highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([allPlmnsTimerNoSlice t3584, timerMatchesProvided], [snpnMode, highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc])]

/-- In a PLMN, a T3584 for all PLMNs with an S-NSSAI holds back these procedures when the combination given at the establishment is the one of the timer, in the HPLMN or an EHPLMN without mapped S-NSSAIs; with the mapped S-NSSAI, in a VPLMN or an EHPLMN with mapped S-NSSAIs. One with no S-NSSAI holds them back for no S-NSSAI in any PLMN. The same exceptions apply. -/
abbrev blockedByT3584Everywhere : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.2.8"⟩, ⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase blockedByT3584EverywhereCases
  demands x := x.done = false
  respected := { facts := [(allPlmnsTimer t3584, true), (inHomePlmn, true), (timerMatchesProvided, true), (snpnMode, false), (mappedProvided, false), (highPriority, false), (dataOffChange, false), (emergencyRequest, false)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(allPlmnsTimer t3584, true), (inHomePlmn, true), (timerMatchesProvided, true), (snpnMode, false), (mappedProvided, false), (highPriority, false), (dataOffChange, false), (emergencyRequest, false)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def blockedByT3584Everywhere.watch : Watch blockedByT3584Everywhere where read := fun es => onlyAbout (blockedByT3584EverywhereCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def blockedByT3584InEquivalentSnpnsCases : List StepCase :=
  [([snpnMode, supportsEquivalentSnpns, allPlmnsTimer t3584, inSubscribedSnpn, timerMatchesProvided], [highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc]),
   ([snpnMode, supportsEquivalentSnpns, allPlmnsTimer t3584, timerMatchesMapped], [inSubscribedSnpn, highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc]),
   ([snpnMode, supportsEquivalentSnpns, allPlmnsTimerNoSlice t3584, timerMatchesProvided], [highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc])]

/-- In an SNPN, for a UE that supports equivalent SNPNs, a T3584 for all of them holds back the establishment and the modification likewise: with the S-NSSAI given, in the subscribed SNPN; with the mapped one, in a non-subscribed SNPN; for no S-NSSAI, in any of them. -/
abbrev blockedByT3584InEquivalentSnpns : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.2.8"⟩, ⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase blockedByT3584InEquivalentSnpnsCases
  demands x := x.done = false
  respected := { facts := [(snpnMode, true), (supportsEquivalentSnpns, true), (allPlmnsTimer t3584, true), (inSubscribedSnpn, true), (timerMatchesProvided, true), (highPriority, false), (dataOffChange, false), (emergencyRequest, false)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(snpnMode, true), (supportsEquivalentSnpns, true), (allPlmnsTimer t3584, true), (inSubscribedSnpn, true), (timerMatchesProvided, true), (highPriority, false), (dataOffChange, false), (emergencyRequest, false)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def blockedByT3584InEquivalentSnpns.watch : Watch blockedByT3584InEquivalentSnpns where read := fun es => onlyAbout (blockedByT3584InEquivalentSnpnsCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def blockedByT3585Cases : List StepCase :=
  [([blockedBy t3585], [highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc])]

/-- While T3585 runs or is deactivated for the S-NSSAI of the procedure, or for no S-NSSAI when the procedure has none, the UE starts neither a PDU session establishment nor a modification; except for emergency services, for a UE of high priority access, or to report a change of its 3GPP PS data off UE status. -/
abbrev blockedByT3585 : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.2.8"⟩, ⟨"24.501", "6.3.3.3"⟩, ⟨"24.501", "6.4.1.4.2"⟩, ⟨"24.501", "6.4.2.4.2"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase blockedByT3585Cases
  demands x := x.done = false
  respected := { facts := [(blockedBy t3585, true), (highPriority, false), (dataOffChange, false), (emergencyRequest, false)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(blockedBy t3585, true), (highPriority, false), (dataOffChange, false), (emergencyRequest, false)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def blockedByT3585.watch : Watch blockedByT3585 where read := fun es => onlyAbout (blockedByT3585Cases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def blockedByT3585EverywhereCases : List StepCase :=
  [([allPlmnsTimer t3585, inHomePlmn, timerMatchesProvided], [snpnMode, mappedProvided, highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([allPlmnsTimer t3585, timerMatchesMapped], [snpnMode, inHomePlmn, highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([allPlmnsTimer t3585, inHomePlmn, mappedProvided, timerMatchesMapped], [snpnMode, highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc]),
   ([allPlmnsTimerNoSlice t3585, timerMatchesProvided], [snpnMode, highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc, initiates ciotTransportProc])]

/-- In a PLMN, a T3585 for all PLMNs holds back the establishment, the modification and the NAS transport of CIoT user data in the cases where T3584 does, with the S-NSSAI instead of the combination, and with the same exceptions, the one for emergency services among them. -/
abbrev blockedByT3585Everywhere : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.2.8"⟩, ⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase blockedByT3585EverywhereCases
  demands x := x.done = false
  respected := { facts := [(allPlmnsTimer t3585, true), (inHomePlmn, true), (timerMatchesProvided, true), (snpnMode, false), (mappedProvided, false), (highPriority, false), (dataOffChange, false), (emergencyRequest, false)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(allPlmnsTimer t3585, true), (inHomePlmn, true), (timerMatchesProvided, true), (snpnMode, false), (mappedProvided, false), (highPriority, false), (dataOffChange, false), (emergencyRequest, false)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def blockedByT3585Everywhere.watch : Watch blockedByT3585Everywhere where read := fun es => onlyAbout (blockedByT3585EverywhereCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def blockedByT3585InEquivalentSnpnsCases : List StepCase :=
  [([snpnMode, supportsEquivalentSnpns, allPlmnsTimer t3585, inSubscribedSnpn, timerMatchesProvided], [highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc]),
   ([snpnMode, supportsEquivalentSnpns, allPlmnsTimer t3585, timerMatchesMapped], [inSubscribedSnpn, highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc]),
   ([snpnMode, supportsEquivalentSnpns, allPlmnsTimerNoSlice t3585, timerMatchesProvided], [highPriority, dataOffChange, emergencyRequest], [initiates establishmentProc, initiates ueModificationProc])]

/-- In an SNPN, a T3585 for all equivalent SNPNs holds back the establishment and the modification in the cases where T3584 does, but not a request for emergency services. -/
abbrev blockedByT3585InEquivalentSnpns : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.2.8"⟩, ⟨"24.501", "6.3.3.3"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase blockedByT3585InEquivalentSnpnsCases
  demands x := x.done = false
  respected := { facts := [(snpnMode, true), (supportsEquivalentSnpns, true), (allPlmnsTimer t3585, true), (inSubscribedSnpn, true), (timerMatchesProvided, true), (highPriority, false), (dataOffChange, false), (emergencyRequest, false)], deed := initiates establishmentProc, done := false }
  broken := { facts := [(snpnMode, true), (supportsEquivalentSnpns, true), (allPlmnsTimer t3585, true), (inSubscribedSnpn, true), (timerMatchesProvided, true), (highPriority, false), (dataOffChange, false), (emergencyRequest, false)], deed := initiates establishmentProc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def blockedByT3585InEquivalentSnpns.watch : Watch blockedByT3585InEquivalentSnpns where read := fun es => onlyAbout (blockedByT3585InEquivalentSnpnsCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def mayBackOffLocallyFor67Cases : List StepCase :=
  [([smCauseIs 67], [], [usesLocalBackOff "for the DNN and S-NSSAI"])]

/-- Rejected with #67 without T3584, the UE may use a local back-off timer of exponential or default value for the DNN and S-NSSAI. -/
abbrev mayBackOffLocallyFor67 : Rule (Step rejectedWithoutTimer) where
  sources := [⟨"24.501", "6.2.8"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayBackOffLocallyFor67Cases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 67, true)], deed := usesLocalBackOff "for the DNN and S-NSSAI", done := true }
  broken := { facts := [(smCauseIs 67, true)], deed := usesLocalBackOff "for the DNN and S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayBackOffLocallyFor67.watch : Watch mayBackOffLocallyFor67 where read := fun es => onlyAbout (mayBackOffLocallyFor67Cases.flatMap (·.2.2)) (ueSteps rejectedWithoutTimer .whole es)

def mayBackOffLocallyFor69Cases : List StepCase :=
  [([smCauseIs 69], [], [usesLocalBackOff "for the S-NSSAI"])]

/-- Rejected with #69 without T3585, the UE may use a local back-off timer of exponential or default value for the S-NSSAI. -/
abbrev mayBackOffLocallyFor69 : Rule (Step rejectedWithoutTimer) where
  sources := [⟨"24.501", "6.2.8"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayBackOffLocallyFor69Cases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 69, true)], deed := usesLocalBackOff "for the S-NSSAI", done := true }
  broken := { facts := [(smCauseIs 69, true)], deed := usesLocalBackOff "for the S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayBackOffLocallyFor69.watch : Watch mayBackOffLocallyFor69 where read := fun es => onlyAbout (mayBackOffLocallyFor69Cases.flatMap (·.2.2)) (ueSteps rejectedWithoutTimer .whole es)

def mayGiveSmBackOffCases : List StepCase :=
  [([], [smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 50, smCauseIs 51, smCauseIs 54, smCauseIs 57, smCauseIs 58, smCauseIs 61, smCauseIs 68, smCauseIs 26, smCauseIs 67, smCauseIs 69], [includesBackOff])]

/-- The network may give a back-off timer in a 5GS session management reject message for a 5GSM cause other than those that 6.2.12 lists. -/
abbrev mayGiveSmBackOff : Rule (Step rejectsSm) where
  sources := [⟨"24.501", "6.2.12"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveSmBackOffCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 28, false), (smCauseIs 39, false), (smCauseIs 46, false), (smCauseIs 50, false), (smCauseIs 51, false), (smCauseIs 54, false), (smCauseIs 57, false), (smCauseIs 58, false), (smCauseIs 61, false), (smCauseIs 68, false), (smCauseIs 26, false), (smCauseIs 67, false), (smCauseIs 69, false)], deed := includesBackOff, done := true }
  broken := { facts := [(smCauseIs 28, false), (smCauseIs 39, false), (smCauseIs 46, false), (smCauseIs 50, false), (smCauseIs 51, false), (smCauseIs 54, false), (smCauseIs 57, false), (smCauseIs 58, false), (smCauseIs 61, false), (smCauseIs 68, false), (smCauseIs 26, false), (smCauseIs 67, false), (smCauseIs 69, false)], deed := includesBackOff, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveSmBackOff.watch : Watch mayGiveSmBackOff where read := fun es => onlyAbout (mayGiveSmBackOffCases.flatMap (·.2.2)) (networkSteps rejectsSm .whole es)

def noBackOffForSomeCausesCases : List StepCase :=
  [([smCauseIs 28], [], [includesBackOff]),
   ([smCauseIs 39], [], [includesBackOff]),
   ([smCauseIs 46], [], [includesBackOff]),
   ([smCauseIs 50], [], [includesBackOff]),
   ([smCauseIs 51], [], [includesBackOff]),
   ([smCauseIs 54], [], [includesBackOff]),
   ([smCauseIs 57], [], [includesBackOff]),
   ([smCauseIs 58], [], [includesBackOff]),
   ([smCauseIs 61], [], [includesBackOff]),
   ([smCauseIs 68], [], [includesBackOff])]

/-- It gives no such timer for #28, #39, #46, #50, #51, #54, #57, #58, #61 and #68; #26, #67 and #69 have T3396, T3584 and T3585. -/
abbrev noBackOffForSomeCauses : Rule (Step rejectsSm) where
  sources := [⟨"24.501", "6.2.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noBackOffForSomeCausesCases
  demands x := x.done = false
  respected := { facts := [(smCauseIs 28, true)], deed := includesBackOff, done := false }
  broken := { facts := [(smCauseIs 28, true)], deed := includesBackOff, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noBackOffForSomeCauses.watch : Watch noBackOffForSomeCauses where read := fun es => onlyAbout (noBackOffForSomeCausesCases.flatMap (·.2.2)) (networkSteps rejectsSm .whole es)

def mayGiveReattemptCases : List StepCase :=
  [([], [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 54, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86], [includesReattempt])]

/-- For a 5GSM cause other than #26, #28, #39, #46, #54, #67, #68, #69 and #86, the network may give the re-attempt indicator, to say whether the UE may try again for the same DNN in S1 mode. -/
abbrev mayGiveReattempt : Rule (Step rejectsSm) where
  sources := [⟨"24.501", "6.2.12"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayGiveReattemptCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 26, false), (smCauseIs 28, false), (smCauseIs 39, false), (smCauseIs 46, false), (smCauseIs 54, false), (smCauseIs 67, false), (smCauseIs 68, false), (smCauseIs 69, false), (smCauseIs 86, false)], deed := includesReattempt, done := true }
  broken := { facts := [(smCauseIs 26, false), (smCauseIs 28, false), (smCauseIs 39, false), (smCauseIs 46, false), (smCauseIs 54, false), (smCauseIs 67, false), (smCauseIs 68, false), (smCauseIs 69, false), (smCauseIs 86, false)], deed := includesReattempt, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayGiveReattempt.watch : Watch mayGiveReattempt where read := fun es => onlyAbout (mayGiveReattemptCases.flatMap (·.2.2)) (networkSteps rejectsSm .whole es)

def noReattemptForSomeCausesCases : List StepCase :=
  [([smCauseIs 26], [], [includesReattempt, forEquivalents]),
   ([smCauseIs 28], [], [includesReattempt, forEquivalents]),
   ([smCauseIs 39], [], [includesReattempt, forEquivalents]),
   ([smCauseIs 46], [], [includesReattempt, forEquivalents]),
   ([smCauseIs 54], [], [includesReattempt, forEquivalents]),
   ([smCauseIs 67], [], [includesReattempt, forEquivalents]),
   ([smCauseIs 68], [], [includesReattempt, forEquivalents]),
   ([smCauseIs 69], [], [includesReattempt, forEquivalents]),
   ([smCauseIs 86], [], [includesReattempt, forEquivalents])]

/-- It does not give it for those causes, nor, since that is said in it, a back-off for the equivalent PLMNs or SNPNs. -/
abbrev noReattemptForSomeCauses : Rule (Step rejectsSm) where
  sources := [⟨"24.501", "6.2.12"⟩]
  strength := .must
  actors := ["SMF"]
  applies x := x.inCase noReattemptForSomeCausesCases
  demands x := x.done = false
  respected := { facts := [(smCauseIs 26, true)], deed := includesReattempt, done := false }
  broken := { facts := [(smCauseIs 26, true)], deed := includesReattempt, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noReattemptForSomeCauses.watch : Watch noReattemptForSomeCauses where read := fun es => onlyAbout (noReattemptForSomeCausesCases.flatMap (·.2.2)) (networkSteps rejectsSm .whole es)

def mayBackOffForEquivalentsCases : List StepCase :=
  [([], [smCauseIs 26, smCauseIs 28, smCauseIs 39, smCauseIs 46, smCauseIs 54, smCauseIs 67, smCauseIs 68, smCauseIs 69, smCauseIs 86], [forEquivalents])]

/-- In the re-attempt indicator, so only for the causes where it may give one, the network may say that the back-off holds for each PLMN of the equivalent PLMN list, or each SNPN of the equivalent SNPN list, of the moment. -/
abbrev mayBackOffForEquivalents : Rule (Step rejectsSm) where
  sources := [⟨"24.501", "6.2.12"⟩]
  strength := .may
  actors := ["SMF"]
  applies x := x.inCase mayBackOffForEquivalentsCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 26, false), (smCauseIs 28, false), (smCauseIs 39, false), (smCauseIs 46, false), (smCauseIs 54, false), (smCauseIs 67, false), (smCauseIs 68, false), (smCauseIs 69, false), (smCauseIs 86, false)], deed := forEquivalents, done := true }
  broken := { facts := [(smCauseIs 26, false), (smCauseIs 28, false), (smCauseIs 39, false), (smCauseIs 46, false), (smCauseIs 54, false), (smCauseIs 67, false), (smCauseIs 68, false), (smCauseIs 69, false), (smCauseIs 86, false)], deed := forEquivalents, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayBackOffForEquivalents.watch : Watch mayBackOffForEquivalents where read := fun es => onlyAbout (mayBackOffForEquivalentsCases.flatMap (·.2.2)) (networkSteps rejectsSm .whole es)

def backOffReachCases : List StepCase :=
  [([backOffIs rejectionBackOff, reattemptAllowed], [smCauseIs 27], [timerScope rejectionBackOff "N1 mode only, for the procedure and its PLMN, DNN and S-NSSAI"]),
   ([backOffIs rejectionBackOff, reattemptAllowed, smCauseIs 27], [], [timerScope rejectionBackOff "N1 mode only, for the procedure and its PLMN and DNN"]),
   ([backOffIs rejectionBackOff], [reattemptAllowed], [timerScope rejectionBackOff "N1 mode and S1 mode, for the procedure and its PLMN and DNN"])]

/-- If the UE may re-attempt in S1 mode, the timer holds only for 5GSM in N1 mode, for the procedure rejected and its PLMN, DNN and S-NSSAI, or its PLMN and DNN for #27; if it may not, it holds for 5GSM in N1 mode and ESM in S1 mode, for the PLMN and DNN. -/
abbrev backOffReach : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase backOffReachCases
  demands x := x.done = true
  respected := { facts := [(backOffIs rejectionBackOff, true), (reattemptAllowed, true), (smCauseIs 27, false)], deed := timerScope rejectionBackOff "N1 mode only, for the procedure and its PLMN, DNN and S-NSSAI", done := true }
  broken := { facts := [(backOffIs rejectionBackOff, true), (reattemptAllowed, true), (smCauseIs 27, false)], deed := timerScope rejectionBackOff "N1 mode only, for the procedure and its PLMN, DNN and S-NSSAI", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def backOffReach.watch : Watch backOffReach where read := fun es => onlyAbout (backOffReachCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def backOffAtEstablishmentCases : List StepCase :=
  [([backOffIs rejectionBackOff, atEstablishment, inHomePlmn], [snpnMode, smCauseIs 27, mappedProvided], [timerScope rejectionBackOff "the DNN and S-NSSAI given at the establishment, or none"]),
   ([backOffIs rejectionBackOff, atEstablishment], [snpnMode, smCauseIs 27, inHomePlmn], [timerScope rejectionBackOff "the DNN and mapped S-NSSAI given at the establishment, or none"]),
   ([backOffIs rejectionBackOff, atEstablishment, inHomePlmn, mappedProvided], [snpnMode, smCauseIs 27], [timerScope rejectionBackOff "the DNN and mapped S-NSSAI given at the establishment, or none"]),
   ([backOffIs rejectionBackOff, atEstablishment, smCauseIs 27], [snpnMode], [timerScope rejectionBackOff "the DNN given at the establishment, or none"])]

/-- In a PLMN, the timer given at the establishment is associated with the DNN and S-NSSAI that the UE gave then, or none of them, in its home network without mapped S-NSSAIs; with the mapped S-NSSAI instead in a VPLMN or an EHPLMN with mapped S-NSSAIs; with the DNN alone for #27. -/
abbrev backOffAtEstablishment : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase backOffAtEstablishmentCases
  demands x := x.done = true
  respected := { facts := [(backOffIs rejectionBackOff, true), (atEstablishment, true), (inHomePlmn, true), (snpnMode, false), (smCauseIs 27, false), (mappedProvided, false)], deed := timerScope rejectionBackOff "the DNN and S-NSSAI given at the establishment, or none", done := true }
  broken := { facts := [(backOffIs rejectionBackOff, true), (atEstablishment, true), (inHomePlmn, true), (snpnMode, false), (smCauseIs 27, false), (mappedProvided, false)], deed := timerScope rejectionBackOff "the DNN and S-NSSAI given at the establishment, or none", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def backOffAtEstablishment.watch : Watch backOffAtEstablishment where read := fun es => onlyAbout (backOffAtEstablishmentCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def backOffAtModificationCases : List StepCase :=
  [([backOffIs rejectionBackOff, atModification], [snpnMode], [timerScope rejectionBackOff "DNN: the one given at the establishment, or none"]),
   ([backOffIs rejectionBackOff, atModification, sliceProvided, inHomePlmn], [snpnMode, mappedProvided], [timerScope rejectionBackOff "S-NSSAI: the one of the PDU session"]),
   ([backOffIs rejectionBackOff, atModification, sliceProvided], [snpnMode, inHomePlmn], [timerScope rejectionBackOff "S-NSSAI: the mapped one of the PDU session"]),
   ([backOffIs rejectionBackOff, atModification, sliceProvided, inHomePlmn, mappedProvided], [snpnMode], [timerScope rejectionBackOff "S-NSSAI: the mapped one of the PDU session"]),
   ([backOffIs rejectionBackOff, atModification], [snpnMode, sliceProvided], [timerScope rejectionBackOff "S-NSSAI: none"])]

/-- In a PLMN, the timer given at a modification is associated with the DNN given at the establishment, or none, and with the S-NSSAI of the PDU session in the home network, its mapped S-NSSAI in a VPLMN or an EHPLMN with mapped S-NSSAIs, or no S-NSSAI if none was given. -/
abbrev backOffAtModification : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase backOffAtModificationCases
  demands x := x.done = true
  respected := { facts := [(backOffIs rejectionBackOff, true), (atModification, true), (snpnMode, false)], deed := timerScope rejectionBackOff "DNN: the one given at the establishment, or none", done := true }
  broken := { facts := [(backOffIs rejectionBackOff, true), (atModification, true), (snpnMode, false)], deed := timerScope rejectionBackOff "DNN: the one given at the establishment, or none", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def backOffAtModification.watch : Watch backOffAtModification where read := fun es => onlyAbout (backOffAtModificationCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def noBackOffForEmergencyCases : List StepCase :=
  [([backOffIs rejectionBackOff, forEmergencyProcedure], [dnnProvided, sliceProvided], [starts rejectionBackOff]),
   ([backOffIs rejectionBackOff, forEmergencyProcedure, smCauseIs 27], [dnnProvided], [starts rejectionBackOff])]

/-- A procedure of an emergency PDU session never starts the timer of no DNN and no S-NSSAI, nor for #27 the one of no DNN, in a PLMN or an SNPN. -/
abbrev noBackOffForEmergency : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noBackOffForEmergencyCases
  demands x := x.done = false
  respected := { facts := [(backOffIs rejectionBackOff, true), (forEmergencyProcedure, true), (dnnProvided, false), (sliceProvided, false)], deed := starts rejectionBackOff, done := false }
  broken := { facts := [(backOffIs rejectionBackOff, true), (forEmergencyProcedure, true), (dnnProvided, false), (sliceProvided, false)], deed := starts rejectionBackOff, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noBackOffForEmergency.watch : Watch noBackOffForEmergency where read := fun es => onlyAbout (noBackOffForEmergencyCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def highPriorityDespiteBackOffCases : List StepCase :=
  [([hasMmContext, blockedBy rejectionBackOff, highPriority], [], [startsSm])]

/-- A UE of high priority access in the selected PLMN or SNPN may start 5GSM procedures for the combination of a back-off timer that runs or is deactivated. -/
abbrev highPriorityDespiteBackOff : Rule (Step wantsSm) where
  sources := [⟨"24.501", "6.2.12"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase highPriorityDespiteBackOffCases
  demands x := x.done = true
  respected := { facts := [(hasMmContext, true), (blockedBy rejectionBackOff, true), (highPriority, true)], deed := startsSm, done := true }
  broken := { facts := [(hasMmContext, true), (blockedBy rejectionBackOff, true), (highPriority, true)], deed := startsSm, done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def highPriorityDespiteBackOff.watch : Watch highPriorityDespiteBackOff where read := fun es => onlyAbout (highPriorityDespiteBackOffCases.flatMap (·.2.2)) (ueSteps wantsSm .whole es)

def noRatcInSnpnCases : List StepCase :=
  [([backOffIs rejectionBackOff, snpnMode], [], [usesRatc])]

/-- In an SNPN, the RATC bit of the re-attempt indicator, given or derived, does not apply. -/
abbrev noRatcInSnpn : Rule (Step getsSmBackOff) where
  sources := [⟨"24.501", "6.2.12"⟩]
  strength := .must
  actors := ["UE"]
  applies x := x.inCase noRatcInSnpnCases
  demands x := x.done = false
  respected := { facts := [(backOffIs rejectionBackOff, true), (snpnMode, true)], deed := usesRatc, done := false }
  broken := { facts := [(backOffIs rejectionBackOff, true), (snpnMode, true)], deed := usesRatc, done := true }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def noRatcInSnpn.watch : Watch noRatcInSnpn where read := fun es => onlyAbout (noRatcInSnpnCases.flatMap (·.2.2)) (ueSteps getsSmBackOff .whole es)

def mayBackOffLocallyAfterFailureCases : List StepCase :=
  [([smCauseIs 29], [], [usesLocalBackOff "for the procedure rejected and the DNN"]),
   ([smCauseIs 31], [], [usesLocalBackOff "for the procedure rejected and the DNN"]),
   ([smCauseIs 38], [], [usesLocalBackOff "for the procedure rejected and the DNN"])]

/-- Rejected with #29, #31 or #38 without back-off timer, the UE may use a local back-off timer of exponential or default value, not to send the rejected procedure for the DNN before it expires. -/
abbrev mayBackOffLocallyAfterFailure : Rule (Step rejectedWithoutTimer) where
  sources := [⟨"24.501", "6.2.12"⟩]
  strength := .may
  actors := ["UE"]
  applies x := x.inCase mayBackOffLocallyAfterFailureCases
  demands x := x.done = true
  respected := { facts := [(smCauseIs 29, true)], deed := usesLocalBackOff "for the procedure rejected and the DNN", done := true }
  broken := { facts := [(smCauseIs 29, true)], deed := usesLocalBackOff "for the procedure rejected and the DNN", done := false }
  respected_ok := by decide +kernel
  broken_ok := by decide +kernel
def mayBackOffLocallyAfterFailure.watch : Watch mayBackOffLocallyAfterFailure where read := fun es => onlyAbout (mayBackOffLocallyAfterFailureCases.flatMap (·.2.2)) (ueSteps rejectedWithoutTimer .whole es)

end FiveG.Nas
